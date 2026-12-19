import Target
import Mathlib

private noncomputable def a2477 : Fin 1 → ℝ := fun _ => (1 / 2 : ℝ)

private noncomputable def b2477 : Fin 2 → ℝ := fun j => if j.val = 0 then (1 / 10 : ℝ) else (2 : ℝ)

private def c2477 : ℕ → ℚ
  | 0 => 1
  | n + 1 => c2477 n * (((1 / 2 : ℚ) + n) / (((n + 1 : ℚ) * ((1 / 10 : ℚ) + n)) * ((2 : ℚ) + n)))

private lemma c2477_nonneg (n : ℕ) : 0 ≤ c2477 n := by
  induction n with
  | zero => norm_num [c2477]
  | succ n ih =>
    simp only [c2477]
    positivity

private lemma c2477_eq_poch (n : ℕ) :
    ((∏ i : Fin 1, (ascPochhammer ℂ n).eval (a2477 i : ℂ)) /
      ((∏ j : Fin 2, (ascPochhammer ℂ n).eval (b2477 j : ℂ)) * (n.factorial : ℂ))) =
    ((c2477 n : ℚ) : ℂ) := by
  induction n with
  | zero =>
    simp [c2477, ascPochhammer_zero]
  | succ n ih =>
    have hb0 : (1 / 10 : ℂ) + (n : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hb1 : (2 : ℂ) + (n : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hnf : ((n : ℂ) + 1) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, a2477, b2477, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero] at ih ⊢
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    simp only [c2477]
    push_cast at ih ⊢
    rw [← ih]
    field_simp [hb0, hb1, hnf]

private noncomputable def f2477 (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((c2477 n : ℚ) : ℂ) * z ^ n

private lemma kalmykovKarp_eq_f2477 (z : ℂ) :
    kalmykovKarpHypergeometric a2477 b2477 z = f2477 z := by
  unfold kalmykovKarpHypergeometric f2477
  congr 1
  ext n
  rw [c2477_eq_poch n]

private lemma c2477_step_bound_18 (m : ℕ) :
    (c2477 (m + 14 + 1) : ℝ) * 18 ^ (m + 14 + 1) ≤
      (1 / 5 : ℝ) * ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) := by
  have hc : (0 : ℝ) ≤ (c2477 (m + 14) : ℝ) := by exact_mod_cast c2477_nonneg (m + 14)
  have h18 : (0 : ℝ) ≤ 18 ^ (m + 14) := by positivity
  rw [c2477]
  push_cast
  have hrat : ((1 / 2 : ℝ) + (m + 14 : ℝ)) /
      (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ))) * 18 ≤ 1 / 5 := by
    have hden : (0 : ℝ) < ((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ)) := by
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (14 : ℝ) * 15 ≤ ((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) := by nlinarith
    have h2 : (1 / 2 : ℝ) + (m + 14 : ℝ) ≤ 2 + (m + 14 : ℝ) := by linarith
    have h3 : (0 : ℝ) ≤ 2 + (m + 14 : ℝ) := by linarith
    nlinarith
  have hpow : (18 : ℝ) ^ (m + 14 + 1) = 18 ^ (m + 14) * 18 := by ring
  rw [hpow]
  calc
    (c2477 (m + 14) : ℝ) *
        (((1 / 2 : ℝ) + (m + 14 : ℝ)) /
          (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ)))) *
        (18 ^ (m + 14) * 18)
      = ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) *
        (((1 / 2 : ℝ) + (m + 14 : ℝ)) /
          (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ))) * 18) := by ring
    _ ≤ ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) * (1 / 5) := by
        exact mul_le_mul_of_nonneg_left hrat (mul_nonneg hc h18)
    _ = (1 / 5 : ℝ) * ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) := by ring

private lemma c2477_tail_18 (m : ℕ) :
    (c2477 (m + 14) : ℝ) * 18 ^ (m + 14) ≤
      (c2477 14 : ℝ) * 18 ^ 14 * (1 / 5 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (c2477 (m + 1 + 14) : ℝ) * 18 ^ (m + 1 + 14)
        = (c2477 (m + 14 + 1) : ℝ) * 18 ^ (m + 14 + 1) := by ring_nf
      _ ≤ (1 / 5 : ℝ) * ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) := c2477_step_bound_18 m
      _ ≤ (1 / 5 : ℝ) * ((c2477 14 : ℝ) * 18 ^ 14 * (1 / 5 : ℝ) ^ m) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (c2477 14 : ℝ) * 18 ^ 14 * (1 / 5 : ℝ) ^ (m + 1) := by ring

private lemma c2477_step_bound_17 (m : ℕ) :
    (c2477 (m + 14 + 1) : ℝ) * 17 ^ (m + 14 + 1) ≤
      (1 / 10 : ℝ) * ((c2477 (m + 14) : ℝ) * 17 ^ (m + 14)) := by
  have hc : (0 : ℝ) ≤ (c2477 (m + 14) : ℝ) := by exact_mod_cast c2477_nonneg (m + 14)
  have h17 : (0 : ℝ) ≤ 17 ^ (m + 14) := by positivity
  rw [c2477]
  push_cast
  have hrat : ((1 / 2 : ℝ) + (m + 14 : ℝ)) /
      (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ))) * 17 ≤ 1 / 10 := by
    have hden : (0 : ℝ) < ((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ)) := by
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (14 : ℝ) * 15 ≤ ((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) := by nlinarith
    have h2 : (1 / 2 : ℝ) + (m + 14 : ℝ) ≤ 2 + (m + 14 : ℝ) := by linarith
    have h3 : (0 : ℝ) ≤ 2 + (m + 14 : ℝ) := by linarith
    nlinarith
  have hpow : (17 : ℝ) ^ (m + 14 + 1) = 17 ^ (m + 14) * 17 := by ring
  rw [hpow]
  calc
    (c2477 (m + 14) : ℝ) *
        (((1 / 2 : ℝ) + (m + 14 : ℝ)) /
          (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ)))) *
        (17 ^ (m + 14) * 17)
      = ((c2477 (m + 14) : ℝ) * 17 ^ (m + 14)) *
        (((1 / 2 : ℝ) + (m + 14 : ℝ)) /
          (((m + 14 : ℝ) + 1) * ((1 / 10 : ℝ) + (m + 14 : ℝ)) * (2 + (m + 14 : ℝ))) * 17) := by ring
    _ ≤ ((c2477 (m + 14) : ℝ) * 17 ^ (m + 14)) * (1 / 10) := by
        exact mul_le_mul_of_nonneg_left hrat (mul_nonneg hc h17)
    _ = (1 / 10 : ℝ) * ((c2477 (m + 14) : ℝ) * 17 ^ (m + 14)) := by ring

private lemma c2477_tail_17 (m : ℕ) :
    (c2477 (m + 14) : ℝ) * 17 ^ (m + 14) ≤
      (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (c2477 (m + 1 + 14) : ℝ) * 17 ^ (m + 1 + 14)
        = (c2477 (m + 14 + 1) : ℝ) * 17 ^ (m + 14 + 1) := by ring_nf
      _ ≤ (1 / 10 : ℝ) * ((c2477 (m + 14) : ℝ) * 17 ^ (m + 14)) := c2477_step_bound_17 m
      _ ≤ (1 / 10 : ℝ) * ((c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ (m + 1) := by ring

private lemma summable_norm_f2477 {z : ℂ} (hz : ‖z‖ ≤ 17) :
    Summable (fun n : ℕ => ‖((c2477 n : ℚ) : ℂ) * z ^ n‖) := by
  rw [← summable_nat_add_iff 14]
  have hgeom : Summable (fun m : ℕ => (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
  rw [norm_mul, norm_pow, Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast c2477_nonneg _)]
  calc
    (c2477 (m + 14) : ℝ) * ‖z‖ ^ (m + 14)
      ≤ (c2477 (m + 14) : ℝ) * 17 ^ (m + 14) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
          (by exact_mod_cast c2477_nonneg _)
    _ ≤ (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m := c2477_tail_17 m

private lemma nat_add_14_le_mul_two_pow (m : ℕ) : (m + 14 : ℝ) ≤ 14 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    rw [hpow]
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith

private lemma f2477_diffOn_ball18 :
    DifferentiableOn ℂ f2477 (Metric.ball 0 18) := by
  intro z hz
  have hu : Summable (fun n : ℕ => (c2477 n : ℝ) * (n : ℝ) * 18 ^ (n - 1)) := by
    rw [← summable_nat_add_iff 14]
    have hgeom : Summable (fun m : ℕ => (c2477 14 : ℝ) * 18 ^ 14 * 14 * (2 / 5 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by
      have : (0 : ℝ) ≤ (c2477 (m + 14) : ℝ) := by exact_mod_cast c2477_nonneg _
      positivity) (fun m => ?_) hgeom
    have hle := c2477_tail_18 m
    have hpow : (18 : ℝ) ^ (m + 14 - 1) ≤ 18 ^ (m + 14) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hm2 := nat_add_14_le_mul_two_pow m
    have hc14 : (0 : ℝ) ≤ (c2477 14 : ℝ) := by exact_mod_cast c2477_nonneg 14
    calc
      (c2477 (m + 14) : ℝ) * ((m + 14 : ℕ) : ℝ) * 18 ^ (m + 14 - 1)
        ≤ (c2477 (m + 14) : ℝ) * ((m + 14 : ℕ) : ℝ) * 18 ^ (m + 14) := by
          have : (0 : ℝ) ≤ (c2477 (m + 14) : ℝ) * ((m + 14 : ℕ) : ℝ) := by
            have hc : (0 : ℝ) ≤ (c2477 (m + 14) : ℝ) := by exact_mod_cast c2477_nonneg _
            positivity
          exact mul_le_mul_of_nonneg_left hpow this
      _ = (m + 14 : ℝ) * ((c2477 (m + 14) : ℝ) * 18 ^ (m + 14)) := by push_cast; ring
      _ ≤ (m + 14 : ℝ) * ((c2477 14 : ℝ) * 18 ^ 14 * (1 / 5 : ℝ) ^ m) := by
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (14 * (2 : ℝ) ^ m) * ((c2477 14 : ℝ) * 18 ^ 14 * (1 / 5 : ℝ) ^ m) := by
          exact mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = (c2477 14 : ℝ) * 18 ^ 14 * 14 * (2 / 5 : ℝ) ^ m := by
          rw [show (2 / 5 : ℝ) ^ m = (2 : ℝ) ^ m * (1 / 5 : ℝ) ^ m by
            rw [← mul_pow]; norm_num]
          ring
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n (w : ℂ) => ((c2477 n : ℚ) : ℂ) * w ^ n)
    (g' := fun n (w : ℂ) => ((c2477 n : ℚ) : ℂ) * ((n : ℂ) * w ^ (n - 1)))
    (u := fun n : ℕ => (c2477 n : ℝ) * (n : ℝ) * 18 ^ (n - 1))
    (t := Metric.ball 0 18) (y₀ := 0) (y := z)
    hu Metric.isOpen_ball (convex_ball 0 18).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul ((c2477 n : ℚ) : ℂ))
    (fun n w hw => by
      simp only [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_natCast,
        abs_of_nonneg (by exact_mod_cast c2477_nonneg n)]
      have h1 : ‖w‖ ^ (n - 1) ≤ (18 : ℝ) ^ (n - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hw.le _
      have h2 : (0 : ℝ) ≤ (c2477 n : ℝ) * (n : ℝ) := by
        have hc : (0 : ℝ) ≤ (c2477 n : ℝ) := by exact_mod_cast c2477_nonneg n
        positivity
      calc
        (c2477 n : ℝ) * ((n : ℝ) * ‖w‖ ^ (n - 1))
          = ((c2477 n : ℝ) * (n : ℝ)) * ‖w‖ ^ (n - 1) := by ring
        _ ≤ ((c2477 n : ℝ) * (n : ℝ)) * 18 ^ (n - 1) := mul_le_mul_of_nonneg_left h1 h2)
    (Metric.mem_ball_self (by norm_num))
    (summable_norm_f2477 (z := 0) (by norm_num)).of_norm
    hz
  exact hd.differentiableAt.differentiableWithinAt

private noncomputable def P2477 (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range 14, ((c2477 n : ℚ) : ℂ) * z ^ n

private lemma f2477_sub_P2477_bound {z : ℂ} (hz : ‖z‖ ≤ 17) :
    ‖f2477 z - P2477 z‖ ≤ 1 / 1000 := by
  have hsum := summable_norm_f2477 hz
  have hsplit := hsum.of_norm.sum_add_tsum_nat_add 14
  have hdiff : f2477 z - P2477 z = ∑' m : ℕ, ((c2477 (m + 14) : ℚ) : ℂ) * z ^ (m + 14) := by
    unfold f2477 P2477
    rw [← hsplit]
    ring
  rw [hdiff]
  have htail_norm : Summable (fun m : ℕ => ‖((c2477 (m + 14) : ℚ) : ℂ) * z ^ (m + 14)‖) :=
    (summable_nat_add_iff 14).2 hsum
  have hgeom : Summable (fun m : ℕ => (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h1 : ‖∑' m : ℕ, ((c2477 (m + 14) : ℚ) : ℂ) * z ^ (m + 14)‖ ≤
      ∑' m : ℕ, ‖((c2477 (m + 14) : ℚ) : ℂ) * z ^ (m + 14)‖ :=
    norm_tsum_le_tsum_norm htail_norm
  have h2 : ∑' m : ℕ, ‖((c2477 (m + 14) : ℚ) : ℂ) * z ^ (m + 14)‖ ≤
      ∑' m : ℕ, (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m := by
    refine htail_norm.tsum_le_tsum (fun m => ?_) hgeom
    rw [norm_mul, norm_pow, Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast c2477_nonneg _)]
    calc
      (c2477 (m + 14) : ℝ) * ‖z‖ ^ (m + 14)
        ≤ (c2477 (m + 14) : ℝ) * 17 ^ (m + 14) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
            (by exact_mod_cast c2477_nonneg _)
      _ ≤ (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m := c2477_tail_17 m
  have h3 : ∑' m : ℕ, (c2477 14 : ℝ) * 17 ^ 14 * (1 / 10 : ℝ) ^ m =
      (c2477 14 : ℝ) * 17 ^ 14 * (1 - (1 / 10 : ℝ))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have h4 : (c2477 14 : ℝ) * 17 ^ 14 * (1 - (1 / 10 : ℝ))⁻¹ ≤ 1 / 1000 := by
    norm_num [c2477]
  linarith

private def qMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def qAdd (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 + y.1, x.2 + y.2)

private def qScale (s : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  (s * x.1, s * x.2)

private def qPow (x : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => qMul (qPow x n) x

private def sumRangeQ (g : ℕ → ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | n + 1 => qAdd (sumRangeQ g n) (g n)

private noncomputable def toC (x : ℚ × ℚ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

private lemma toC_add (x y : ℚ × ℚ) : toC (qAdd x y) = toC x + toC y := by
  simp only [toC, qAdd]
  push_cast
  ring

private lemma toC_mul (x y : ℚ × ℚ) : toC (qMul x y) = toC x * toC y := by
  simp only [toC, qMul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma toC_scale (s : ℚ) (x : ℚ × ℚ) : toC (qScale s x) = (s : ℂ) * toC x := by
  simp only [toC, qScale]
  push_cast
  ring

private lemma toC_pow (x : ℚ × ℚ) (n : ℕ) : toC (qPow x n) = (toC x) ^ n := by
  induction n with
  | zero => simp [toC, qPow]
  | succ n ih =>
    simp only [qPow, toC_mul, ih, pow_succ]

private lemma toC_sumRangeQ (g : ℕ → ℚ × ℚ) (n : ℕ) :
    toC (sumRangeQ g n) = ∑ i ∈ Finset.range n, toC (g i) := by
  induction n with
  | zero => simp [sumRangeQ, toC]
  | succ n ih =>
    rw [sumRangeQ, toC_add, ih, Finset.sum_range_succ]

private def z0Q : ℚ × ℚ := (-1533 / 100, 173 / 100)

private noncomputable def z0C : ℂ := toC z0Q

private def d2477Q (k : ℕ) : ℚ × ℚ :=
  sumRangeQ (fun n => if k ≤ n then qScale (c2477 n * (n.choose k : ℚ)) (qPow z0Q (n - k)) else (0, 0)) 14

private lemma toC_d2477Q (k : ℕ) :
    toC (d2477Q k) =
      ∑ n ∈ Finset.range 14, if k ≤ n then ((c2477 n : ℚ) : ℂ) * (n.choose k : ℂ) * z0C ^ (n - k) else 0 := by
  unfold d2477Q
  rw [toC_sumRangeQ]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs
  · rw [toC_scale, toC_pow]
    push_cast
    rfl
  · simp [toC]

private lemma P2477_shift (w : ℂ) :
    P2477 (z0C + w) = ∑ k ∈ Finset.range 14, toC (d2477Q k) * w ^ k := by
  unfold P2477
  have h1 : ∀ n ∈ Finset.range 14,
      ((c2477 n : ℚ) : ℂ) * (z0C + w) ^ n =
        ∑ k ∈ Finset.range 14,
          (if k ≤ n then ((c2477 n : ℚ) : ℂ) * (n.choose k : ℂ) * z0C ^ (n - k) else 0) * w ^ k := by
    intro n hn
    rw [add_comm z0C w, add_pow]
    rw [Finset.mul_sum]
    have hsub : Finset.range (n + 1) ⊆ Finset.range 14 :=
      fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkn, ↓reduceIte]
      ring
    · intro k _ hk
      have hkn : ¬ k ≤ n := by
        intro h
        exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp only [hkn, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [toC_d2477Q, Finset.sum_mul]

private lemma norm_toC_le (x : ℚ × ℚ) : ‖toC x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
  have hre : (toC x).re = (x.1 : ℝ) := by simp [toC]
  have him : (toC x).im = (x.2 : ℝ) := by simp [toC]
  calc
    ‖toC x‖ ≤ |(toC x).re| + |(toC x).im| := Complex.norm_le_abs_re_add_abs_im (toC x)
    _ = |(x.1 : ℝ)| + |(x.2 : ℝ)| := by rw [hre, him]

private lemma d0_bound : ‖toC (d2477Q 0)‖ ≤ 1 / 1000 := by
  have h1 := norm_toC_le (d2477Q 0)
  have h2 : |((d2477Q 0).1 : ℝ)| + |((d2477Q 0).2 : ℝ)| ≤ 1 / 1000 := by
    norm_num [d2477Q, sumRangeQ, qAdd, qScale, qPow, qMul, z0Q, c2477, Nat.choose]
  linarith

private lemma d1_bound : 1 / 15 ≤ ‖toC (d2477Q 1)‖ := by
  have h1 : |(toC (d2477Q 1)).im| ≤ ‖toC (d2477Q 1)‖ := Complex.abs_im_le_norm _
  have him : (toC (d2477Q 1)).im = ((d2477Q 1).2 : ℝ) := by simp [toC]
  rw [him] at h1
  have h2 : (1 / 15 : ℝ) ≤ |((d2477Q 1).2 : ℝ)| := by
    norm_num [d2477Q, sumRangeQ, qAdd, qScale, qPow, qMul, z0Q, c2477, Nat.choose]
  linarith

private lemma higher_bound :
    ∑ k ∈ Finset.Ico 2 14, ‖toC (d2477Q k)‖ * (1 / 2 : ℝ) ^ k ≤ 1 / 100 := by
  have hle : ∑ k ∈ Finset.Ico 2 14, ‖toC (d2477Q k)‖ * (1 / 2 : ℝ) ^ k ≤
      ∑ k ∈ Finset.Ico 2 14, (|((d2477Q k).1 : ℝ)| + |((d2477Q k).2 : ℝ)|) * (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_right (norm_toC_le (d2477Q k)) (by positivity)
  have hnum : ∑ k ∈ Finset.Ico 2 14, (|((d2477Q k).1 : ℝ)| + |((d2477Q k).2 : ℝ)|) * (1 / 2 : ℝ) ^ k ≤
      1 / 100 := by
    norm_num [Finset.sum_Ico_succ_top, d2477Q, sumRangeQ, qAdd, qScale, qPow, qMul, z0Q, c2477, Nat.choose]
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have hpq : (1 : ℕ) < 2 := by decide
  have hbpos : ∀ j : Fin 2, 0 < b2477 j := by
    intro j
    fin_cases j <;> norm_num [b2477]
  have hab : ∀ i : Fin 1, b2477 (Fin.castLE hpq.le i) < a2477 i := by
    intro i
    fin_cases i
    norm_num [a2477, b2477]
  have hzeros : ∀ z : ℂ, f2477 z = 0 → z.im = 0 ∧ z.re < 0 := by
    intro z hz
    rw [← kalmykovKarp_eq_f2477] at hz
    exact hprop 1 2 hpq a2477 b2477 hbpos hab z hz
  have hnz : ∀ z ∈ closure (Metric.ball z0C (1 / 2)), f2477 z ≠ 0 := by
    intro z hz hfz
    have hcl : z ∈ Metric.closedBall z0C (1 / 2) := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    have him : |(z - z0C).im| ≤ ‖z - z0C‖ := Complex.abs_im_le_norm _
    have hz0im : z0C.im = 173 / 100 := by simp [z0C, toC, z0Q]
    have hzim : z.im = 0 := (hzeros z hfz).1
    simp only [Complex.sub_im, hzim, hz0im] at him
    norm_num at him
    linarith
  have hnorm_z0 : ‖z0C‖ ≤ 16 := by
    have hsq : ‖z0C‖ ^ 2 ≤ (16 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, z0C, toC, z0Q]
      norm_num
    nlinarith [norm_nonneg z0C]
  have hsub18 : closure (Metric.ball z0C (1 / 2)) ⊆ Metric.ball 0 18 := by
    intro z hz
    have hcl : z ∈ Metric.closedBall z0C (1 / 2) := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - z0C‖ + ‖z0C‖ := by
      simpa using norm_add_le (z - z0C) z0C
    linarith
  have hdiff_f : DiffContOnCl ℂ f2477 (Metric.ball z0C (1 / 2)) := by
    have hd : DifferentiableOn ℂ f2477 (closure (Metric.ball z0C (1 / 2))) :=
      f2477_diffOn_ball18.mono hsub18
    exact ⟨hd.mono subset_closure, hd.continuousOn⟩
  have hdiff_inv : DiffContOnCl ℂ (f2477⁻¹) (Metric.ball z0C (1 / 2)) :=
    hdiff_f.inv hnz
  have hfront : ∀ z ∈ frontier (Metric.ball z0C (1 / 2)), ‖(f2477 z)⁻¹‖ ≤ 100 := by
    intro z hz
    have hcl : z ∈ Metric.closedBall z0C (1 / 2) := Metric.closure_ball_subset_closedBall hz.1
    have hnot : z ∉ Metric.ball z0C (1 / 2) := by
      intro hb
      exact hz.2 ((Metric.isOpen_ball (x := z0C) (ε := (1 / 2 : ℝ))).interior_eq.symm ▸ hb)
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have hsph : ‖z - z0C‖ = 1 / 2 := le_antisymm hcl hnot
    set w := z - z0C with hw_def
    have hz_eq : z = z0C + w := by ring
    have hz17 : ‖z‖ ≤ 17 := by
      have htri : ‖z‖ ≤ ‖w‖ + ‖z0C‖ := by
        simpa [hw_def] using norm_add_le (z - z0C) z0C
      linarith
    have htail := f2477_sub_P2477_bound hz17
    have hP : P2477 z = toC (d2477Q 0) + toC (d2477Q 1) * w +
        ∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k := by
      rw [hz_eq, P2477_shift]
      have hsplit : Finset.range 14 = {0, 1} ∪ Finset.Ico 2 14 := by decide
      rw [hsplit, Finset.sum_union (by decide)]
      simp [pow_zero, pow_one, add_assoc]
    have hhigh : ‖∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖ ≤ 1 / 100 := by
      calc
        ‖∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖
          ≤ ∑ k ∈ Finset.Ico 2 14, ‖toC (d2477Q k) * w ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Ico 2 14, ‖toC (d2477Q k)‖ * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [norm_mul, norm_pow, hsph]
        _ ≤ 1 / 100 := higher_bound
    have hd0 := d0_bound
    have hd1 := d1_bound
    have hP_lb : 1 / 50 ≤ ‖P2477 z‖ := by
      have htri1 : ‖toC (d2477Q 1) * w‖ ≤ ‖P2477 z‖ + ‖toC (d2477Q 0)‖ +
          ‖∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖ := by
        have hdecomp : toC (d2477Q 1) * w = P2477 z - toC (d2477Q 0) -
            ∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k := by
          rw [hP]; ring
        rw [hdecomp]
        calc
          ‖P2477 z - toC (d2477Q 0) - ∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖
            ≤ ‖P2477 z - toC (d2477Q 0)‖ + ‖∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖ :=
              norm_sub_le _ _
          _ ≤ (‖P2477 z‖ + ‖toC (d2477Q 0)‖) + ‖∑ k ∈ Finset.Ico 2 14, toC (d2477Q k) * w ^ k‖ := by
              gcongr
              exact norm_sub_le _ _
      rw [norm_mul, hsph] at htri1
      linarith
    have hf_lb : 1 / 100 ≤ ‖f2477 z‖ := by
      have htri2 : ‖P2477 z‖ ≤ ‖f2477 z‖ + ‖f2477 z - P2477 z‖ := by
        simpa using norm_sub_le (f2477 z) (f2477 z - P2477 z)
      linarith
    rw [norm_inv]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by norm_num; linarith)
  have hmmp : ‖(f2477 z0C)⁻¹‖ ≤ 100 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff_inv hfront
      (subset_closure (Metric.mem_ball_self (by norm_num)))
  have hf0_ub : ‖f2477 z0C‖ ≤ 1 / 500 := by
    have htail0 := f2477_sub_P2477_bound (z := z0C) (by linarith)
    have hP0 : P2477 z0C = toC (d2477Q 0) := by
      have h := P2477_shift 0
      rw [add_zero] at h
      rw [h]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (by decide))
    have htri0 : ‖f2477 z0C‖ ≤ ‖f2477 z0C - P2477 z0C‖ + ‖P2477 z0C‖ := by
      simpa using norm_add_le (f2477 z0C - P2477 z0C) (P2477 z0C)
    rw [hP0] at htail0 htri0
    have hd0 := d0_bound
    linarith
  have hpos0 : 0 < ‖f2477 z0C‖ := norm_pos_iff.mpr (hnz z0C (subset_closure (Metric.mem_ball_self (by norm_num))))
  rw [norm_inv] at hmmp
  have hge0 : (1 / 100 : ℝ) ≤ ‖f2477 z0C‖ := by
    have h := (inv_le_comm₀ hpos0 (by norm_num : (0 : ℝ) < 100)).1 hmmp
    linarith
  linarith
