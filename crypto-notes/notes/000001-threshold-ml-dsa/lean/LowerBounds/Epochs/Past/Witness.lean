import LowerBounds.Epochs.Past.Main
import LowerBounds.Epochs.Profiles.Main
import LowerBounds.Epochs.Witness.Plays
/-! # Witnesses and controls for moves that read earlier sets -/
noncomputable section
namespace LowerBounds.Epochs.Past.Witness
open Finset LowerBounds.Looks LowerBounds.Epochs.Witness
open scoped BigOperators InnerProductSpace

/-- Two epochs, where the parts of the second sum to what the first reader's direction shows of the key. -/
theorem exists_moving {N r : ℕ} (hN : r + 1 ≤ N) {b₀ b c : ℝ} (h0 : 0 < b₀) (hb : 0 < b) (h1 : b₀ + (b + b) ≤ 1) (hc : 0 ≤ c)
    (h2 : c * (G N (r + 1) r / b) < (1 - 1 / (r + 1 : ℕ)) ^ 2) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (X : Moving H (fun _ : Fin 2 => N) (fun _ => r + 1) fun _ => r),
      (∀ u, 1 ≤ (X.met u).error u) ∧ ‖X.key‖ ^ 2 = 1 / b₀ ∧ X.size 0 ≤ 1 / ((r + 1 : ℕ) ^ 2 * b₀) + G N (r + 1) r / b ∧
        X.size 1 ≤ 1 / ((r + 1 : ℕ) ^ 2 * (b₀ + c)) + G N (r + 1) r / b := by
  obtain ⟨w, ψ, w0, wψ, ψb, wb⟩ := exists_upper r.lt_succ_self hN hb.le fun z => absurd z hb.ne'
  have := sets_nonempty (N := N) (r := r) (by omega)
  have s0 : 0 < √b₀ := Real.sqrt_pos.2 h0
  have T0 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have long : ∀ U, c ≤ ‖ψ U‖ ^ 2 := fun U => by
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := univ) (by rw [U.2]; simpa using hN)
    have a := wψ ⟨insert i U.1, by rw [card_insert_of_notMem hi, U.2]⟩ i (mem_insert_self ..) U
    have e := wb ⟨insert i U.1, by rw [card_insert_of_notMem hi, U.2]⟩ i (mem_insert_self ..)
    have f := real_inner_mul_inner_self_le (w ⟨insert i U.1, by rw [card_insert_of_notMem hi, U.2]⟩ i) (ψ U)
    rw [a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e] at f
    simp only [even, hi, not_false_eq_true, if_true, insert_sdiff_of_notMem _ hi, sdiff_self, bot_eq_empty, insert_empty_eq,
      card_singleton, Nat.cast_one, div_one] at f
    by_contra lt
    nlinarith [mul_le_mul_of_nonneg_left (not_le.1 lt).le (div_nonneg (G_nonneg N (r + 1) r) hb.le)]
  let H := WithLp 2 (ℝ × WithLp 2 (Vec N (r + 1) × Vec N (r + 1)))
  let v : ℝ → Vec N (r + 1) → Vec N (r + 1) → H := fun a x y => WithLp.toLp 2 (a, WithLp.toLp 2 (x, y))
  have ip : ∀ a x y a' x' y', ⟪v a x y, v a' x' y'⟫_ℝ = a * a' + (⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ) := fun a x y a' x' y' =>
    (WithLp.prod_inner_apply _ _).trans (by rw [WithLp.prod_inner_apply]; simp [v, mul_comm])
  let t : Sets N r → ℝ := fun U => ((r + 1 : ℕ) * (b₀ + ‖ψ U‖ ^ 2))⁻¹
  let X : Moving H (fun _ : Fin 2 => N) (fun _ => r + 1) fun _ => r := ⟨v (√b₀)⁻¹ 0 0, fun u e S i =>
    if e = 0 then v ((r + 1 : ℕ) * √b₀)⁻¹ (w S i) 0 else v (t (u 0) * √b₀) (t (u 0) • ψ (u 0)) (w S i), fun u u' e h => by
      by_cases z : e = 0
      · simp [z]
      · rw [h 0 (Fin.pos_iff_ne_zero.2 z)]⟩
  have prod : ∀ u e S, ∀ i ∈ S.1, ⟪X.part u e S i, v √b₀ (ψ (u 0)) (ψ (u 1))⟫_ℝ = even r (S, i) (u e) := fun u e S i hi => by
    have p : 0 < b₀ + ‖ψ (u 0)‖ ^ 2 := by positivity
    fin_cases e
    · simp only [X, Fin.zero_eta, if_true, ip, wψ S i hi, inner_zero_left]
      field_simp
      ring
    · simp only [X, Fin.mk_one, one_ne_zero, if_false, ip, wψ S i hi, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc,
        Real.mul_self_sqrt h0.le, t]
      field_simp
      ring
  have key : ∀ x y, ⟪X.key, v √b₀ x y⟫_ℝ = 1 := fun x y => (ip ..).trans (by simp [s0.ne'])
  refine ⟨H, inferInstance, inferInstance, X, fun u => one_le_error _ u (φ := v √b₀ (ψ (u 0)) (ψ (u 1))) ?_ (key ..) ?_,
    by rw [← real_inner_self_eq_norm_sq, ip, ← mul_inv, Real.mul_self_sqrt h0.le]; simp, ?_, ?_⟩
  · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
    · exact (prod u e S i (mem_inter.1 hi).1).trans (by simp [even, (mem_inter.1 hi).2])
    · rw [inner_sub_left, sum_inner, sub_eq_zero]
      refine (key ..).trans (Eq.trans ?_ (sum_congr rfl (prod u e S)).symm)
      simpa [ones] using (congrArg (fun v : Vec N (r + 1) => v (u e)) (sum_even' r.lt_succ_self S)).symm
  · rw [← real_inner_self_eq_norm_sq, ip, Real.mul_self_sqrt h0.le, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [ψb (u 0), ψb (u 1)]
  all_goals refine expect_le univ_nonempty fun u _ => expect_le (pairs_nonempty r.lt_succ_self hN) fun p hp => ?_
  · simp only [Moving.met, X, if_true]
    rw [← real_inner_self_eq_norm_sq, ip, real_inner_self_eq_norm_sq, wb _ _ (mem_pairs.1 hp), ← mul_inv, mul_mul_mul_comm,
      Real.mul_self_sqrt h0.le, ← sq]
    simp
  · have q : 0 < b₀ + ‖ψ (u 0)‖ ^ 2 := by positivity
    simp only [Moving.met, X, one_ne_zero, if_false]
    rw [← real_inner_self_eq_norm_sq, ip, real_inner_self_eq_norm_sq (w _ _), wb _ _ (mem_pairs.1 hp), ← add_assoc, mul_mul_mul_comm,
      Real.mul_self_sqrt h0.le, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show t (u 0) * t (u 0) * b₀ + t (u 0) * (t (u 0) * ‖ψ (u 0)‖ ^ 2) = 1 / ((r + 1 : ℕ) ^ 2 * (b₀ + ‖ψ (u 0)‖ ^ 2)) by
        simp only [t]; field_simp]
    gcongr
    exact long _

/-- **Witness, and a control on `LowerBounds.Epochs.equal`.** At 17 of 25 with 16 read, a move that reads the first set keeps each error at 1 or more for
two epochs with a mean under 4.27, where `F^(2)` is over 4.31 and `2 G` is under 4.08. It stands for an ideal dealer that is told who was read,
its key has the squared length 50, and the parts of some set miss the key, as they must (`ClaimSharp`). -/
theorem earlier : 4.31 < many 25 17 16 2 ∧ 2 * G 25 17 16 < 4.08 ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (X : Moving H (fun _ : Fin 2 => 25) (fun _ => 17) fun _ => 16),
      (∀ u, 1 ≤ (X.met u).error u) ∧ ‖X.key‖ ^ 2 = 50 ∧ 𝔼 e, X.size e < 4.27 := by
  have a : G 25 17 16 ≤ _ := (Real.sqrt_le_iff.1 (t17_16.between ok17_16).2).2
  obtain ⟨H, i1, i2, X, h1, hk, h2, h3⟩ := exists_moving (N := 25) (r := 16) (b₀ := 0.02) (b := 0.49) (c := 0.2) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num at a ⊢; linarith)
  refine ⟨two_epochs, by norm_num at a ⊢; linarith, H, i1, i2, X, h1, hk.trans (by norm_num), ?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num at a h2 h3 ⊢
  linarith

/-- **Control.** If parts may read the set of their own epoch, one key keeps the error 1 against each reader with parts of squared length
at most 1 in all epochs, where `G` is over 2. -/
theorem present (E : ℕ) : 2 < G 25 17 16 ∧
    ∃ part : Reader (fun _ : Fin E => 25) (fun _ => 16) → Fin E → Sets 25 17 → Fin 25 → ℝ, ∀ u,
      (⟨1, part u⟩ : Scheme ℝ (fun _ : Fin E => 25) fun _ => 17).error u = 1 ∧
        ∀ e, (⟨1, part u⟩ : Scheme ℝ (fun _ : Fin E => 25) fun _ => 17).size e ≤ 1 := by
  refine ⟨by linarith [(abs_lt.1 (table.1 17 25 16 2.039 2.210 (by simp [columns])).1).1], fun u e S i => even 16 (S, i) (u e),
    fun u => ⟨dist_zero ?_, fun e => size_le _ (by norm_num) (by norm_num) fun S i => ?_⟩⟩
  · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
    · simp [even, (mem_inter.1 hi).2]
    · simpa [ones, sub_eq_zero] using (congrArg (fun v : Vec 25 17 => v (u e)) (sum_even' (r := 16) (T := 17) (by decide) S)).symm
  · simp only [even, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
    split_ifs
    · simp
    · simpa using Nat.cast_inv_le_one _

/-- At 17 of 25 with 16 read, each move that keeps all errors at 1 or more for two epochs needs a mean over 4.24, and under 4.27 its key has a
squared length over 22. -/
theorem needs {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : Moving H (fun _ : Fin 2 => 25) (fun _ => 17) fun _ => 16) (h : ∀ u, 1 ≤ (X.met u).error u) :
    4.24 < 𝔼 e, X.size e ∧ (𝔼 e, X.size e < 4.27 → 22 < ‖X.key‖ ^ 2) := by
  have := sets_nonempty (N := 25) (r := 16) (by omega)
  have m1 : 1 ≤ X.meanSquare := le_expect univ_nonempty fun u _ => one_le_pow₀ (h u)
  obtain ⟨b₀, b, p0, pb, tot, hk, hh⟩ := sharp.1 H 2 _ _ _ X (fun _ => ⟨by omega, by omega⟩) (by linarith)
  have g : 2.0385 < G 25 17 16 := by linarith [(abs_lt.1 (table.1 17 25 16 2.039 2.210 (by simp [columns])).1).1]
  have e0 := hh 0
  have e1 := hh 1
  simp only [Fin.val_zero, Fin.val_one, range_zero, sum_empty, add_zero, range_one, sum_singleton, Nat.cast_ofNat] at e0 e1
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at tot
  have q0 : 0 < b 0 := (pb 0).lt_of_ne' fun z => by linarith [e0.1 z]
  have q1 : 0 < b 1 := (pb 1).lt_of_ne' fun z => by linarith [e1.1 z]
  have v : ∀ e, X.size e / X.meanSquare ≤ X.size e := fun e => div_le_self (expect_nonneg fun u _ => (X.met u).size_nonneg e) m1
  have t0 : 2 * 2.9143 * (1 / 17) - 2.9143 ^ 2 * b₀ ≤ 1 / (17 ^ 2 * b₀) := by
    have := tangent (x := 1 / 17) p0.le (fun z => absurd z p0.ne') 2.9143
    rwa [show (1 / 17 : ℝ) ^ 2 / b₀ = 1 / (17 ^ 2 * b₀) by field_simp] at this
  have t : ∀ j, 0 < b j → ∀ c, 2 * c * 1.4277 - c ^ 2 * b j ≤ G 25 17 16 / b j := fun j hj c =>
    (tangent (x := 1.4277) hj.le (fun z => absurd z hj.ne') c).trans (div_le_div_of_nonneg_right (by norm_num at g ⊢; linarith) hj.le)
  have p1 : 0 < 1 / (17 ^ 2 * (b₀ + b 0)) := by positivity
  have p2 : 0 < 1 / (17 ^ 2 * b₀) := by positivity
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat]
  have u0 := e0.2.trans (v 0)
  have u1 := e1.2.trans (v 1)
  refine ⟨?_, fun lt => ?_⟩
  · have := t 0 q0 2.9143
    have := t 1 q1 2.9143
    linarith
  · have := t 0 q0 2.9912
    have := t 1 q1 2.9912
    have hb : b₀ < 0.0454 := by linarith
    by_contra c
    nlinarith [not_lt.1 c, sq_nonneg ‖X.key‖]

/-- **Witness.** The premise of `ClaimOrders` is met with equality in the bound. -/
theorem ordersMet (E N T : ℕ) (r : Fin E → ℕ) (hE : 1 ≤ E) (hr : ∀ e, r e < T) (hN : T ≤ N) :
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) fun _ => T),
      1 ≤ 𝔼 π : Equiv.Perm (Fin E), 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2 ∧
      ∀ e, X.size e = Profiles.value N T (Profiles.total N T r) := by
  obtain ⟨n, X, -, k, -, s⟩ := Profiles.attained E N T r hE hr hN
  refine ⟨n, X, le_expect univ_nonempty fun π _ => ?_, fun e => (expect_congr rfl (s e)).trans (expect_const (pairs_nonempty (hr e) hN) _)⟩
  have : ∀ e, Nonempty (Sets N (r (π e))) := fun e => sets_nonempty ((hr _).le.trans hN)
  exact le_expect univ_nonempty fun u _ => one_le_pow₀ (k π u)

/-- **Witness.** A move that reads nothing meets the clause on exact sums, and at `N = T` the premises of `ClaimFixed`, with `μ = 1`. -/
theorem exactMet (E N T r : ℕ) (hE : 1 ≤ E) (hr : r < T) (hN : T ≤ N) :
    ∃ (n : ℕ) (X : Moving (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) (fun _ => T) fun _ => r),
      (∀ u e S, ∑ i ∈ S.1, X.part u e S i = X.key) ∧ X.meanSquare = 1 ∧ 𝔼 e, X.size e = many N T r E := by
  obtain ⟨n, Y, h0, h1, -, h2⟩ := attained.2 E N T r hE hr hN
  have ne := sets_nonempty (N := N) (r := r) (hr.le.trans hN)
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  refine ⟨n, ⟨Y.key, fun _ => Y.part, fun _ _ _ _ => rfl⟩, fun u => h0, ?_, ?_⟩
  · refine (expect_congr rfl fun u _ => ?_).trans (expect_const univ_nonempty (1 : ℝ))
    show Y.error u ^ 2 = 1
    rw [h1 u]; norm_num
  · refine (expect_congr rfl fun e _ => ?_).trans (expect_const univ_nonempty _)
    refine (expect_congr rfl fun u _ => ?_).trans (expect_const univ_nonempty _)
    exact size_eq _ (Nat.zero_lt_of_lt hr) hN (h2 e)

/-- **Control.** Against a reader that stays, a move that reads the first set keeps the error at 1 or more with parts of mean squared length at most
1 after the first epoch. This is under a kept sharing only where `F(r)` is over 1, as at 15 or 16 read at 17 of 25. -/
theorem stays (E N T r : ℕ) (hr : r < T) (hN : T ≤ N) : ∃ (n : ℕ) (X : Moving (EuclideanSpace ℝ (Fin n)) (fun _ : Fin (E + 1) => N) (fun _ => T) fun _ => r),
    (∀ U : Sets N r, 1 ≤ (X.met fun _ => U).error (r := fun _ => r) fun _ => U) ∧ (∀ u, (X.met u).size 0 = many N T r 1) ∧ ∀ u e, e ≠ 0 → (X.met u).size e ≤ 1 := by
  obtain ⟨n, Y, -, h1, -, h2⟩ := attained.2 1 N T r le_rfl hr hN
  have ne := sets_nonempty (N := N) (r := r) (hr.le.trans hN)
  choose w w0 w1 w2 using fun U : Sets N r => exists_rest Y (r := fun _ => r) fun _ => U
  have ge : ∀ U, 1 ≤ ‖w U‖ ^ 2 := fun U => by have := w2 U; rwa [h1, one_pow] at this
  have le : ∀ U, ‖w U‖ ≤ 1 := fun U => by
    rw [← h1 fun _ => U]
    refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun y hy => ?_
    have z : ⟪y, w U⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1
      (Submodule.span_le.2 (fun x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (w0 U x hx)) hy)
    have := real_inner_le_norm (Y.key - y) (w U)
    rw [inner_sub_left, w1, z, sub_zero] at this
    rw [dist_eq_norm]
    have p : 0 < ‖w U‖ := by
      by_contra c
      have : ‖w U‖ = 0 := le_antisymm (not_lt.1 c) (norm_nonneg _)
      have g := ge U
      rw [this] at g
      norm_num at g
    exact le_of_mul_le_mul_right (by nlinarith) p
  have len : ∀ U, ‖w U‖ ^ 2 = 1 := fun U => le_antisymm (by nlinarith [le U, norm_nonneg (w U)]) (ge U)
  let X : Moving (EuclideanSpace ℝ (Fin n)) (fun _ : Fin (E + 1) => N) (fun _ => T) fun _ => r :=
    ⟨Y.key, fun u e S i => if e = 0 then Y.part 0 S i else even r (S, i) (u 0) • w (u 0), fun u u' e h => by
      by_cases z : e = 0
      · simp [z]
      · rw [h 0 (Fin.pos_iff_ne_zero.2 z)]⟩
  refine ⟨n, X, fun U => one_le_error _ _ (φ := w U) ?_ ((w1 U).trans (len U)) (len U).le, fun u => ?_, fun u e he => ?_⟩
  · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩ <;> by_cases z : e = 0
    · simp only [Moving.met, X, z, if_true]
      exact w0 U _ ⟨0, S, .inl ⟨i, hi, rfl⟩⟩
    · simp [Moving.met, X, z, even, (mem_inter.1 hi).2]
    · simp only [Moving.met, X, z, if_true]
      exact w0 U _ ⟨0, S, .inr rfl⟩
    · have s : ∑ i ∈ S.1, even r (S, i) U = 1 := by
        simpa [ones] using congrArg (fun v : Vec N (r + 1) => v U) (sum_even' hr S)
      simp only [Moving.met, X, z, if_false]
      rw [← sum_smul, s, one_smul, inner_sub_left, w1, real_inner_self_eq_norm_sq, sub_self]
  · refine size_eq _ (Nat.zero_lt_of_lt hr) hN fun p hp => ?_
    simp only [Moving.met, X, if_true]
    exact h2 0 p hp
  · refine size_le _ (Nat.zero_lt_of_lt hr) hN fun S i => ?_
    simp only [Moving.met, X, he, if_false, norm_smul, mul_pow, len, mul_one, even, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
    split_ifs
    · simp
    · simpa using Nat.cast_inv_le_one _

end LowerBounds.Epochs.Past.Witness
