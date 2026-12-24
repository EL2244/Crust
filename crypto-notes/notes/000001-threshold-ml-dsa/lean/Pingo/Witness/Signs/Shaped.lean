import Pingo.Witness.Signs.Turned
import Pingo.Witness.Opened
import Pingo.Squares.Witness.Shape

/-! # Pingo: the dealers of the claims with a number for the rate sign on ideal coins

On a rest with one small constant the program Shape gives a constant `κ` that passes. So the printed network reaches `Job.needs` under the three dealers on a
ramp that take `κ` from Shape, with exact draws and all strings that fit, if one is not void. The limits are those of `Game/Honest/Witness/Keyed`, and the path
fixes one string. The test on the nonces alone still takes off the fraction. -/
noncomputable section
namespace Pingo.Honest.Keyed.Aimed
open Classical Finset Function Common Common.Threshold Toy
open Pingo.Coin (Row rows varpi)
open Pingo.Witness Squares
variable {ρ : Row}

/-- The rest with the constant `n` in the third polynomial. -/
def lone (n : ℤ) (p : Fin 11) (k : Fin 256) : ℤ := if p = 2 ∧ k = 0 then n else 0
theorem lone_shaped (row : ρ ∈ rows) {n D : ℤ} (hD : 0 < D) (hn : |n| ≤ 2 * D) :
    (∀ t, t ≠ 0 → shaped ρ (lone n) D t = 0) ∧ 0 ≤ shaped ρ (lone n) D 0 ∧ Spread ρ (shaped ρ (lone n) D) := by
  have hw := (rowsWide ρ row).1
  obtain ⟨f₁, f₂, f₃⟩ := (by decide +kernel : ∀ r ∈ rows, Rate.reserveQ r ≤ 1 / 2 ∧ 10 ^ 8 ≤ variance r false ∧ 42000 ≤ r.Bt) ρ row
  have ω : reserve ρ ≤ 1 / 2 := by rw [Rate.reserve_eq]; simpa using (Rat.cast_le (K := ℝ)).2 f₁
  have off j t (ht : t ≠ 0) : lone n j t = 0 := if_neg fun e => ht e.2
  have ld (t : Fin 128) (ht : t ≠ 0) : load ρ (lone n) D t = 0 := by
    have h : (t.castLE (by omega) : Fin 256) ≠ 0 := fun e => ht (Fin.ext (by simpa using congrArg Fin.val e))
    have : ∀ j, Relation.spin (lone n j) (Relation.adjoint (lone n j)) (t.castLE (by omega)) = 0 := fun j => by
      rw [Squares.Witness.spin_flat (off j) (fun t ht => by rw [Relation.adjoint, if_neg ht, off _ _ (neg_ne_zero.2 ht), neg_zero]), if_neg h]
    simp [load, energy, this]
  have e k : goal ρ (lone n) D k = goal ρ (lone n) D 0 := by simp only [goal, Squares.Witness.atRoots_flat ld]
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have sp k : Rate.spectrum ρ (fun j t => lone n j t / D) k ≤ 4 / 10 ^ 8 := by
    rw [Rate.spectrum, sum_eq_single 2 (fun p _ hp => by simp [lone, hp, Glaze.value]) (by simp),
      show (fun t => (lone n 2 t : ℝ) / D) = Glaze.Witness.const (n / D) from funext fun k => by
        simp only [lone, Glaze.Witness.const, true_and]; split_ifs <;> simp,
      Glaze.Witness.value_const, Complex.norm_real, Real.norm_eq_abs]
    have a : |(n : ℝ) / D| ≤ 2 := by rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]; exact_mod_cast hn
    exact div_le_div₀ (by norm_num) (by nlinarith [abs_nonneg ((n : ℝ) / D)]) (by norm_num) (by exact_mod_cast f₂)
  have g : goal ρ (lone n) D 0 ≤ 5911 * 2 ^ 32 := by
    have a := (abs_le.1 (Rate.goal_near hw ω hD (fun k => (sp k).trans (by norm_num)) 0)).2
    have b : max √(Rate.gain ρ * Rate.spectrum ρ (fun j t => lone n j t / D) 0) (2⁻¹ ^ 10 * varpi) ≤ 5910 :=
      max_le (Real.sqrt_le_iff.2 ⟨by norm_num, (mul_le_mul (Rate.gain_mem hw ω).2 (sp 0) (Rate.spectrum_nonneg hw _ _) (by norm_num)).trans
        (by norm_num)⟩) (by linarith [Rate.varpi_mem.2])
    have : (goal ρ (lone n) D 0 : ℝ) ≤ 5911 * 2 ^ 32 := by linarith
    exact_mod_cast this
  obtain ⟨k1, k2, k3⟩ := Squares.Witness.shaped_flat e (le_goal hw 0).1 (by omega)
  refine ⟨k1, k2, ?_⟩
  have w : ∀ t, t ≠ 0 → Relation.whole (shaped ρ (lone n) D) t = 0 := fun t ht => by
    have : t.val ≠ 0 := fun e => ht (Fin.ext e)
    unfold Relation.whole
    split_ifs
    · exact k1 _ fun e => this (congrArg Fin.val e)
    · rw [k1 _ fun e => by have := congrArg Fin.val e; simp at this; omega, neg_zero]
    · rfl
  have w0 : Relation.whole (shaped ρ (lone n) D) 0 = shaped ρ (lone n) D 0 := rfl
  have k4 := mul_le_mul (show shaped ρ (lone n) D 0 ≤ 6000 by omega) (show shaped ρ (lone n) D 0 ≤ 6000 by omega) k2 (by norm_num)
  simp only [Spread, Squares.Witness.spin_flat w w, w0, if_true, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_ite_eq', mem_univ, sub_self, mul_zero]
  have : (42000 : ℤ) ≤ ρ.Bt := by exact_mod_cast f₃
  exact ⟨by nlinarith, sq_nonneg _⟩

/-- **The dealers of the claims**, on the ten rows on a ramp: Shape as the rule, with the key check, with the test of range beside it, or with line 4
of Shape as the test. -/
def ShapedNeeds : Prop := ∀ (ρ : Row) (row : ρ ∈ rows), ρ.key = .ramp → ∀ x ∈ Opened.dealers ρ, ∀ tw : Twists, tw.Fit → (∃ w, ¬ tw.void w) →
  ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f →
  let deal := given ((rampOf ρ).deal ρ x.1) x.2; let Γ := design ρ (few_signers row) tw Pair (deal.map Prod.swap)
  (∃ U, Γ.Proper C ((rampOf ρ).handed x.1 U C) deal) ∧ ∀ S j (msg : Bytes × Bytes), msg.1.length < 256 →
    let J := one (Γ := Γ) S j msg fun φ _ => (1024 : Fq)⁻¹ • modq (show Pair from φ).1
    J.Fit C ∧ J.Deals ∧ 0 < (static Γ).adv (rom Γ) C J.needs J.network
theorem shapedNeeds : ShapedNeeds := fun ρ row ramp x hx tw fits ⟨w, live⟩ C few => by
  intro deal Γ
  obtain ⟨U, -, -, -, -, hC, hU, -, keep, -⟩ := ramp_met row ramp few
  have size := Coin.Proof.rowSizes.2 ρ row
  have hA := size.active; have hT := size.corrupt
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active - 1) (by
    rw [card_univ, Fintype.card_fin]; omega)
  let d : (rampOf ρ).Draw ρ := ⟨Pi.single ⟨V, hV⟩ ((1260 : ℤ) • unit, 0), 0⟩
  have total : d.total = ((1260 : ℤ) • unit, 0) := by simp [Ramp.Draw.total, d]
  let D : ℤ := 1024 * Ramp.scale ρ
  have L0 := Ramp.Proof.scale_pos row
  have D0 : 0 < D := by positivity
  have D1 : (D : ℝ) ≠ 0 := by positivity
  have rule (y : Fin 11 → Fin 256 → ℤ) : x.1 (fun p k => y p k / D) = shaped ρ y D := by
    simp only [Opened.dealers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Rate.rampRule, shapeRule, Ramp.program, mul_div_cancel₀ _ D1, -Int.cast_mul, D]
  have grid i A (hi : i ∈ A) : ∃ n : ℤ, |n| ≤ 2 * D ∧ (d.part x.1 i A).rest = fun p k => (lone n p k : ℝ) / D := by
    have r p k : (d.part x.1 i A).rest p k = if p = 2 ∧ k = 0 then (if i ∉ V then (1260 : ℝ) / #(A \ V) else 0) / 1024 else 0 := by
      simp only [Ramp.Draw.part, sum_filter]
      rw [sum_eq_single ⟨V, hV⟩ (fun u _ hu => by simp [d, hu, Game.Ramp.coeff_zero]) (by simp)]
      simp only [d, Pi.single_eq_same, coeff_unit, Pi.zero_apply, smul_zero, ite_self, sum_const_zero, Game.Ramp.coeff_zero]
      split_ifs <;> simp
    by_cases e : i ∈ V
    · exact ⟨0, by simpa using D0.le, funext₂ fun p k => by simp [r, lone, e]⟩
    have pos : 0 < #(A \ V) := card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, e⟩⟩
    have le : #(A \ V) ≤ Ramp.holders ρ := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ A) (Subset.refl V))
      rw [card_univ_sdiff, Fintype.card_fin, hV] at this
      rw [Ramp.holders]; omega
    obtain ⟨n, hn⟩ := (by decide +kernel : ∀ r ∈ rows, r.key = .ramp → ∀ c ∈ Icc 1 (Ramp.holders r), c ∣ 1260 * Ramp.scale r) ρ row ramp _
      (mem_Icc.2 ⟨pos, le⟩)
    have := Nat.le_mul_of_pos_left n pos
    refine ⟨n, by rw [Nat.abs_cast]; omega, funext₂ fun p k => ?_⟩
    have hn' : (1260 : ℝ) * Ramp.scale ρ = #(A \ V) * n := by exact_mod_cast hn
    simp only [r, lone, if_pos e, D]
    split_ifs
    · push_cast; field_simp; linarith
    · simp
  have good i A (hi : i ∈ A) : let y := d.store x.1 i A; y.Passes ρ ∧ Level y ∧ Spread ρ y.kappa ∧ Rate.Ranged y := by
    obtain ⟨n, hn, e⟩ := grid i A hi
    obtain ⟨a, b, c⟩ := lone_shaped row D0 hn
    have s : d.store x.1 i A = ⟨(d.part x.1 i A).share, fun p k => lone n p k / D, shaped ρ (lone n) D⟩ :=
      (if_pos hi).trans (by rw [← rule, ← e]; rfl)
    rw [s]
    refine ⟨(shaped' ρ _ _ _ (Relation.allTuned ρ row).deviation (rowsWide ρ row).1 D0).1.1 c, ⟨a, b⟩, c, fun p k => le_trans (b := 2) ?_ ?_⟩
    · have D2 : (0 : ℝ) < D := by exact_mod_cast D0
      show |(lone n p k : ℝ) / D| ≤ 2
      rw [abs_div, abs_of_pos D2, div_le_iff₀ D2, lone]
      split_ifs
      · exact_mod_cast hn
      · simpa using D2.le
    · split_ifs <;> norm_num
  obtain ⟨-, -, v1, v2, w1, w2⟩ := keep.pos
  have all {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) (z) : Ramp.wide x z ≠ 0 := by
    rw [Ramp.wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  have mem : ((Ramp.frac d.total, d.store x.1), Ramp.int d.total) ∈ ((rampOf ρ).deal ρ x.1).support := (PMF.mem_support_map_iff ..).2
    ⟨d, (PMF.mem_support_bind_iff ..).2 ⟨d.piece, by
      rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => all v1 v2 _, (PMF.mem_support_bind_iff ..).2 ⟨0, by
      rw [PMF.mem_support_iff, indep_apply]
      exact prod_ne_zero_iff.2 fun _ _ => by rw [Game.Ramp.map_add_apply]; exact all w1 w2 _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, rfl⟩
  obtain ⟨pass, strict⟩ : x.2 ((Ramp.frac d.total, d.store x.1), Ramp.int d.total) ∧
      ∀ d ∈ ((rampOf ρ).deal ρ x.1).support, x.2 d → AllPass ρ d := by
    simp only [Opened.dealers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨fun A _ i hi => (good i A hi).1, fun _ _ => id⟩
    · exact ⟨fun A _ i hi => ⟨(good i A hi).1, (good i A hi).2.2.2⟩, fun _ _ p A hA i hi => (p A hA i hi).1⟩
    · exact ⟨fun A _ i hi => (good i A hi).2.2.1, Ramp.Proof.spreads row keep⟩
  have u : (1024 : Fq) * (1024 : Fq)⁻¹ = 1 := by decide +kernel
  refine ⟨⟨U, Ramp.Proof.proper_of row keep hC hU fits strict ⟨_, mem, pass⟩⟩, fun S j msg len => ?_⟩
  intro J
  have deals : J.Deals := (Ramp.rampSigns ρ _ tw _ x.1 _ _ row keep fits strict ⟨_, mem, pass⟩ _ rfl).1
  have lt : #C < ρ.T := by omega
  refine ⟨⟨roomy_of row, rfl, lt, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩, deals,
    needs_of row fits live (d := (Ramp.int d.total, Ramp.frac d.total, d.store x.1)) ((PMF.mem_support_map_iff ..).2 ⟨_, mem_given mem pass, rfl⟩) ?_
    (fun i A => ?_) (fun A _ i hi => ⟨(good i A hi).1, (good i A hi).2.1⟩) (m := -((1024 : Fq)⁻¹ * 236)) (fun _ => ?_) ?_ lt S j len deals⟩
  · rw [total]
    refine Prod.ext (funext fun i => ?_) (funext fun _ => rfl)
    simp only [Ramp.int, unit, Pi.smul_apply, Pi.single_apply]; split_ifs <;> rfl
  · by_cases hi : i ∈ A
    · exact full_of row (good i A hi).1
    show Full ρ (d.store x.1 i A)
    unfold Ramp.Draw.store
    rw [if_neg hi]
    split_ifs <;> exact full_zero row rfl
  · rw [total, neg_neg, mul_smul]
    refine congrArg (_ • ·) (funext fun i => ?_)
    simp only [Ramp.frac, unit, modq, Pi.smul_apply, Pi.single_apply]; split_ifs <;> norm_num
  · rw [show (-((1024 : Fq)⁻¹ * 236) - 1) * 2 ^ 22 = -5160960 by linear_combination -966656 * u]
    decide +kernel
end Pingo.Honest.Keyed.Aimed
