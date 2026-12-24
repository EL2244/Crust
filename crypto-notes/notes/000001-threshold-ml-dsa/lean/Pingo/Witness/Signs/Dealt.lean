import Pingo.Witness.Signs.Small

/-! # Pingo: a deal on a ramp with small rests, and Combine under its key

One piece of one step below zero gives the key `-1` in the third polynomial, the fraction `1023/1024` and rests of at most `1/1024`. -/
noncomputable section
namespace Pingo.Honest.Keyed.Coded
open Classical Finset Function Common Toy Aimed
open Pingo.Coin (Row rows varpi)
open Pingo.Witness Squares
open JointTest (parts offsetVec Rules)
variable {ρ : Row}

/-! ## The deal -/
theorem lone_passes (row : ρ ∈ rows) {n D : ℤ} (hD : 0 < D) (hn : |n| ≤ 2 * D) (share) :
    let x : Part := ⟨share, fun p k => lone n p k / D, shaped ρ (lone n) D⟩
    x.Passes ρ ∧ Level x ∧ 5000 ≤ x.kappa 0 ∧ Spread ρ x.kappa := by
  intro x
  obtain ⟨a, b, c⟩ := lone_shaped row hD hn
  have p : x.Passes ρ := (shaped' ρ _ _ _ (Relation.allTuned ρ row).deviation (rowsWide ρ row).1 hD).1.1 c
  refine ⟨p, ⟨a, b⟩, ?_, c⟩
  have k := p.2.1 0
  rw [value_kappa, Squares.val, sum_eq_single 0 (fun t _ ht => by rw [show x.kappa t = 0 from a t ht]; simp) (by simp), le_div_iff₀ Squares.varpi_pos] at k
  simp only [if_true, wave, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at k
  have : (5000 : ℝ) ≤ x.kappa 0 := by linarith [Rate.varpi_mem.1]
  exact_mod_cast this
theorem small_deal (row : ρ ∈ rows) (ramp : ρ.key = .ramp) : ∀ x ∈ Opened.dealers ρ, ∃ d ∈ ((rampOf ρ).deal ρ x.1).support, x.2 d ∧
    (∀ d ∈ ((rampOf ρ).deal ρ x.1).support, x.2 d → AllPass ρ d) ∧ d.2 = (-unit, 0) ∧ d.1.1 = ((1023 : ℤ) • unit, 0) ∧
    (∀ i A, Small (1024 * Ramp.scale ρ) (d.1.2 i A)) ∧ ∀ A, #A = ρ.active → ∀ i ∈ A, (d.1.2 i A).Passes ρ ∧ Level (d.1.2 i A) := by
  intro x hx
  obtain ⟨-, -, -, -, -, -, -, -, keep, -⟩ := ramp_met row ramp (C := ∅) (Nat.zero_le _)
  have size := Coin.Proof.rowSizes.2 ρ row
  have hA := size.active; have hT := size.corrupt
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active - 1) (by
    rw [card_univ, Fintype.card_fin]; omega)
  let d : (rampOf ρ).Draw ρ := ⟨Pi.single ⟨V, hV⟩ ((-1 : ℤ) • unit, 0), 0⟩
  have total : d.total = ((-1 : ℤ) • unit, 0) := by simp [Ramp.Draw.total, d]
  let D : ℤ := 1024 * Ramp.scale ρ
  have L0 := Ramp.Proof.scale_pos row
  have D0 : 1024 ≤ D := by omega
  have D1 : (1024 : ℝ) ≤ D := by exact_mod_cast D0
  let t i A : ℝ := (if i ∉ V then (-1 : ℝ) / #(A \ V) else 0) / 1024
  have r i A p k : (d.part x.1 i A).rest p k = if p = 2 ∧ k = 0 then t i A else 0 := by
    simp only [Ramp.Draw.part, sum_filter, t]
    rw [sum_eq_single ⟨V, hV⟩ (fun u _ hu => by simp [d, hu, Game.Ramp.coeff_zero]) (by simp)]
    simp only [d, Pi.single_eq_same, coeff_unit, Pi.zero_apply, smul_zero, ite_self, sum_const_zero, Game.Ramp.coeff_zero]
    split_ifs <;> simp
  have t0 i A : |D * t i A| ≤ D / 1024 := by
    rw [abs_mul, abs_of_pos (by linarith), div_eq_mul_inv (D : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_div, Nat.abs_ofNat, ← one_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    split_ifs
    exacts [by simp, div_small (by norm_num) _]
  have sc i A (f : ℝ → ℤ) (f0 : f 0 = 0) : (fun p k => f (D * (d.part x.1 i A).rest p k)) = lone (f (D * t i A)) :=
    funext₂ fun p k => by simp only [r, lone]; split_ifs <;> simp [f0]
  have rule i A : ∃ m : ℤ, |m - D * t i A| ≤ 1 ∧ (∀ n : ℤ, D * t i A = n → m = n) ∧ (d.part x.1 i A).kappa = shaped ρ (lone m) D := by
    have a : ∃ m : ℤ, |m - D * t i A| ≤ 1 ∧ (∀ n : ℤ, D * t i A = n → m = n) ∧ Rate.rampRule ρ (d.part x.1 i A).rest = shaped ρ (lone m) D :=
      ⟨round (D * t i A), by rw [abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num), fun n e => by rw [e, round_intCast],
        congrArg (shaped ρ · D) (sc i A round round_zero)⟩
    simp only [Opened.dealers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [a, a, ⟨⌊D * t i A⌋, by
      have := Int.floor_le (D * t i A); have := Int.lt_floor_add_one (D * t i A); rw [abs_le]; constructor <;> linarith,
      fun n e => by rw [e, Int.floor_intCast], congrArg (shaped ρ · D) (sc i A Int.floor Int.floor_zero)⟩]
  have near {m : ℤ} {i A} (h : |m - D * t i A| ≤ 1) : |m| ≤ 2 * D := by
    have : |(m : ℝ)| ≤ 2 * D := by have := abs_sub_abs_le_abs_sub (m : ℝ) (D * t i A); linarith [t0 i A]
    exact_mod_cast this
  have good i A (hA : #A = ρ.active) (hi : i ∈ A) : let y := d.store x.1 i A; y.Passes ρ ∧ Level y ∧ Spread ρ y.kappa ∧ Rate.Ranged y := by
    obtain ⟨m, m₁, m₂, m₃⟩ := rule i A
    obtain ⟨n, hn⟩ : ∃ n : ℤ, D * t i A = n := by
      by_cases e : i ∈ V
      · exact ⟨0, by simp [t, e]⟩
      obtain ⟨n, hn⟩ := Ramp.Proof.dvd_scale row hA hV
      have pos : (#(A \ V) : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, e⟩⟩).ne'
      refine ⟨-n, ?_⟩
      simp only [t, D, if_pos e, hn]; push_cast; field_simp
    obtain rfl := m₂ n hn
    have s : d.store x.1 i A = ⟨(d.part x.1 i A).share, fun p k => lone m p k / D, shaped ρ (lone m) D⟩ := by
      refine (if_pos hi).trans ?_
      rw [← m₃, show (fun p k => (lone m p k : ℝ) / D) = (d.part x.1 i A).rest from funext₂ fun p k => by
        simp only [r, lone]; split_ifs
        · rw [← hn, mul_div_cancel_left₀ _ (by linarith)]
        · simp]
    obtain ⟨a, b, -, c⟩ := lone_passes row (by omega) (near m₁) (d.part x.1 i A).share
    rw [s]
    refine ⟨a, b, c, fun p k => le_trans (b := 2) ?_ (by split_ifs <;> norm_num)⟩
    show |(lone m p k : ℝ) / D| ≤ 2
    rw [abs_div, abs_of_pos (a := (D : ℝ)) (by linarith), div_le_iff₀ (by linarith), lone]
    split_ifs
    · exact_mod_cast near m₁
    · simp; omega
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
    · exact ⟨fun A h i hi => (good i A h hi).1, fun _ _ => id⟩
    · exact ⟨fun A h i hi => ⟨(good i A h hi).1, (good i A h hi).2.2.2⟩, fun _ _ p A hA i hi => (p A hA i hi).1⟩
    · exact ⟨fun A h i hi => (good i A h hi).2.2.1, Ramp.Proof.spreads row keep⟩
  refine ⟨_, mem, pass, strict, ?_, ?_, fun i A => ?_, fun A h i hi => ⟨(good i A h hi).1, (good i A h hi).2.1⟩⟩
  · rw [total]
    refine Prod.ext (funext fun i => ?_) (funext fun _ => rfl)
    simp only [Ramp.int, unit, Pi.smul_apply, Pi.neg_apply, Pi.single_apply]; split_ifs <;> rfl
  · rw [total]
    refine Prod.ext (funext fun i => ?_) (funext fun _ => rfl)
    simp only [Ramp.frac, unit, Pi.smul_apply, Pi.single_apply]; split_ifs <;> rfl
  show Small D (d.store x.1 i A)
  unfold Ramp.Draw.store
  split_ifs
  any_goals exact .inl rfl
  obtain ⟨m, m₁, -, m₃⟩ := rule i A
  obtain ⟨-, b, c, -⟩ := lone_passes row (by omega) (near m₁) 0
  refine .inr ⟨by rw [Level, m₃]; exact b, m₃ ▸ c, _, sc i A round round_zero, ?_⟩
  have : (512 : ℝ) * |(round (D * t i A) : ℝ)| ≤ D := by
    have := abs_sub_abs_le_abs_sub (round (D * t i A) : ℝ) (D * t i A)
    have := (abs_sub_comm ..).trans_le (abs_sub_round (D * t i A))
    linarith [t0 i A]
  exact_mod_cast this

/-! ## The matrix, the key and Combine -/
/-- The matrix whose only entry is the constant `-(2²² + 512)`, in the first row and the third column. -/
def gate' : Mat := fun i j k => if i = 0 ∧ j = 2 ∧ k = 0 then -4194816 else 0
/-- The nonce of each signer: the constant 100 in the fourth polynomial. -/
def nonce' : Nonce := Pi.single 768 100
/-- The matrix and the image of the key. -/
def key' : KeyOnly.Public := ((0, gate'), image gate' (-unit, 0))
theorem gate_app' (z : Vec 5 Fq) (i) : gate'.app z i = if i.divNat = 0 then -4194816 * z (finProdFinEquiv (2, i.modNat)) else 0 := by
  rw [Mat.app, sum_eq_single 2 (fun j _ hj => by simp [ringMul, gate', hj]) (by simp), ringMul,
    sum_eq_single i.modNat (fun e _ he => by simp [gate', sub_eq_zero, he.symm]) (by simp)]
  simp [gate']
theorem gate_zero' {z : Vec 5 ℤ} (h : ∀ i : Fin (5 * 256), i.divNat = 2 → z i = 0) : gate'.app (modq z) = 0 := funext fun i => by
  rw [gate_app', modq, h _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (2, i.modNat)))]; simp
theorem nonce_off' (i : Fin (5 * 256)) (h : i.divNat = 2) : (parts nonce').1 i = 0 :=
  Pi.single_eq_of_ne (fun e => by have := congrArg Fin.val e; have := congrArg Fin.val h; simp at *; omega) _
theorem image_nonce' : image gate' (parts nonce') = 0 := by
  have : (parts nonce').2 = 0 := funext fun i => Pi.single_eq_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _
  rw [Common.image, gate_zero' nonce_off', this, modq_zero, add_zero]
theorem nonce_small' (i) : |nonce' i| ≤ 100 := by simp only [nonce', Pi.single_apply]; split_ifs <;> simp
theorem nonce_ne' {T : ℕ} (pos : 0 < T) : T • parts nonce' ≠ 0 := fun e => by
  have := congrFun (congrArg Prod.fst e) 768
  rw [Prod.smul_fst, Pi.smul_apply, show (parts nonce').1 768 = 100 by decide +kernel, nsmul_eq_mul] at this
  exact absurd this (by positivity)
theorem gate_unit' : gate'.app (modq unit) = (-4194816 : Fq) • Pi.single 0 1 := funext fun i => by
  have := i.2
  simp only [gate_app', modq, unit, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_zero, show ((2 : Fin 5) : ℕ) = 2 from rfl, show ((512 : Fin (5 * 256)) : ℕ) = 512 from rfl]
  split_ifs <;> first | omega | simp
theorem scaled' : scaleUp key'.pk.t1 = (4194304 : Fq) • Pi.single 0 1 := funext fun i => by
  have e : key'.2 i = if i = 0 then 4194816 else 0 := by
    rw [key', Common.image, modq_neg, app_neg, gate_unit', modq_zero, add_zero, ← neg_smul, neg_neg]
    simp [Pi.single_apply]
  show (((high key'.2 i).val * 2 ^ 13 : Fq)) = _
  rw [high_form, e, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> decide +kernel
theorem key_ne' : key'.pk.t1 ≠ 0 := fun e => by
  have := congrFun scaled' 0
  rw [e] at this
  revert this; decide +kernel
theorem scale_one (i : Fin (6 * 256)) : scale challenge (Pi.single 0 1 : Vec 6 Fq) i = if i.divNat = 0 then (challenge i.modNat : Fq) else 0 := by
  rw [Common.scale, ringMul, sum_eq_single 0 (fun e _ he => by
    rw [Pi.single_eq_of_ne (fun z => he (Fin.ext (by
      have := congrArg Fin.val z; rw [finProdFinEquiv_apply_val] at this; simp at this ⊢; omega))), mul_zero]) (by simp)]
  simp only [Fin.zero_le, if_true, sub_zero, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero]
  split_ifs <;> first | omega | simp
theorem near_zero {s : Fq} (h : s = -512 ∨ s = 0 ∨ s = 512) : useHint false s = 0 ∧ s.valMinAbs.natAbs ≤ 512 := by
  rcases h with rfl | rfl | rfl <;> constructor <;> decide +kernel
theorem far_zero (b : Bool) : useHint b (4186624 : Fq) ≠ 0 := by cases b <;> decide +kernel
theorem combine_none {k w c z} (i) (h : ∀ b, useHint b (rounded k c.c z i) ≠ w i) : combine k w c z = none := by
  unfold combine
  dsimp only
  rw [if_neg]
  rintro ⟨-, e, -⟩
  exact h _ (e i)
variable {T : ℕ} (hT : T ≤ 17) (o) (m : Fq)
theorem rounded_key' : rounded key'.pk challenge (modq (offsetVec o) + (modq (T • parts nonce').1 + scale challenge (m • modq unit))) =
    (m * -4194816 - 4194304) • scale challenge (Pi.single 0 1) := by
  have y : gate'.app (modq (T • parts nonce').1) = 0 := gate_zero' fun i h => by simp [nonce_off' i h]
  rw [rounded, scaled', show key'.pk.A = gate' from rfl, app_add, app_add, gate_zero' (offset_off o), y, app_scale, app_smul, gate_unit',
    smul_smul, scale_smul, scale_smul, zero_add, zero_add, sub_smul]
include hT
theorem high_key' (dev) : (Rules.spec T dev).high key' 0 0 = 0 := funext fun i => by
  have p : (Rules.spec T dev).point key' 0 = fun _ => (4092 * T : Fq) := by
    rw [Rules.point, show key'.1.2 = gate' from rfl, gate_zero' (offset_off _), add_zero]
    funext i; show (8184 * ((0 : ZMod (2 ^ 10)).val : Fq) + 4092 * (T : Fq)) = _; simp
  have z : ∀ T ≤ 17, useHint false (4092 * (T : ℕ) : Fq) = 0 := by decide +kernel
  rw [Rules.high, p, show (Rules.spec T dev).move key' 0 0 i = 0 from if_neg (by simp), highBits_form, z T hT]; simp
theorem signs' : (combine key'.pk 0 pick.2 (modq (offsetVec o) + (modq (T • parts nonce').1 + scale challenge (modq (-unit))))).isSome := by
  have r := rounded_key' (T := T) o (-1)
  rw [neg_one_smul, ← modq_neg, show (-1 * -4194816 - 4194304 : Fq) = 512 by norm_num] at r
  have v (i) : ∃ s, (s = -512 ∨ s = 0 ∨ s = 512) ∧ ((512 : Fq) • scale challenge (Pi.single 0 1 : Vec 6 Fq)) i = s := by
    rw [Pi.smul_apply, scale_one]
    have := abs_le.1 (fit.2.2 i.modNat)
    split_ifs
    · rcases (by omega : challenge i.modNat = -1 ∨ challenge i.modNat = 0 ∨ challenge i.modNat = 1) with e | e | e <;> simp [e]
    · simp
  rw [combine_some ?_ ?_ ?_]
  · rfl
  · rw [← modq_scale, ← modq_add, ← modq_add]
    have a : size (offsetVec o) ≤ 1 := size_le_iff_abs.2 fun i => by simp only [offsetVec]; split_ifs <;> simp
    have b : size (T • parts nonce').1 ≤ 1700 := size_le_iff_abs.2 fun i => by
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul]
      simp only [parts, nonce', Pi.single_apply]
      split_ifs <;> rw [abs_le] <;> omega
    have c : size (-unit) ≤ 1 := size_le_iff_abs.2 fun i => by simp only [unit, Pi.neg_apply, Pi.single_apply]; split_ifs <;> simp
    have d := size_scale_le (c := challenge) (w := 49) (by decide +kernel) (-unit)
    have e := size_add_le (T • parts nonce').1 (scale challenge (-unit))
    exact ((size_centred_modq _).trans (size_add_le _ _)).trans_lt (by omega)
  · rw [show pick.2.c = challenge from rfl, r]
    refine lt_of_le_of_lt (size_le_iff.2 fun i => ?_ : _ ≤ 512) (by norm_num)
    obtain ⟨s, hs, e⟩ := v i
    simp only [centred, Pi.sub_apply, e, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (near_zero hs).2
  · rw [show pick.2.c = challenge from rfl, r, weight, filter_false_of_mem fun i _ => ?_]
    · simp
    obtain ⟨s, hs, e⟩ := v i
    simp only [hints, highBits_form, e, (near_zero hs).1, Pi.zero_apply, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true]
omit hT
theorem silent' : combine key'.pk 0 pick.2 (modq (offsetVec o) + (modq (T • parts nonce').1 +
    scale challenge (-((1024 : Fq)⁻¹ • modq ((1023 : ℤ) • unit))))) = none := by
  have u : (1024 : Fq) * (1024 : Fq)⁻¹ = 1 := by decide +kernel
  have q : (8380417 : Fq) = 0 := by decide +kernel
  have i : (1024 : Fq)⁻¹ = -8184 := by linear_combination -8184 * u + (1024 : Fq)⁻¹ * q
  have r := rounded_key' (T := T) o (-((1024 : Fq)⁻¹ * ((1023 : ℤ) : Fq)))
  have c : rounded key'.pk challenge (modq (offsetVec o) + (modq (T • parts nonce').1 +
      scale challenge (-((1024 : Fq)⁻¹ * ((1023 : ℤ) : Fq)) • modq unit))) 0 = 4186624 := by
    have one : scale challenge (Pi.single 0 1 : Vec 6 Fq) 0 = 1 := (scale_one 0).trans (by decide +kernel)
    rw [r, Pi.smul_apply, one, i, smul_eq_mul]; push_cast; linear_combination (-4190720 : Fq) * q
  rw [modq_smul, smul_smul, ← neg_smul]
  refine combine_none 0 fun b => ?_
  rw [show pick.2.c = challenge from rfl, c]
  exact far_zero b
end Pingo.Honest.Keyed.Coded
