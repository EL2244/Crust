import Pingo.Game.Ramp.Law
import Common.Tools.Given
/-! The stores give back what was dealt, and the parts of the honest members of a team sum to the key plus known vectors. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Common Pingo.Ramp JointTest Coin
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} (shape : Shape) {U : Finset (Fin ρ.N)} (d : K.Draw ρ)

theorem coeff_fst (x : Pair) (c : Fin (5 * 256)) (h) :
    Pieces.coeff x (Fin.divNat (m := 11) (n := 256) ⟨c, h⟩) (Fin.modNat (m := 11) (n := 256) ⟨c, h⟩) = x.1 c := by
  rw [Pieces.coeff, dif_pos (by simp only [Fin.coe_divNat]; omega)]
  exact congrArg _ (Fin.ext (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega))
theorem coeff_snd (x : Pair) (c : Fin (6 * 256)) (h) : Pieces.coeff x (Fin.divNat (m := 11) (n := 256) ⟨5 * 256 + c, h⟩)
    (Fin.modNat (m := 11) (n := 256) ⟨5 * 256 + c, h⟩) = x.2 c := by
  rw [Pieces.coeff, dif_neg (by simp only [Fin.coe_divNat]; omega)]
  exact congrArg _ (Fin.ext (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega))
theorem held_holding (x : Pair) : (Part.holding x).held = x :=
  Prod.ext (funext fun c => (Int.floor_intCast _).trans (coeff_fst x c _)) (funext fun c => (Int.floor_intCast _).trans (coeff_snd x c _))
theorem coeff_zero (p k) : Pieces.coeff 0 p k = 0 := by unfold Pieces.coeff; split_ifs <;> rfl
theorem int_frac (x : Pair) : x = (1024 : ℤ) • int x + frac x :=
  Prod.ext (funext fun i => (Int.mul_ediv_add_emod _ _).symm) (funext fun i => (Int.mul_ediv_add_emod _ _).symm)

theorem seen_deal (size : 0 < K.s ∧ K.s < holders ρ) (h1 : 0 < ρ.active) (h2 : ρ.active ≤ ρ.N) (x : Pair) :
    K.seen U (x, d.store shape) = (opened U d, x) := by
  refine Prod.ext (congrArg₂ Draw.mk (funext fun V => ?_) (funext fun G => ?_)) rfl
  · by_cases h : U ⊆ V.1
    · rw [if_pos h, dif_neg fun ⟨i, hi, hv⟩ => hv (h hi)]
    · have e : ∃ i ∈ U, i ∉ V.1 := not_subset.1 h
      rw [if_neg h, dif_pos e]
      simp only [Draw.store, if_neg e.choose_spec.2, dif_pos V.2, held_holding]
  · have e : ∃ i, i ∈ G.1 := card_pos.1 (G.2.symm ▸ size.1)
    have n : ¬ #G.1ᶜ = ρ.active - 1 := by
      have := size.2
      rw [card_compl, G.2, Fintype.card_fin]; unfold holders at this; omega
    rw [dif_pos e]
    simp only [Draw.store, if_neg (notMem_compl.2 e.choose_spec), dif_neg n, compl_compl, dif_pos G.2, held_holding]
/-- A party of `U` reads no hidden piece. -/
theorem store_opened {i : Fin ρ.N} (hi : i ∈ U) : (opened U d).store shape i = d.store shape i := by
  have e (V : Sets ρ.N (ρ.active - 1)) (hV : i ∉ V.1) : (opened U d).piece V = d.piece V := if_neg fun h => hV (h hi)
  have s {R : Type} [AddCommMonoid R] (f : Sets ρ.N (ρ.active - 1) → Pair → R) :
      ∑ V with i ∉ V.1, f V ((opened U d).piece V) = ∑ V with i ∉ V.1, f V (d.piece V) :=
    sum_congr rfl fun V hV => by rw [e V (mem_filter.1 hV).2]
  funext W
  unfold Draw.store
  split_ifs with h h'
  · have r : ((opened U d).part shape i W).rest = (d.part shape i W).rest := funext₂ fun p k =>
      congrArg (fun x : ℝ => (x - _) / 1024) (s fun V y => (Pieces.coeff y p k : ℝ) / #(W \ V.1))
    have t : ((opened U d).part shape i W).share = (d.part shape i W).share :=
      funext fun c => s fun V y => (y.1 c : Fq) * (1024 * #(W \ V.1) : Fq)⁻¹
    exact (congr (congr (congrArg Part.mk t) r) (congrArg shape r) :)
  · rw [e _ h]
  · rfl
  · rfl

/-- The honest members of a team carry each hidden piece with the total weight `u`. -/
theorem honest_sum {R : Type} [CommRing R] {A C : Finset (Fin ρ.N)} (hC : C ⊆ U) (x w : Sets ρ.N (ρ.active - 1) → R) (u : R)
    (hw : ∀ V, #(A \ V.1) * w V = u) : ∑ i ∈ A \ C, ∑ V with i ∉ V.1, x V * w V =
      (∑ V with U ⊆ V.1, x V) * u + ∑ i ∈ A \ C, ∑ V with i ∉ V.1, (if U ⊆ V.1 then 0 else x V) * w V := by
  simp only [sum_filter, sum_mul]
  rw [sum_comm, sum_comm (s := A \ C), ← sum_add_distrib]
  refine sum_congr rfl fun V _ => ?_
  split_ifs with h
  · have : {i ∈ A \ C | i ∉ V.1} = A \ V.1 := by
      ext i; simp only [mem_filter, mem_sdiff]; exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, fun c => e.2 (h (hC c))⟩, e.2⟩⟩
    rw [← sum_filter, this, sum_const, nsmul_eq_mul, mul_left_comm, hw]
    simp
  · simp
theorem left_pos {A : Finset (Fin ρ.N)} (hA : #A = ρ.active) (h : 0 < ρ.active) (V : Sets ρ.N (ρ.active - 1)) : #(A \ V.1) ≠ 0 := by
  have := le_card_sdiff V.1 A
  rw [V.2, hA] at this; omega
theorem rest_sum {A C : Finset (Fin ρ.N)} (hC : C ⊆ U) (hA : #A = ρ.active) (h : 0 < ρ.active) (p k) :
    ∑ i ∈ A \ C, (d.part shape i A).rest p k =
      (∑ V with U ⊆ V.1, (Pieces.coeff (d.piece V) p k : ℝ)) / 1024 + ∑ i ∈ A \ C, ((opened U d).part shape i A).rest p k := by
  have := honest_sum hC (fun V => (Pieces.coeff (d.piece V) p k : ℝ)) (fun V => (#(A \ V.1) : ℝ)⁻¹) 1 fun V =>
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (left_pos hA h V))
  simp only [Draw.part, opened, ← sum_div, sum_sub_distrib, apply_ite (Pieces.coeff · p k), coeff_zero, div_eq_mul_inv _ (#_ : ℝ),
    this, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero]
  ring
theorem hidden_eq : hidden U d = (1024 : ℤ) • int d.total + (frac d.total - (opened U d).total) := by
  rw [← add_sub_assoc, ← int_frac, total_eq U, add_sub_cancel_right]
theorem pair_sum {A C : Finset (Fin ρ.N)} (hC : C ⊆ U) (hA : #A = ρ.active) (pos : 0 < ρ.active) :
    ∑ i ∈ A \ C, (d.part shape i A).pair = real (int d.total) +
      (∑ i ∈ A \ C, ((opened U d).part shape i A).pair + (1024 : ℝ)⁻¹ • real (frac d.total - (opened U d).total)) := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · have k := congrArg (fun x : Pair => (x.1 c : ℝ)) (hidden_eq (U := U) d)
    simp only [hidden, Prod.fst_sum, Finset.sum_apply, Int.cast_sum, Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at k
    simp only [Prod.fst_sum, Finset.sum_apply, Part.pair, parts, rest_sum shape d hC hA pos, coeff_fst, k, Prod.fst_add, Pi.add_apply,
      Prod.smul_fst, Pi.smul_apply, smul_eq_mul, real]
    ring
  · have k := congrArg (fun x : Pair => (x.2 c : ℝ)) (hidden_eq (U := U) d)
    simp only [hidden, Prod.snd_sum, Finset.sum_apply, Int.cast_sum, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at k
    simp only [Prod.snd_sum, Finset.sum_apply, Part.pair, parts, rest_sum shape d hC hA pos, coeff_snd, k, Prod.snd_add, Pi.add_apply,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, real]
    ring
theorem share_sum {A C : Finset (Fin ρ.N)} (hC : C ⊆ U) (hA : #A = ρ.active) (pos : 0 < ρ.active) (few : ρ.active ≤ 17) :
    ∑ i ∈ A \ C, (d.part shape i A).share = modq (int d.total).1 +
      (∑ i ∈ A \ C, ((opened U d).part shape i A).share + (1024 : Fq)⁻¹ • modq (frac d.total - (opened U d).total).1) := by
  funext c
  have unit (n : ℕ) (h0 : n ≠ 0) (h : n < q) : (n : Fq) * (n : Fq)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (Nat.coprime_of_lt_prime h0 h (by norm_num [q])).symm
  have u : (1024 : Fq) * (1024 : Fq)⁻¹ = 1 := by simpa using unit 1024 (by norm_num) (by norm_num)
  have := honest_sum (A := A) hC (fun V => ((d.piece V).1 c : Fq)) (fun V => (1024 * #(A \ V.1) : Fq)⁻¹) 1024⁻¹ fun V => by
    have l : #(A \ V.1) ≤ 17 := (card_le_card sdiff_subset).trans (hA.trans_le few)
    have e := unit (1024 * #(A \ V.1)) (mul_ne_zero (by norm_num) (left_pos hA pos V)) (by unfold q; omega)
    push_cast at e
    linear_combination (1024 : Fq)⁻¹ * e - #(A \ V.1) * (1024 * #(A \ V.1) : Fq)⁻¹ * u
  have k := congrArg (fun x : Pair => (x.1 c : Fq)) (hidden_eq (U := U) d)
  simp only [hidden, Prod.fst_sum, Finset.sum_apply, Int.cast_sum, Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at k
  have o (V) : ((((opened U d).piece V).1 c : ℤ) : Fq) = if U ⊆ V.1 then 0 else ((d.piece V).1 c : Fq) := by
    simp only [opened]; split_ifs <;> simp
  simp only [Finset.sum_apply, Draw.part, this, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, modq, o]
  linear_combination ((int d.total).1 c : Fq) * u
theorem fits {h tw deal} {C : Finset (Fin ρ.N)} (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hC : C ⊆ U)
    (pass : AllPass ρ ((frac d.total, d.store shape), int d.total)) :
    (K.handed shape U C (h := h) (tw := tw) (deal := deal)).Fits C (frac d.total, d.store shape) (int d.total) := by
  have size := Coin.Proof.rowSizes.2 ρ row
  obtain ⟨-, -, tn, t17⟩ := size.corrupt; obtain ⟨ft, at', -⟩ := size.active
  have pos : 0 < ρ.active := by omega
  have seen := seen_deal shape (U := U) d keep.size pos (at'.trans tn) (frac d.total)
  have own (A : Finset (Fin ρ.N)) {R : Type} [AddCommMonoid R] (f : Part → R) :
      ∑ i ∈ A \ C, f (d.store shape i A) = ∑ i ∈ A \ C, f (d.part shape i A) :=
    sum_congr rfl fun i hi => by rw [Draw.store, if_pos (mem_sdiff.1 hi).1]
  refine ⟨rfl, fun i hi => ?_, fun A => ?_, fun A => ?_, fun A => pass A.1 A.2⟩
  · exact (congrArg (fun o : K.Draw ρ × Pair => o.1.store shape i) seen).trans (store_opened shape d (hC hi))
  · exact (own A.1 Part.pair).trans ((pair_sum shape d hC A.2 pos).trans (congrArg (fun o : K.Draw ρ × Pair => real (int d.total) +
      (∑ i ∈ A.1 \ C, (o.1.part shape i A.1).pair + (1024 : ℝ)⁻¹ • real (o.2 - o.1.total))) seen).symm)
  · exact (own A.1 Part.share).trans ((share_sum shape d hC A.2 pos (at'.trans t17)).trans (congrArg
      (fun o : K.Draw ρ × Pair => modq (int d.total).1 +
        (∑ i ∈ A.1 \ C, (o.1.part shape i A.1).share + (1024 : Fq)⁻¹ • modq (o.2 - o.1.total).1)) seen).symm)
theorem proper {h tw} {C : Finset (Fin ρ.N)} (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hC : C ⊆ U) (hU : #U = ρ.f) (fit : tw.Fit)
    (some : ∃ d ∈ (K.deal ρ shape).support, AllPass ρ d) :
    (design ρ h tw Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)).Proper C (K.handed shape U C)
      (given (K.deal ρ shape) (AllPass ρ)) := by
  refine ⟨row, (card_le_card hC).trans hU.le, rfl, fit, rfl, fun d hd => ?_⟩
  obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have pass : AllPass ρ d := given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd'
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset hd')
  exact fits shape s row keep hC pass
end Pingo.Game.Ramp
