import Gyre.Async.Proof.Model.HidingProof

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Hiding

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (I : Nodes K) {C : List ℕ} {f : ℕ}

theorem agree_of_nodes (hC : Positions I.N C) (hf : C.length = f) {o : ℕ} (ho : o ∉ C) (hoN : o ≤ I.N) {F G : ℕ → V}
    (hF : IsPoly K f F) (hG : IsPoly K f G) (h0 : F o = G o) (hc : ∀ c ∈ C, F c = G c) (x : ℕ) : F x = G x := by
  obtain ⟨hnd, hN⟩ := Positions.cons_node I hC ho hoN
  refine congrFun (isPoly_ext I hF hG hnd hN (by simp [hf]) fun j hj => ?_) x
  rcases List.mem_cons.1 hj with rfl | hj
  exacts [h0, hc j hj]

theorem eq_lag (hC : Positions I.N C) (hf : C.length = f) {Z : ℕ → V} (hZ : IsPoly K f Z) (hc : ∀ c ∈ C, Z c = 0)
    (x : ℕ) : Z x = lag I C x • Z 0 :=
  agree_of_nodes I hC hf hC.zero_notMem (Nat.zero_le _) hZ (lag_isPoly I hC hf.le (Z 0))
    (by rw [lag_zero I hC, one_smul]) (fun c hcC => by rw [hc c hcC, lag_mem I hC hcC, zero_smul]) x

theorem w_isUnit {nodes : List ℕ} (hN : ∀ l ∈ nodes, l ≤ I.N) {m x : ℕ} (hm : m ≤ I.N) (hx : x ≤ I.N)
    (hxn : ∀ l ∈ nodes, l ≠ m → l ≠ x) : IsUnit (I.w nodes m x) := by
  unfold Nodes.w
  refine List.prod_isUnit fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hl, hlm⟩ := List.mem_filter.1 hl
  have hlm : l ≠ m := by simpa using hlm
  have h1 := Alg.invDiff_spec I hx (hN l hl) (hxn l hl hlm).symm
  have h2 := Alg.invDiff_spec I hm (hN l hl) hlm.symm
  exact (IsUnit.of_mul_eq_one _ h1).mul (IsUnit.of_mul_eq_one_right _ h2)

theorem lag_onto (hC : Positions I.N C) {j : ℕ} (hj : j ∉ C) (hjN : j ≤ I.N) (v : V) : ∃ u : V, lag I C j • u = v := by
  obtain ⟨u, hu⟩ : IsUnit (lag I C j) := w_isUnit I hC.le_zero (Nat.zero_le _) hjN fun l hl h0 e => by
    rcases List.mem_cons.1 hl with rfl | hl
    exacts [h0 rfl, hj (e ▸ hl)]
  exact ⟨(u⁻¹ : Kˣ) • v, by rw [← hu, Units.smul_def, smul_smul, Units.mul_inv, one_smul]⟩

theorem lag_inv (hC : Positions I.N C) {j : ℕ} (hj : j ∉ C) (hjN : j ≤ I.N) : ∃ u : K, lag I C j * u = 1 := by
  obtain ⟨u, hu⟩ : IsUnit (lag I C j) := w_isUnit I hC.le_zero (Nat.zero_le _) hjN fun l hl h0 e => by
    rcases List.mem_cons.1 hl with rfl | hl
    exacts [h0 rfl, hj (e ▸ hl)]
  exact ⟨(u⁻¹ : Kˣ), by rw [← hu, Units.mul_inv]⟩

theorem interp_outside {G : List ℕ} (hG : G.Nodup) (hN : ∀ l ∈ G, l ≤ I.N) (hlen : G.length = 2 * f + 1)
    {E E' : ℕ → V} (hE : IsPoly K (2 * f) E) (hE' : IsPoly K (2 * f) E') (h0 : E' 0 = E 0)
    (hc : ∀ c ∈ C, E' c = E c) (m : ℕ → V) :
    I.interp G (fun h => if h ∈ C then m h else E' h) 0 = I.interp G (fun h => if h ∈ C then m h else E h) 0 := by
  have e : (fun h => if h ∈ C then m h else E' h) = fun h => (if h ∈ C then m h else E h) + (E' h - E h) := by
    funext h
    split_ifs with hh
    · rw [hc h hh, sub_self, add_zero]
    · abel
  rw [e, interp_add, interp_of_isPoly I hG hN (hE'.sub hE) (by omega) 0, h0, sub_self, add_zero]

end Gyre.Async.Whole
