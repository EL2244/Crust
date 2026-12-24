import HidingJoin.RowCompleteness
/-! The pads suffice for the statement that V builds from a list: the converse of claimX. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier TL KeccakPrograms Leaf Bt Nt
attribute [local irreducible] okY plcB leafSeal kx la Vs.Hon su Vs.ix Vs.tvX Vs.refX TL.bnd stX in
theorem madeL {τ ρ : Type} {I : Im} {f c pin} {aL : ℕ → AdL τ ρ} (v0 : I.v.P = I.K.P) (p : I.plcB = true) (o : I.okY f c aL pin = true) {i} (l : i < I.nf) {n} {L : List Dg} (z : 0 < n)
    (h : ∀ J < n, ∃ b d, (leafSeal I.kx (0, b)).run KeccakPerm.kL = true ∧ (leafSeal I.kx (1, d)).run KeccakPerm.kL = true ∧ L[2 * J]? = some (itemB b) ∧ L[2 * J + 1]? = some (itemB d) ∧ ancB b ∈ tabU (2 * n) L (2 * J) ∧ bnd (2 * n) L.toArray (2 * J) < 2 ^ I.la) :
    let x := (((I.gdX i).stm n L).getD · 0); let s := (I.vX i).sx I.la x; ∃ W : T2 Q, (∀ i c, Bit (W i c) ∧ (2 ^ s.ub * (s.blk * s.NU) ≤ i → W i c = 0)) ∧ s.Hon (fun i => W (s.ix i)) x := by
  intro x s
  refine made v0 p o l x fun J _ (k : J < 2 ^ s.LN) => ?_
  obtain ⟨b, d, u, v, e1, e2, m, t⟩ := h (min J (n - 1)) (by omega)
  obtain ⟨j, w, e⟩ := List.getElem_of_mem m
  simp only [tabU, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, lt_min_iff] at w e
  have hx : (I.gdX i).stm n L = stX s.k.f.ns I.la n L := rfl
  have ns : s.k.f.ns = 3 * (2 ^ s.LN * 2) := congrArg (3 * ·) (pow_succ ..)
  have q : (wds ((List.range (s.k.f.ns / 2)).map (sl3 n L.toArray))).length = s.k.f.ns := by simp only [wds_len, List.length_map, List.length_range]; omega
  have g : ∀ r < 3, item ((I.gdX i).stm n L) (3 * J + r) = sl3 n L.toArray (3 * J + r) := fun r y => by
    rw [← item_wds (f := sl3 n L.toArray) (show _ < s.k.f.ns / 2 by omega), hx, stX]; exact congrArg₂ dg (List.getD_append _ _ _ _ (by omega)) (List.getD_append _ _ _ _ (by omega))
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := congrArg (·.a) (g 2 (by omega))
  rw [sl3, show (3 * J + 0) / 3 = J by omega, show (3 * J + 0) % 3 = 0 by omega, if_pos two_pos, show L.toArray.getD _ _ = itemB b by simp [e1]] at g0
  rw [sl3, show (3 * J + 1) / 3 = J by omega, show (3 * J + 1) % 3 = 1 by omega, if_pos one_lt_two, show L.toArray.getD _ _ = itemB d by simp [e2]] at g1
  rw [sl3, show (3 * J + 2) / 3 = J by omega, if_neg (by omega)] at g2
  rw [show s.k.ni = 3 from Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  refine ⟨b, d, j, _, u, v, fun r y => ?_, ?_, ⟨Nat.le_of_lt_succ w.1, t⟩, ?_⟩
  · interval_cases r; exacts [⟨congrArg (·.a) g0, congrArg (·.a) g1⟩, ⟨congrArg (·.b) g0, congrArg (·.b) g1⟩, ⟨congrArg (·.c) g0, congrArg (·.c) g1⟩, ⟨congrArg (·.d) g0, congrArg (·.d) g1⟩]
  · rw [show Vk.pubK x (3 * J) 8 = _ from g2]; have := t.trans_le (Nat.pow_le_pow_right two_pos (show I.la ≤ 64 by unfold la; omega))
    refine BitVec.eq_of_getLsbD_eq fun r y => (KL.q2_bit ..).trans ?_
    simp only [Q.of, BitVec.getLsbD_ofNat, y]; split; simp [*]
    rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp
  have := item_wds (f := fun j => L.toArray.getD (2 * n + min j (naL (2 * n) L.toArray - 1)) ⟨0, 0, 0, 0⟩) (show j < 2 ^ I.la by omega)
  rw [min_eq_left (by omega), show L.toArray.getD _ _ = ancB b by simp [← e, show 2 * n + j < L.length by omega]] at this
  rw [← this, pq_item]; unfold x; rw [hx, stX]
  exact congrArg₂ Prod.mk ((List.getD_append_right _ _ _ _ (q.le.trans (Nat.le_add_right ..))).trans (by rw [q, Nat.add_sub_cancel_left])) ((List.getD_append_right _ _ _ _ (q.le.trans (Nat.le_add_right ..))).trans (by rw [q, Nat.add_sub_cancel_left]))
#print axioms madeL
end TowerProofs.ByteImages.FTwoLanes.Im
