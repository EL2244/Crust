import TowerBytes.NoExtraLeafRow
import TowerZeroKnowledge.SealPlacedBits
/-! COMPLETENESS of the rows: if every slot has two leaves that pass on Keccak-f and an anchor of the table within its bound, a table of bits with true rows exists (the premise of hideZ, hideK). okW gives plcB and okY (okW_Y). -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier TL KeccakPrograms
attribute [local irreducible] okX okY leafSeal kx la Prog.plc Vs.Hon su Vs.ix in
theorem made {τ ρ : Type} {I : Im} {f c pin} {aL : ℕ → AdL τ ρ} (v0 : I.v.P = I.K.P) (p : I.plcB = true) (o : I.okY f c aL pin = true) {i} (l : i < I.nf) (x : ℕ → Q) : let s := (I.vX i).sx I.la x
    (∀ J < 128 * s.blk, J < 2 ^ s.LN → let p := Vk.pubK x (s.k.ni * J); ∃ b d j z, (leafSeal I.kx (0, b)).run KeccakPerm.kL ∧ (leafSeal I.kx (1, d)).run KeccakPerm.kL ∧ (∀ t < 4, p t = ByteWires.pub b t ∧ p (t + 4) = ByteWires.pub d t) ∧
      SlotProgramsModel.q2 (p 8) 0 = Q.of z ∧ (j ≤ z ∧ z < 2 ^ I.la) ∧ (x (s.k.f.ns + 2 * j), x (s.k.f.ns + (2 * j + 1))) = pq (ancB b)) →
    ∃ W : T2 Q, (∀ i c, Bit (W i c) ∧ (2 ^ s.ub * (s.blk * s.NU) ≤ i → W i c = 0)) ∧ s.Hon (fun i => W (s.ix i)) x := by
  intro s h
  have r : ∀ b, (leafSeal I.kx b).run KeccakPerm.kL = true → (leafSeal I.kx b).Runs (ByteWires.onL Bt.RealK) true := fun b e => e ▸ (GSeal.ImagePinning.run_runs KeccakPerm.kL _).mono fun c m => by rw [ByteWires.onL, m]; exact KeccakPerm.kL_f _
  refine Vs.hon (((okX_fm (okY_X o)).2.2 i l).1.sx _ x) (show _ = I.K.P.withT I.la fun t => x (s.k.f.ns + t) by rw [← v0]; rfl) p ⟨show _ ≤ 64 * ((I.v.P.ncall + 63) / 64) by rw [v0]; omega, ?_⟩ fun J a b => ?_
  · show _ ≤ 2 ^ (5 + s.hb) * ((I.z.get.2.2 + 32 * 2 ^ s.hb - 1) / 2 ^ (5 + s.hb)); have := Nat.lt_mul_div_succ (I.z.get.2.2 + 32 * 2 ^ s.hb - 1) (Nat.two_pow_pos (5 + s.hb))
    rw [Nat.mul_succ, pow_add] at this; rw [pow_add]; omega
  obtain ⟨b, d, j, z, u, v, e, q, k, t⟩ := h J a b
  obtain ⟨ln, y, g⟩ := pair_anchor_at_place v0 o (p := fun t => Vk.pubK x (s.k.ni * J) (t + 4)) (fun t l => (e t l).2) q (r _ u) (r _ v) l k t
  exact ⟨ln, _, by convert y using 2 with t; split; exacts [(e t ‹_›).1, by rw [Nat.sub_add_cancel (by omega)]], fun t l => g t (show t < I.v.P.ncall from v0 ▸ l)⟩
#print axioms made
end TowerProofs.ByteImages.FTwoLanes.Im
