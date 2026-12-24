import CellCircuit.CellFrame
import CellSpec.HighRows
/-! The cell circuit's theorem holds for any source of hash calls (a world). Here it is applied to the built block, whose calls are those of real BLAKE3. -/
namespace Leaf
open TowerField RowChecker Cell
def RealLg : Calls := fun t lf k p q lo hi => lo = cmp t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l) ∧ hi = cmpHi t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l)
theorem lf_lo (c : K) : c.extractLsb' 0 32 &&& 0xff#32 = .ofNat 32 ((c &&& 0xff000000ff).toNat % 2 ^ 32) ∧ c.extractLsb' 32 32 &&& 0xff#32 = .ofNat 32 ((c &&& 0xff000000ff).toNat / 2 ^ 32) := by
  have k : ∀ i < 32, (0xff000000ff : K).getLsbD i = (0xff#32).getLsbD i ∧ (0xff000000ff : K).getLsbD (32 + i) = (0xff#32).getLsbD i := by decide +kernel
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_and, (k i hi).1, BitVec.getLsbD_extractLsb']; simp [hi]
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_and, Nat.add_comm, (k i hi).2, BitVec.getLsbD_extractLsb']; simp [hi]
theorem rel_bk {z} (k1 : Block.HashRel z) (k2 : Block.SelRel z) (k3 : Block.AluRel z) (k4 : HiRel z) : BK RealLg z := by
  refine ⟨fun on => ⟨_, ⟨?_, rfl⟩, fun x => ?_⟩, k2, k3⟩
  · have a : flat [z 184, z 185, z 186, z 187] = BlakeCompression.compress (flat [z 176, z 177, z 178, z 179]) (flat [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175]) (z 166)
        ((z 167).extractLsb' 0 32 &&& 0xff#32) ((z 167).extractLsb' 32 32 &&& 0xff#32) := by
      have : Bits.halves z 368 8 = BlakeCompression.compress (Bits.halves z 352 8) (Bits.halves z 336 16) (z 166) (Bits.half z 334 &&& 0xff#32) (Bits.half z 335 &&& 0xff#32) := by
        have := k1; unfold Block.HashRel Block.iv Block.oneBit at this; simpa [on, BlakeCompression.compress] using this
      exact this
    rw [(lf_lo _).1, (lf_lo _).2] at a
    unfold cmp; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
    simp [d4, flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
  · have a : flat [z 180, z 181, z 182, z 183] = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (flat [z 176, z 177, z 178, z 179] ++ BlakeCompression.IV.take 4 ++
        [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, (z 167).extractLsb' 0 32 &&& 0xff#32, (z 167).extractLsb' 32 32 &&& 0xff#32])
        (flat [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175])) (i + 8) ^^^ BlakeCompression.rd (flat [z 176, z 177, z 178, z 179]) i := k4 on x
    rw [(lf_lo _).1, (lf_lo _).2] at a
    unfold cmpHi; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
    simp [d4, flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
/-- the rows of the built block make it a true call -/
theorem full_bk {z} (h : Full z) : BK RealLg z := have k := (Block.sat_iff z).1 h.1; rel_bk k.2.1 k.2.2.1 k.2.2.2 (hi_sound z h)
variable {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → RealLg t lf k p q lo hi)
include hL
theorem c1_real {t len fl k m lo hi} (a : len < 2 ^ 32) (b : fl < 2 ^ 32) (h : C1 Lg t len fl k m lo hi) : lo = cmp t len fl k m ∧ hi = cmpHi t len fl k m := by
  have := hL _ _ _ _ _ _ _ h
  rw [RealLg, SealedCell.nn (by omega), show (len + 2 ^ 32 * fl) % 2 ^ 32 = len by omega, show (len + 2 ^ 32 * fl) / 2 ^ 32 = fl by omega] at this
  rw [this.1, this.2]; unfold cmp cmpHi; simp [List.range, List.range.loop, ofL, D.l]
theorem kr_real {nb k m d} (a : nb < 2 ^ 32) : ∀ n i, KR Lg nb n (i = 0) (cv k m i) (m.drop (8 * i)) d →
    d = cmp 0 nb (26 + if i + n = 0 then 1 else 0) (cv k m (i + n)) (m.drop (8 * (i + n)))
  | 0, i, ⟨_, h⟩ => by rw [(c1_real hL a (by have := (decide (i = 0)).toNat_le; omega) h).1]; cases i <;> rfl
  | n + 1, i, ⟨y, _, h, r⟩ => by
    have e : y = cv k m (i + 1) := by rw [(c1_real hL (by decide) (by have := (decide (i = 0)).toNat_le; omega) h).1]; cases i <;> rfl
    rw [e, List.drop_drop] at r
    have := kr_real a n (i + 1) r
    rwa [Nat.add_assoc, Nat.add_comm 1] at this
theorem real_law (P Γ) : Law P (kd P) Γ Lg (SealedCell.real P (Γ.Sat (BK Lg))) fun q => ∃ y, KH1 Lg (kd P q.1) q.2 y where
  kh d m y _ l r := ⟨⟨y, r⟩, by
    have := kr_real hL (k := kd P d) (m := m) (by omega) _ 0 r
    have e : lastB (8 * m.length) = (m.length - 1) / 8 := by unfold lastB; omega
    show y = KH _ _ _
    rw [KH, lastF, e, show 8 * m.length - 64 * ((m.length - 1) / 8) = 8 * (m.length - 8 * ((m.length - 1) / 8)) by omega]; simpa using this⟩
  nf a b c d s := by
    rintro ⟨k0, k1, k2, ⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, h3, _, h4⟩
    cases (c1_real hL (by decide) (by decide) h0).1; cases (c1_real hL (by decide) (by decide) h1).1; cases (c1_real hL (by decide) (by decide) h2).1
    exact Prod.ext (c1_real hL (by decide) (by decide) h3).1 (Prod.ext (c1_real hL (by decide) (by decide) h3).2 (c1_real hL (by decide) (by decide) h4).1)
  T := rfl
  vf _ _ _ := id
  alg := rfl
  depth := rfl
omit hL in
/-- all rows of the built circuit => the cell relation over real BLAKE3; Q = the hashes that blocks zb..cap-1 of w evaluate -/
theorem e_built {o zb cap g cols find P Γ r lg jm a} (h : check ⟨o, zb, cap, tableK g, cols, find, P, kd P, Γ⟩ r lg jm = .ok a) (hr : r ≤ 16) {w}
    (h1 : w o = 1#64) (h2 : ∀ b, zb ≤ b → b < cap → Full (blk w b)) (h3 : g.Sat w) :
    let Lg : Calls := fun t lf k p q lo hi => RealLg t lf k p q lo hi ∧ ∃ b, zb ≤ b ∧ b < cap ∧ (k, p, q) = (d4 (blk w b) 176, d4 (blk w b) 168, d4 (blk w b) 172)
    ∃ reg e : Dg, d4 w (o + 1) = Cell.H P "agg" (reg.l ++ e.l ++ [n64 P.id, 0]) ∧ SealedCell.ObjE (SealedCell.real P (Γ.Sat (BK Lg))) (fun q => ∃ y, KH1 Lg (kd P q.1) q.2 y) r e := by
  intro Lg
  have ⟨⟨reg, e, i, ob⟩, _⟩ := e_sound h hr (real_law (Lg := Lg) (fun _ _ _ _ _ _ _ x => x.1) P Γ)
    ⟨h1, fun b p q => have k := full_bk (h2 b p q); ⟨fun on => (k.1 on).imp fun _ x => ⟨⟨x.1, b, p, q, rfl⟩, x.2⟩, k.2⟩, h3⟩
  exact ⟨reg, e, i.2, ob⟩
end Leaf
#print axioms Leaf.e_built
