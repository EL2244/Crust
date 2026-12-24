import LedgerRules.FormValues
import CellCircuit.CallRelationSpec
/-! What one block gives: a call, a path step, an adder. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf
def Bit (a : K) : Prop := a = 0#64 ∨ a = 1#64
theorem bit_bitK (b) : Bit (bitK b) := by cases b; exacts [.inl rfl, .inr rfl]
theorem Bit.eq {a} (h : Bit a) : bitK (a = 1) = a := by rcases h with rfl | rfl <;> decide
theorem lfb {n fl h : Nat} (hn : n < 256) (hf : fl < 256) : BitVec.ofNat 64 (n + fl * 2 ^ 32 + h * 2 ^ 56) &&& 0xff000000ff = n64 (n + 2 ^ 32 * fl) ∧
    ∀ i < 8, (BitVec.ofNat 64 (n + fl * 2 ^ 32 + h * 2 ^ 56)).getLsbD (56 + i) = h.testBit i := by
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, fun i hi => ?_⟩
  · have k : ∀ i < 64, (0xff000000ff : K).getLsbD i = (decide (i < 8) || decide (32 ≤ i ∧ i < 40)) := by decide +kernel
    rw [BitVec.getLsbD_and, k i hi, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    interval_cases i <;> omega
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    interval_cases i <;> omega
variable {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {z : Nat → K} (h : BK Lg z)
include h
theorem alu_ok {ci} (b : Bit ci) (co : Bit (z 191 ^^^ kmul ci 2)) : z 188 ^^^ (z 189 ^^^ z 190) = z 188 + z 189 + ci ∧
    z 191 ^^^ kmul ci 2 = bitK (2 ^ 64 ≤ (z 188).toNat + (z 189).toNat + ci.toNat) ∧ z 192 = z 188 &&& z 189 := by
  obtain ⟨a1, a2, -, a4⟩ := h.2.2
  unfold Block.cin at a1 a2
  have s : ∀ k a, z 191 ^^^ a = k → z 191 = k ^^^ a := fun k a x => by rw [← x, BitVec.xor_assoc]; simp
  have t : (BitVec.ofBool ((z 191).getLsbD 1)).setWidth 64 = ci ∧ ((z 191).getLsbD 1).toNat = ci.toNat ∧ z 191 ^^^ kmul ci 2 = bitK ((z 191).getLsbD 0) := by
    rcases co with e | e <;> rw [s _ _ e] <;> rcases b with rfl | rfl <;> decide +kernel
  rw [t.1] at a1; rw [t.2.1] at a2
  exact ⟨by rw [← BitVec.xor_assoc, a1], t.2.2.trans (congrArg bitK a2), a4⟩
include hL
theorem call_ok {n fl : Nat} {hi : Bool} (hn : n < 256) (hf : fl < 256) (e : z 167 = .ofNat 64 (n + fl * 2 ^ 32 + 2 ^ 56 + hi.toNat * 2 ^ 63)) :
    d4 z 184 = (c (z 166) (n64 (n + 2 ^ 32 * fl)) (d4 z 176) (d4 z 168) (d4 z 172)).1 ∧ (hi = true → d4 z 180 = (c (z 166) (n64 (n + 2 ^ 32 * fl)) (d4 z 176) (d4 z 168) (d4 z 172)).2) := by
  rw [show n + fl * 2 ^ 32 + 2 ^ 56 + hi.toNat * 2 ^ 63 = n + fl * 2 ^ 32 + (1 + 128 * hi.toNat) * 2 ^ 56 by omega] at e
  have k := lfb hn hf (h := 1 + 128 * hi.toNat); rw [← e] at k
  obtain ⟨y, a, b⟩ := h.1 ((k.2 0 (by omega)).trans (by cases hi <;> decide))
  rw [k.1] at a; rw [hL _ _ _ _ _ _ _ a]
  exact ⟨rfl, fun x => b ((k.2 7 (by omega)).trans (by subst x; decide))⟩
theorem node_ok {fl : Nat} {b} (hf : fl < 256) (hb : Bit b) (e : z 167 = .ofNat 64 (64 + fl * 2 ^ 32 + 0x19 * 2 ^ 56) ^^^ kmul b 0x7800000000000000) :
    d4 z 184 = (c (z 166) (n64 (64 + 2 ^ 32 * fl)) (d4 z 176) (d4 z 168) (d4 z 172)).1 ∧ d4 z 180 = d4 z (if b = 1 then 172 else 168) := by
  have k := lfb (n := 64) (h := 0x19) (by omega) hf
  generalize BitVec.ofNat 64 (64 + fl * 2 ^ 32 + 0x19 * 2 ^ 56) = u at k e
  have m : z 167 &&& 0xff000000ff = n64 (64 + 2 ^ 32 * fl) := by
    have d : ∀ a b m : K, (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := fun a b m => BitVec.eq_of_getLsbD_eq fun i _ => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
    rw [e, d, k.1]; rcases hb with rfl | rfl <;> simp
  have g : ∀ i < 8, (z 167).getLsbD (56 + i) = (if b = 1 then 0x61 else 0x19).testBit i := fun i l => by
    rw [e, BitVec.getLsbD_xor, k.2 i l]; revert i; rcases hb with rfl | rfl <;> simp only [zero_kmul, one_kmul] <;> decide +kernel
  obtain ⟨y, a, -⟩ := h.1 ((g 0 (by omega)).trans (by split <;> decide))
  rw [m] at a; rw [hL _ _ _ _ _ _ _ a]
  refine ⟨rfl, ?_⟩
  have s := h.2.1
  by_cases x : b = 1 <;> simp only [x, ite_true, ite_false] at g ⊢
  · exact D.ext (s 8 (by omega) (g 5 (by omega))) (s 9 (by omega) (g 5 (by omega))) (s 10 (by omega) (g 6 (by omega))) (s 11 (by omega) (g 6 (by omega)))
  · exact D.ext (s 4 (by omega) (g 3 (by omega))) (s 5 (by omega) (g 3 (by omega))) (s 6 (by omega) (g 4 (by omega))) (s 7 (by omega) (g 4 (by omega)))
omit h hL in
theorem tri_bits {u p q : K} (k : ∀ i < 8, u.getLsbD (56 + i) = (7 : Nat).testBit i) (hp : Bit p) (hq : Bit q) : ∀ i < 8,
    (u ^^^ (kmul p e1 ^^^ kmul q e2)).getLsbD (56 + i) = (if q = 1 then (if p = 1 then 0x7f else 0x61) else if p = 1 then 0x19 else 7).testBit i := fun i l => by
  rw [BitVec.getLsbD_xor, k i l]; revert i; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide +kernel
theorem tri_ok {fl : Nat} {p q} (hf : fl < 256) (hp : Bit p) (hq : Bit q) (e : z 167 = .ofNat 64 (64 + fl * 2 ^ 32 + 7 * 2 ^ 56) ^^^ (kmul p e1 ^^^ kmul q e2)) :
    d4 z 184 = (c (z 166) (n64 (64 + 2 ^ 32 * fl)) (d4 z 176) (d4 z 168) (d4 z 172)).1 ∧ d4 z 180 = d4 z (if q = 1 then 172 else if p = 1 then 168 else 176) := by
  have k := lfb (n := 64) (h := 7) (by omega) hf
  generalize BitVec.ofNat 64 (64 + fl * 2 ^ 32 + 7 * 2 ^ 56) = u at k e
  have m : z 167 &&& 0xff000000ff = n64 (64 + 2 ^ 32 * fl) := by
    have d : ∀ a b m : K, (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := fun a b m => BitVec.eq_of_getLsbD_eq fun i _ => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
    rw [e, d, k.1]; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp
  have g := e ▸ tri_bits k.2 hp hq
  obtain ⟨y, a, -⟩ := h.1 ((g 0 (by omega)).trans (by split_ifs <;> decide))
  rw [m] at a; rw [hL _ _ _ _ _ _ _ a]
  refine ⟨rfl, ?_⟩
  have s := h.2.1
  split_ifs at g ⊢
  iterate 2 exact D.ext (s 8 (by omega) (g 5 (by omega))) (s 9 (by omega) (g 5 (by omega))) (s 10 (by omega) (g 6 (by omega))) (s 11 (by omega) (g 6 (by omega)))
  · exact D.ext (s 4 (by omega) (g 3 (by omega))) (s 5 (by omega) (g 3 (by omega))) (s 6 (by omega) (g 4 (by omega))) (s 7 (by omega) (g 4 (by omega)))
  · exact D.ext (s 0 (by omega) (g 1 (by omega))) (s 1 (by omega) (g 1 (by omega))) (s 2 (by omega) (g 2 (by omega))) (s 3 (by omega) (g 2 (by omega)))
omit h hL in
theorem e1_can {a b : K} (e : kmul a e1 = kmul b e1) : a = b := by
  have : kmul (a ^^^ b) e1 = 0#64 := by rw [kmul_comm, kmul_xor, kmul_comm _ a, kmul_comm _ b, e]; simp
  exact BitVec.xor_eq_zero_iff.1 (((kmul_eq_zero _ _).1 this).resolve_right (by decide))
omit h hL in
theorem bit1_ok {b : K} (e : kmul (kmul b e1) (kmul b e1 ^^^ e1) = 0#64) : Bit b :=
  ((kmul_eq_zero _ _).1 e).imp (fun x => e1_can (x.trans (zero_kmul _).symm)) fun x => e1_can ((BitVec.xor_eq_zero_iff.1 x).trans (one_kmul _).symm)
omit h hL in
theorem dig_ok {p q r a s : K} (b0 : p = (dotF [p, q, r, p, q, r]).c0) (b1 : r = (dotF [p, q, r, p, q, r]).c1) (b2 : q ^^^ r = (dotF [p, q, r, p, q, r]).c2)
    (s1 : kmul q (kmul r e1) = kmul s e1) (s2 : kmul (p ^^^ 5) (kmul s e1) = kmul (p ^^^ a) e1 ^^^ kmul s e2) : Bit p ∧ Bit q ∧ Bit r ∧ s = kmul q r ∧ a = p ^^^ kmul p s := by
  simp only [dotF, fadd, fmul, List.getD_nil, BitVec.ofNat_eq_ofNat, kmul_comm r q, kmul_comm r p, kmul_comm q p, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at b0 b1 b2
  have hp := (kmul_idem _).1 b0.symm; have hr := (kmul_idem _).1 b1.symm
  have hq : Bit q := (kmul_idem _).1 (by have x := congrArg iK b2; have y := congrArg iK b1; simp only [iK_xor, iK_mul] at x y; kq; linear_combination y - x - iK p * iK r * k2)
  have hs : s = kmul q r := e1_can (by rw [← s1]; kq; ring)
  refine ⟨hp, hq, hr, hs, ?_⟩
  have : p ^^^ a = kmul p s := e1_can (by
    have x := congrArg (· ^^^ kmul s e2) s2; simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at x
    rw [← x, hs]; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> decide +kernel)
  rw [← this, ← BitVec.xor_assoc]; simp
omit h hL in
theorem tst_ok {x r : K} {j} (hj : j < 64) (e : x &&& .twoPow 64 j = kmul r (.twoPow 64 j)) : r = bitK (x.getLsbD j) := by
  have n : BitVec.twoPow 64 j ≠ 0#64 := fun a => by have := congrArg (·.getLsbD j) a; simp [hj] at this
  rw [BitVec.and_twoPow] at e
  have : kmul (r ^^^ bitK (x.getLsbD j)) (.twoPow 64 j) = 0#64 := by
    rw [kmul_comm, kmul_xor, kmul_comm _ r, ← e]; cases x.getLsbD j <;> simp [bitK]
  exact BitVec.xor_eq_zero_iff.1 (((kmul_eq_zero _ _).1 this).resolve_right n)
end CompiledCircuits
