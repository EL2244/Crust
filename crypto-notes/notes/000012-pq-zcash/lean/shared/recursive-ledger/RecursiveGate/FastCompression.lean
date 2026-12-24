import LedgerRules.ByteBridge
import RecursiveGate.KeyedBlake3Xof
/-! The real compression on machine words, both halves, equal to realC. -/
namespace RecursiveGate
open CompiledCircuits LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ByteBridge
def cmp2 (t lf : UInt64) (k p q : W4) : W4 × W4 :=
  let m0 := un p q; let m1 := prm m0; let m2 := prm m1; let m3 := prm m2; let m4 := prm m3; let m5 := prm m4; let z := un k ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, t, lf⟩
  let s := rnd (rnd (rnd (rnd (rnd (rnd (rnd z m0) m1) m2) m3) m4) m5) (prm m5)
  (⟨pk (s.v0 ^^^ s.v8) (s.v1 ^^^ s.v9), pk (s.v2 ^^^ s.v10) (s.v3 ^^^ s.v11), pk (s.v4 ^^^ s.v12) (s.v5 ^^^ s.v13), pk (s.v6 ^^^ s.v14) (s.v7 ^^^ s.v15)⟩,
   ⟨pk (s.v8 ^^^ z.v0) (s.v9 ^^^ z.v1), pk (s.v10 ^^^ z.v2) (s.v11 ^^^ z.v3), pk (s.v12 ^^^ z.v4) (s.v13 ^^^ z.v5), pk (s.v14 ^^^ z.v6) (s.v15 ^^^ z.v7)⟩)
def cF : Cf := fun t f k p q => let y := cmp2 ⟨t⟩ ⟨f⟩ (decW k) (decW p) (decW q); (encW y.1, encW y.2)
theorem cmp2_eq (t f k p q) : (encW (cmp2 t f k p q).1, encW (cmp2 t f k p q).2) = realC t.toBitVec f.toBitVec (encW k) (encW p) (encW q) := by
  refine Prod.ext ((congrArg encW (congrFun (congrFun (congrFun (congrFun (congrFun cmp_fast t) f) k) p) q).symm).trans (cmp_eq t f k p q)) ?_
  have a : BitVec.ofNat 32 (f.toBitVec.toNat % 2 ^ 32) = (ByteBridge.lo f).toBitVec := by
    rw [lo_eq]; apply BitVec.eq_of_toNat_eq; simp
  have b : BitVec.ofNat 32 (f.toBitVec.toNat / 2 ^ 32) = (hi f).toBitVec := by
    rw [hi_eq]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]
  have m : RowChecker.flat ((List.range 8).map (((encW p).l ++ (encW q).l).getD · 0)) = (un p q).l := by
    simp only [un, S.l, lo_eq, hi_eq]; rfl
  have e := rnds_l 7 (un k ⟨IV.a, IV.b, t, f⟩) (un p q)
  simp only [realC, Cell.cmpHi, a, b, m, ← lo_eq, ← hi_eq]
  rw [show _root_.BlakeCompression.rounds 7 _ _ = _ from (congrArg (_root_.BlakeCompression.rounds 7 · _) (by simp only [un, S.l, lo_eq, hi_eq]; rfl)).trans e.symm]
  have c : (cmp2 t f k p q).2 = let s := rnds 7 (un k ⟨IV.a, IV.b, t, f⟩) (un p q); ⟨pk (s.v8 ^^^ ByteBridge.lo k.a) (s.v9 ^^^ hi k.a), pk (s.v10 ^^^ ByteBridge.lo k.b) (s.v11 ^^^ hi k.b), pk (s.v12 ^^^ ByteBridge.lo k.c) (s.v13 ^^^ hi k.c), pk (s.v14 ^^^ ByteBridge.lo k.d) (s.v15 ^^^ hi k.d)⟩ := by simp only [cmp2, rnds, IV]; rfl
  rw [c]; generalize rnds 7 _ _ = s
  simp only [encW, ByteBridge.pk_eq, UInt32.toBitVec_xor, lo_eq, hi_eq]; rfl
theorem cF_eq : cF = realC := by funext t f k p q; exact cmp2_eq ⟨t⟩ ⟨f⟩ (decW k) (decW p) (decW q)
#print axioms cF_eq
end RecursiveGate
