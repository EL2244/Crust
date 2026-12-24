import LedgerRules.ByteHash
import LedgerRules.GateRelation
/-! Bridge: the byte instance is the one that the circuit theorems assume (CompiledCircuits.Real over BLAKE3). -/
namespace LedgerRules.ChainCircuits
open TowerField Leaf CompiledCircuits
def decW (x : Dg) : W4 := ⟨⟨x.a⟩, ⟨x.b⟩, ⟨x.c⟩, ⟨x.d⟩⟩
def encW (x : W4) : Dg := ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec⟩
namespace ByteBridge
def S.l (s : S) : List (BitVec 32) := [s.v0.toBitVec, s.v1.toBitVec, s.v2.toBitVec, s.v3.toBitVec, s.v4.toBitVec, s.v5.toBitVec, s.v6.toBitVec, s.v7.toBitVec,
  s.v8.toBitVec, s.v9.toBitVec, s.v10.toBitVec, s.v11.toBitVec, s.v12.toBitVec, s.v13.toBitVec, s.v14.toBitVec, s.v15.toBitVec]
def G (a b c d x y : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + x; let d1 := (d ^^^ a1).rotateRight 16; let c1 := c + d1; let b1 := (b ^^^ c1).rotateRight 12
  let a3 := a1 + b1 + y; let d2 := (d1 ^^^ a3).rotateRight 8; let c2 := c1 + d2
  (a3, (b1 ^^^ c2).rotateRight 7, c2, d2)
theorem gU_eq (a b c d x y) : let p := gU a b c d x y; let q := G a.toBitVec b.toBitVec c.toBitVec d.toBitVec x.toBitVec y.toBitVec
    p.1.toBitVec = q.1 ∧ p.2.1.toBitVec = q.2.1 ∧ p.2.2.1.toBitVec = q.2.2.1 ∧ p.2.2.2.toBitVec = q.2.2.2 := ⟨rfl, rfl, rfl, rfl⟩
section
variable (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : BitVec 32)
theorem g0 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 4 8 12 x y =
    [(G v0 v4 v8 v12 x y).1, v1, v2, v3, (G v0 v4 v8 v12 x y).2.1, v5, v6, v7, (G v0 v4 v8 v12 x y).2.2.1, v9, v10, v11, (G v0 v4 v8 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g1 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 5 9 13 x y =
    [v0, (G v1 v5 v9 v13 x y).1, v2, v3, v4, (G v1 v5 v9 v13 x y).2.1, v6, v7, v8, (G v1 v5 v9 v13 x y).2.2.1, v10, v11, v12, (G v1 v5 v9 v13 x y).2.2.2, v14, v15] := rfl
theorem g2 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 6 10 14 x y =
    [v0, v1, (G v2 v6 v10 v14 x y).1, v3, v4, v5, (G v2 v6 v10 v14 x y).2.1, v7, v8, v9, (G v2 v6 v10 v14 x y).2.2.1, v11, v12, v13, (G v2 v6 v10 v14 x y).2.2.2, v15] := rfl
theorem g3 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 7 11 15 x y =
    [v0, v1, v2, (G v3 v7 v11 v15 x y).1, v4, v5, v6, (G v3 v7 v11 v15 x y).2.1, v8, v9, v10, (G v3 v7 v11 v15 x y).2.2.1, v12, v13, v14, (G v3 v7 v11 v15 x y).2.2.2] := rfl
theorem g4 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 5 10 15 x y =
    [(G v0 v5 v10 v15 x y).1, v1, v2, v3, v4, (G v0 v5 v10 v15 x y).2.1, v6, v7, v8, v9, (G v0 v5 v10 v15 x y).2.2.1, v11, v12, v13, v14, (G v0 v5 v10 v15 x y).2.2.2] := rfl
theorem g5 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 6 11 12 x y =
    [v0, (G v1 v6 v11 v12 x y).1, v2, v3, v4, v5, (G v1 v6 v11 v12 x y).2.1, v7, v8, v9, v10, (G v1 v6 v11 v12 x y).2.2.1, (G v1 v6 v11 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g6 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 7 8 13 x y =
    [v0, v1, (G v2 v7 v8 v13 x y).1, v3, v4, v5, v6, (G v2 v7 v8 v13 x y).2.1, (G v2 v7 v8 v13 x y).2.2.1, v9, v10, v11, v12, (G v2 v7 v8 v13 x y).2.2.2, v14, v15] := rfl
theorem g7 : _root_.BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 4 9 14 x y =
    [v0, v1, v2, (G v3 v4 v9 v14 x y).1, (G v3 v4 v9 v14 x y).2.1, v5, v6, v7, v8, (G v3 v4 v9 v14 x y).2.2.1, v10, v11, v12, v13, (G v3 v4 v9 v14 x y).2.2.2, v15] := rfl
end
theorem rnd_l (s m) : (rnd s m).l = _root_.BlakeCompression.round s.l m.l := by
  simp only [_root_.BlakeCompression.round, S.l, g0, g1, g2, g3, g4, g5, g6, g7, rnd, (gU_eq _ _ _ _ _ _).1, (gU_eq _ _ _ _ _ _).2.1, (gU_eq _ _ _ _ _ _).2.2.1, (gU_eq _ _ _ _ _ _).2.2.2]; rfl
theorem rnds_l : ∀ n s m, (rnds n s m).l = _root_.BlakeCompression.rounds n s.l m.l
  | 0, _, _ => rfl
  | n + 1, s, m => by rw [rnds, rnds_l, rnd_l]; rfl
theorem lo_eq (x : UInt64) : (lo x).toBitVec = x.toBitVec.extractLsb' 0 32 := by ext i h; simp [lo]
theorem hi_eq (x : UInt64) : (hi x).toBitVec = x.toBitVec.extractLsb' 32 32 := by ext i h; simp [hi]
theorem pk_eq (l h) : (pk l h).toBitVec = h.toBitVec ++ l.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i u; show _ = (h.toBitVec ++ l.toBitVec : BitVec (32 + 32)).getLsbD i
  rw [BitVec.getLsbD_append]; by_cases c : i < 32
  · simp [pk, u, c, -BitVec.getLsbD_eq_getElem]
  · simp [pk, u, c, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge _ _ (show 32 ≤ i from by omega), show i - 32 < 64 by omega]
theorem cmp_eq (t f k p q) : encW (cmp t f k p q) = (realC t.toBitVec f.toBitVec (encW k) (encW p) (encW q)).1 := by
  have a : BitVec.ofNat 32 (f.toBitVec.toNat % 2 ^ 32) = (lo f).toBitVec := by
    rw [lo_eq]; apply BitVec.eq_of_toNat_eq; simp
  have b : BitVec.ofNat 32 (f.toBitVec.toNat / 2 ^ 32) = (hi f).toBitVec := by
    rw [hi_eq]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]
  have m : RowChecker.flat ((List.range 8).map (((encW p).l ++ (encW q).l).getD · 0)) = (un p q).l := by
    simp only [un, S.l, lo_eq, hi_eq]; rfl
  have e := rnds_l 7 (un k ⟨IV.a, IV.b, t, f⟩) (un p q)
  simp only [realC, Leaf.cmp, a, b, m, _root_.BlakeCompression.compress, _root_.BlakeCompression.compressIV, ← lo_eq, ← hi_eq]
  rw [show _root_.BlakeCompression.rounds 7 _ _ = _ from (congrArg (_root_.BlakeCompression.rounds 7 · _) (by simp only [un, S.l, lo_eq, hi_eq]; rfl)).trans e.symm]
  simp only [cmp, encW, pk_eq]; rfl
theorem chunk_eq (xs : List Dg) (k) (h : xs ≠ []) : encW (chunk 0 10 0 (decW k) (xs.map decW)) = chain (cmpC realC) Z k xs := by
  fun_induction chain (cmpC realC) Z k xs with
  | case1 => exact (h rfl).elim
  | case2 => exact cmp_eq ..
  | case3 => exact cmp_eq ..
  | case4 k a b l g ih =>
    cases l with
    | nil => exact (g rfl).elim
    | cons => rw [← ih (by simp), ← show encW _ = cmpC realC 64 0 k a b from cmp_eq 0 (lf 64 0) (decW k) (decW a) (decW b)]; rfl
end ByteBridge
theorem real (net chid) : Real (opsB net chid) realC (fun t => encW (tagCv net chid t)) decW encW where
  de _ := rfl
  ed _ := rfl
  H t xs h := by
    simp only [short, Bool.and_eq_true, decide_eq_true_eq] at h
    have n : xs ≠ [] := List.length_pos_iff.1 h.1
    rw [← ByteBridge.chunk_eq xs _ n]
    exact hashT_short net chid (by simpa using n) (by simpa using h.2)
  num x := num_toNat net chid (decW x)
  lt x y := W4.lt_iff (decW x) (decW y)
#print axioms real
end LedgerRules.ChainCircuits
