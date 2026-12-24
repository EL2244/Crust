import WordProgramProof.RelationToRows
/-! Rows without a link: the last row ends the hash (flags chunk end, root). check and check_sound for this row, whose relation differs from the other rows' in this one constant. -/
namespace TowerProofs.SlotPrograms
open LedgerRules.ChainCircuits
def RowRelL (k c c' a0 a1 al : W4) : Prop := c' = ByteBridge.cmp 0 (ByteBridge.lf 64 10) c al (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1)
namespace Prog
def sL (P : Prog) (k : W4) : SF := { P.s0 k with v15 := two 10 10 }
def checkL (P : Prog) (o : Nat) (k : W4) : Bool := let s := P.rndsF 7 0 (P.sL k) (m0 o)
  (o + 16 ≤ P.NW ∧ P.NP = 8) && (P.out o 0 s.v0 s.v8 && P.out o 1 s.v1 s.v9 && P.out o 2 s.v2 s.v10 && P.out o 3 s.v3 s.v11 && P.out o 4 s.v4 s.v12 && P.out o 5 s.v5 s.v13 && P.out o 6 s.v6 s.v14 && P.out o 7 s.v7 s.v15)
/-- full for this row -/
def fullL (P : Prog) (o : ℕ) (k : W4) : Bool := let s := ({ P with rows := P.rows.take 336 } : Prog).rndsF 7 0 (P.sL k) (m0 o)
  ((P.rows.length = 344 ∧ 336 ≤ o ∧ o + 16 ≤ P.NW ∧ P.NP = 8) && (List.range 336).all fun n => let l := P.pcs (P.row n)
    adder l && ((P.part 14 l).2 ++ (P.part 13 l).2 ++ ((P.part 15 l).x (wd n)).2).all fun t => t.1 < n ∨ 336 ≤ t.1) && (P.out o 0 s.v0 s.v8 && P.out o 1 s.v1 s.v9 && P.out o 2 s.v2 s.v10 && P.out o 3 s.v3 s.v11 && P.out o 4 s.v4 s.v12 && P.out o 5 s.v5 s.v13 && P.out o 6 s.v6 s.v14 && P.out o 7 s.v7 s.v15)
variable {P : Prog} {y : ℕ → W}
attribute [local irreducible] rndsF ByteBridge.rnds out in
/-- ROWS => RELATION: ask = the low lanes of the 16 input words, al = the high lanes of the first 8 -/
theorem checkL_sound {n k c c'} (h : P.checkL n k = true) (H : P.Holds y (pubR c c')) : RowRelL k (decW c) (decW c') (lane y 0 n) (lane y 0 (n + 8)) (lane y 32 n) := by
  simp only [checkL, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨n1, n2, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ex : P.env y (pubR c c') = x
  have e1 : ∀ i < 16, x (n + i) = y (n + i) := fun i l => ex ▸ if_pos (by omega)
  have e2 : ∀ i < 16, tv x (P.pu i) = (pubR c c' (i / 2)).rotateLeft (32 - 32 * (i % 2)) &&& ~~~LO := fun i l => by rw [← ex, tv, pu, env, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have M : ∀ j, ∀ i < 16, R x j (some (0, [(n + i, 0, BitVec.allOnes 64)])) ⟨(y (n + i)).extractLsb' j 32⟩ := fun j i l _ e => by
    cases e; simp only [Fm.ev, xor, tv, e1 i l, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes]; simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
  have T : ∀ l h, R x 0 (two l h) l ∧ R x 32 (two l h) h := fun l h => ⟨fun _ e => by cases e; simp [Fm.ev, xor, lo_pk], fun _ e => by cases e; simp [Fm.ev, xor, lo_pk]⟩
  have C : ∀ v, ∀ i < 8, R x 0 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) v ∧ R x 32 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) ⟨(pubR c c' (i / 2)).extractLsb' (32 * (i % 2)) 32⟩ := fun v i l => by
    constructor <;> intro _ e <;> cases e <;> simp [Fm.ev, xor, e2 i (by omega), BitVec.extractLsb'_xor, lo_pk, (halves _).2.2 (i % 2) (by omega)]
  have U : ∀ i < 8, R x 0 (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(y (n + 8 + i)).extractLsb' 32 32⟩ ∧ R x 32 (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(pubR c c' ((8 + i) / 2)).extractLsb' (32 * ((8 + i) % 2)) 32⟩ := fun i l => by
    have := e1 (8 + i) (by omega); rw [← Nat.add_assoc] at this
    constructor <;> intro _ e <;> cases e <;> simp only [Fm.ev, xor, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, e2 (8 + i) (by omega)] <;>
      simp [tv, this, BitVec.extractLsb'_xor, (halves _).1, (halves _).2.1, (halves _).2.2 _ (Nat.mod_lt _ two_pos)]
  have m : ∀ j, RS x j (m0 n) (ByteBridge.un (lane y j n) (lane y j (n + 8))) := fun j => by
    simp only [ByteBridge.un, lane, un_pk, Nat.add_assoc]
    exact ⟨M j 0 (by omega), M j 1 (by omega), M j 2 (by omega), M j 3 (by omega), M j 4 (by omega), M j 5 (by omega), M j 6 (by omega), M j 7 (by omega), M j 8 (by omega), M j 9 (by omega), M j 10 (by omega), M j 11 (by omega), M j 12 (by omega), M j 13 (by omega), M j 14 (by omega), M j 15 (by omega)⟩
  subst ex
  have a := rnds_ok (.inl rfl) H 7 0 (P.sL k) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(C _ 0 (by omega)).1, (C _ 1 (by omega)).1, (C _ 2 (by omega)).1, (C _ 3 (by omega)).1, (C _ 4 (by omega)).1, (C _ 5 (by omega)).1, (C _ 6 (by omega)).1, (C _ 7 (by omega)).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have b := rnds_ok (.inr rfl) H 7 0 (P.sL k) _ (ByteBridge.un (decW c) ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ (by
    have q : ∀ z : W, ByteBridge.lo ⟨z⟩ = ⟨z.extractLsb' 0 32⟩ ∧ ByteBridge.hi ⟨z⟩ = ⟨z.extractLsb' 32 32⟩ := fun z => ⟨UInt32.toBitVec_inj.1 (ByteBridge.lo_eq _), UInt32.toBitVec_inj.1 (ByteBridge.hi_eq _)⟩
    simp only [ByteBridge.un, decW, q]
    exact ⟨(C _ 0 (by omega)).2, (C _ 1 (by omega)).2, (C _ 2 (by omega)).2, (C _ 3 (by omega)).2, (C _ 4 (by omega)).2, (C _ 5 (by omega)).2, (C _ 6 (by omega)).2, (C _ 7 (by omega)).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  have ek : ByteBridge.cmp 0 (ByteBridge.lf 64 10) k (lane y 0 n) (lane y 0 (n + 8)) = lane y 32 (n + 8) := by
    simp only [ByteBridge.cmp, out_ok (.inl rfl) H h0 a.v0 a.v8 (U 0 (by omega)).1, out_ok (.inl rfl) H h1 a.v1 a.v9 (U 1 (by omega)).1, out_ok (.inl rfl) H h2 a.v2 a.v10 (U 2 (by omega)).1, out_ok (.inl rfl) H h3 a.v3 a.v11 (U 3 (by omega)).1, out_ok (.inl rfl) H h4 a.v4 a.v12 (U 4 (by omega)).1, out_ok (.inl rfl) H h5 a.v5 a.v13 (U 5 (by omega)).1, out_ok (.inl rfl) H h6 a.v6 a.v14 (U 6 (by omega)).1, out_ok (.inl rfl) H h7 a.v7 a.v15 (U 7 (by omega)).1]; rfl
  rw [RowRelL, ek]
  simp only [ByteBridge.cmp, out_ok (.inr rfl) H h0 b.v0 b.v8 (U 0 (by omega)).2, out_ok (.inr rfl) H h1 b.v1 b.v9 (U 1 (by omega)).2, out_ok (.inr rfl) H h2 b.v2 b.v10 (U 2 (by omega)).2, out_ok (.inr rfl) H h3 b.v3 b.v11 (U 3 (by omega)).2, out_ok (.inr rfl) H h4 b.v4 b.v12 (U 4 (by omega)).2, out_ok (.inr rfl) H h5 b.v5 b.v13 (U 5 (by omega)).2, out_ok (.inr rfl) H h6 b.v6 b.v14 (U 6 (by omega)).2, out_ok (.inr rfl) H h7 b.v7 b.v15 (U 7 (by omega)).2]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, pk_un]; rfl
#print axioms checkL_sound
end Prog
end TowerProofs.SlotPrograms
