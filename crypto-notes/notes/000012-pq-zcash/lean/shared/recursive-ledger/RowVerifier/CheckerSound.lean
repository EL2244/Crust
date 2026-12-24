import RowVerifier.CheckerDefs
import WordProgramProof.RowRelation
/-! The checker's rows give u = H_202(al, H_201(ask)) on real BLAKE3. -/
namespace TowerProofs.SlotPrograms.Prog
open LedgerRules.ChainCircuits
variable {P : Prog} {y u : ℕ → W} {o : ℕ} {f g : O} {v : UInt32}
theorem ops8 : ∀ l, tie l = true → let x := P.env y u; let z := (P.part 15 l).ev x; let p := (P.part 8 l).ev x; let s := fun a => xor (l.map fun t => t.2.w a (x t.1))
    s 0 = z &&& M1 ∧ s 1 = z &&& M1 ∧ s 2 = (z &&& M1) ^^^ (z ^^^ p).rotateRight 1
  | [], _ => by simp only [part, List.foldr_nil, ev0, List.map_nil]; decide
  | t :: l, h => by
    simp only [tie, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b, c⟩ := ops8 l h.2
    simp only [part] at a b c
    simp only [List.map_cons, xor_cons, a, b, c, part, List.foldr_cons]
    simp only [Pc.w, h.1.2.1, h.1.2.2, BitVec.and_allOnes]
    rcases h.1.1 with e | e <;> simp only [e, Nat.reduceEqDiff, if_true, if_false, ev_x, ev_atom, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, true_and, false_and, Bool.false_eq_true] <;>
      generalize BitVec.rotateLeft _ _ &&& _ = s <;> refine ⟨?_, ?_, ?_⟩ <;> bits
theorem zO_ok (H : P.Holds y u) {n} : R (P.env y u) o (P.zO n) 0 := fun z e => by
  simp only [zO, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨r, m, c, rfl⟩ := e
  have := H r (List.mem_of_getElem? m); obtain ⟨s0, s1, s2⟩ := ops8 (P := P) (y := y) (u := u) _ c
  simp only [pcs, List.map_flatMap, List.map_map, Function.comp_def] at s0 s1 s2
  simp only [op, s0, s1, s2] at this
  rw [ev_x, pcs]; generalize Fm.ev _ _ ^^^ _ = q at this; generalize _ &&& M1 = w at this
  have z : q = 0#64 := BitVec.eq_of_getLsbD_eq fun i l => by
    have b := congrArg (·.getLsbD ((i + 63) % 64)) this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, rotr_get _ (show (i + 63) % 64 < 64 by omega), show ((i + 63) % 64 + 1) % 64 = i by omega, BitVec.getLsbD_zero] at b ⊢; revert b; bcs
  rw [z]; simp
theorem outB_ok (ho : o = 0 ∨ o = 32) (H : P.Holds y u) {n i a b} (k : P.outB n i f g = true) (A : R (P.env y u) o f a) (B : R (P.env y u) o g b) (C : R (P.env y u) o (some (0, [(n + 8 + i, 32, LO), P.pu i])) v) : a ^^^ b = v := by
  have z : R (P.env y u) o (some (0, [])) 0 := fun _ e => by cases e; rw [ev0]; rcases ho with rfl | rfl <;> rfl
  have := (z _ rfl).symm.trans (((A.xo B).xo C).xo (zO_ok H (n := 336 + i)) _ (of_decide_eq_true k))
  exact UInt32.toBitVec_inj.1 (BitVec.xor_eq_zero_iff.1 (by simpa using this.symm))
attribute [local irreducible] rndsF ByteBridge.rnds outB in
/-- ROWS => RELATION: ask = the low lanes of the 16 input words, al = the high lanes of the first 8 -/
theorem checkQ_sound {n k c} {c' : Leaf.Dg} (h : P.checkQ n k c = true) (H : P.Holds y (pubR c' c')) : decW c' = ByteBridge.cmp 0 (ByteBridge.lf 64 10) c (lane y 32 n) (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k (lane y 0 n) (lane y 0 (n + 8))) := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨n1, n2, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ex : P.env y (pubR c' c') = x
  have e1 : ∀ i < 16, x (n + i) = y (n + i) := fun i l => ex ▸ if_pos (by omega)
  have e2 : ∀ i < 8, tv x (P.pu i) = (pubR c' c' (i / 2)).rotateLeft (32 - 32 * (i % 2)) &&& ~~~LO := fun i l => by rw [← ex, tv, pu, env, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have M : ∀ j, ∀ i < 16, R x j (some (0, [(n + i, 0, BitVec.allOnes 64)])) ⟨(y (n + i)).extractLsb' j 32⟩ := fun j i l _ e => by
    cases e; simp only [Fm.ev, xor, tv, e1 i l, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes]; simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
  have T : ∀ l h, R x 0 (two l h) l ∧ R x 32 (two l h) h := fun l h => ⟨fun _ e => by cases e; simp [Fm.ev, xor, lo_pk], fun _ e => by cases e; simp [Fm.ev, xor, lo_pk]⟩
  have U : ∀ i < 8, R x 0 (some (0, [(n + 8 + i, 32, LO), P.pu i])) ⟨(y (n + 8 + i)).extractLsb' 32 32⟩ ∧ R x 32 (some (0, [(n + 8 + i, 32, LO), P.pu i])) ⟨(pubR c' c' (i / 2)).extractLsb' (32 * (i % 2)) 32⟩ := fun i l => by
    have := e1 (8 + i) (by omega); rw [← Nat.add_assoc] at this
    constructor <;> intro _ e <;> cases e <;> simp only [Fm.ev, xor, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, e2 i l] <;>
      simp [tv, this, BitVec.extractLsb'_xor, (halves _).1, (halves _).2.1, (halves _).2.2 _ (Nat.mod_lt _ two_pos)]
  have m : ∀ j, RS x j (m0 n) (ByteBridge.un (lane y j n) (lane y j (n + 8))) := fun j => by
    simp only [ByteBridge.un, lane, un_pk, Nat.add_assoc]
    exact ⟨M j 0 (by omega), M j 1 (by omega), M j 2 (by omega), M j 3 (by omega), M j 4 (by omega), M j 5 (by omega), M j 6 (by omega), M j 7 (by omega), M j 8 (by omega), M j 9 (by omega), M j 10 (by omega), M j 11 (by omega), M j 12 (by omega), M j 13 (by omega), M j 14 (by omega), M j 15 (by omega)⟩
  subst ex
  have a := rnds_ok (.inl rfl) H 7 0 (sB k c) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have b := rnds_ok (.inr rfl) H 7 0 (sB k c) _ (ByteBridge.un c ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ (by
    simp -implicitDefEqProofs only [sB, ByteBridge.un]
    exact ⟨(T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  have ek : ByteBridge.cmp 0 (ByteBridge.lf 64 10) k (lane y 0 n) (lane y 0 (n + 8)) = lane y 32 (n + 8) := by
    simp only [ByteBridge.cmp, outB_ok (.inl rfl) H h0 a.v0 a.v8 (U 0 (by omega)).1, outB_ok (.inl rfl) H h1 a.v1 a.v9 (U 1 (by omega)).1, outB_ok (.inl rfl) H h2 a.v2 a.v10 (U 2 (by omega)).1, outB_ok (.inl rfl) H h3 a.v3 a.v11 (U 3 (by omega)).1, outB_ok (.inl rfl) H h4 a.v4 a.v12 (U 4 (by omega)).1, outB_ok (.inl rfl) H h5 a.v5 a.v13 (U 5 (by omega)).1, outB_ok (.inl rfl) H h6 a.v6 a.v14 (U 6 (by omega)).1, outB_ok (.inl rfl) H h7 a.v7 a.v15 (U 7 (by omega)).1]; rfl
  rw [ek]
  simp only [ByteBridge.cmp, outB_ok (.inr rfl) H h0 b.v0 b.v8 (U 0 (by omega)).2, outB_ok (.inr rfl) H h1 b.v1 b.v9 (U 1 (by omega)).2, outB_ok (.inr rfl) H h2 b.v2 b.v10 (U 2 (by omega)).2, outB_ok (.inr rfl) H h3 b.v3 b.v11 (U 3 (by omega)).2, outB_ok (.inr rfl) H h4 b.v4 b.v12 (U 4 (by omega)).2, outB_ok (.inr rfl) H h5 b.v5 b.v13 (U 5 (by omega)).2, outB_ok (.inr rfl) H h6 b.v6 b.v14 (U 6 (by omega)).2, outB_ok (.inr rfl) H h7 b.v7 b.v15 (U 7 (by omega)).2]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, pk_un]; rfl
theorem op_congr {x x' : ℕ → W} {r : List (ℕ × ℕ)} (e : ∀ t ∈ r, x t.1 = x' t.1) (a) : P.op a x r = P.op a x' r := congrArg xor (List.flatMap_congr fun t m => by rw [e t m])
theorem env_pad (x i) : (P.pad x).env y u i = if i < P.NW then y i else if i < P.NW + P.NP then u (i - P.NW) else .ofNat 64 ((P.cst ++ x).getD (i - P.NW - P.NP) 0) := rfl
theorem pad_holds {x} (h : P.padOk x = true) (H : P.Holds y u) : (P.pad x).Holds y u := fun r m => by
  show P.op _ _ _ &&& P.op _ _ _ = P.op _ _ _
  rcases of_decide_eq_true (List.all_eq_true.1 h r m) with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [op_congr (x := (P.pad x).env y u) (x' := P.env y u) (r := r) fun t n => by
      have := of_decide_eq_true (List.all_eq_true.1 b t n); rw [env_pad, env]; split; rfl; split; rfl; rw [List.getD_append _ _ _ _ (by omega)]]; exact H r a
  · simp only [op_congr (x := (P.pad x).env y u) (x' := (P.pad x).env (fun _ => 0) fun _ => 0) (r := r) fun t n => by
      have := of_decide_eq_true (List.all_eq_true.1 a t n); rw [env_pad, env_pad, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]]; exact b
/-- ROWS => RELATION; u is read below 4 only -/
theorem checkB_sound {n k c} {d : Leaf.Dg} (h : P.checkB n k c = true) (e : ∀ i < 4, u i = d.l.getD i 0) (H : P.Holds y u) :
    decW d = ByteBridge.cmp 0 (ByteBridge.lf 64 10) c (lane y 32 n) (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k (lane y 0 n) (lane y 0 (n + 8))) := by
  have h := Bool.and_eq_true_iff.1 h
  have n4 : P.NP = 4 := (of_decide_eq_true (Bool.and_eq_true_iff.1 h.2).1).2
  refine checkQ_sound h.2 (pad_holds h.1 ?_)
  have : P.env y (pubR d d) = P.env y u := funext fun i => by
    simp only [env]; split; rfl; split; swap; rfl
    rw [e _ (by omega), pubR, List.getD_append _ _ _ _ (by show _ < 4; omega)]
  rwa [Holds, this]
#print axioms checkB_sound
end TowerProofs.SlotPrograms.Prog
