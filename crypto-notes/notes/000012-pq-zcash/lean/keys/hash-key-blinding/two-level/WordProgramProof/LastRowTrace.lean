import WordProgramProof.RelationToRows
import WordProgramProof.LastRowCheck
/-! Rows without a link, last row: trace and trace_holds, with the one constant in which it differs. -/
namespace TowerProofs.SlotPrograms
open LedgerRules.ChainCircuits
def stepL (c a b : W4) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 64 10) c a b
namespace Prog
variable (P : Prog) (o : ℕ) (k : W4)
/-- THE TRACE on ask = (a0, a1), al, c -/
def traceL (a0 a1 al c : W4) : ℕ → W := let tk := ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1
  P.grow (pubR (encW c) (encW (stepL c al tk))) (fun i => ((ByteBridge.un al tk).l.getD (i - o) 0 ++ (ByteBridge.un a0 a1).l.getD (i - o) 0 : BitVec (32 + 32))) 336
variable {P o k}
variable (h : P.fullL o k = true) (a0 a1 al c : W4)
include h
attribute [local irreducible] rndsF out grow in
theorem traceL_in : let y := P.traceL o k a0 a1 al c; (lane y 0 o = a0 ∧ lane y 0 (o + 8) = a1) ∧ lane y 32 o = al ∧ lane y 32 (o + 8) = ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 := by
  simp only [fullL, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : ∀ u x i, P.grow u x 336 (o + i) = x (o + i) := fun u x i => (grow_eq (n := 0) 336 (by omega)).trans (by rw [grow])
  refine ⟨lane_un _ _ _ _ _ fun i _ => ?_, lane_un _ _ _ _ _ fun i _ => ?_⟩ <;> rw [traceL, e, Nat.add_sub_cancel_left]
  exacts [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
attribute [local irreducible] rndsF ByteBridge.rnds out in
/-- every ask, al, c has words that meet the rows -/
theorem traceL_holds : P.Holds (P.traceL o k a0 a1 al c) (pubR (encW c) (encW (stepL c al (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1)))) := by
  obtain ⟨⟨i0, i1⟩, i2, i3⟩ := traceL_in h a0 a1 al c
  simp only [fullL, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true, List.mem_range, List.mem_append] at h
  obtain ⟨n0, n3, n1, n2, t, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ec : stepL c al _ = c'
  obtain ⟨x0, ey⟩ : ∃ x, P.traceL o k a0 a1 al c = P.grow (pubR (encW c) (encW c')) x 336 := ⟨_, by rw [← ec, traceL]⟩
  generalize P.traceL o k a0 a1 al c = y at *
  have H : ({ P with rows := P.rows.take 336 } : Prog).Holds y (pubR (encW c) (encW c')) := fun r m => by
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m
    have l' : n < 336 := by simp at l; omega
    have er : (P.rows.take 336)[n] = P.row n := by rw [List.getElem_take, row, List.getD_eq_getElem]
    have g : ∀ f : Fm, (∀ t ∈ f.2, t.1 < n ∨ 336 ≤ t.1) → f.ev (P.env y (pubR (encW c) (encW c'))) = f.ev (P.env (P.grow (pubR (encW c) (encW c')) x0 n) (pubR (encW c) (encW c'))) := fun f q => ev_congr fun t m => by
      have := q t m; simp only [env, ey]; rw [show 336 = n + (336 - n) by omega, grow_eq _ (by omega)]
    have v : P.env y (pubR (encW c) (encW c')) n = P.grow (pubR (encW c) (encW c')) x0 (n + 1) n := by rw [env, if_pos (by omega), ey, show 336 = n + 1 + (335 - n) by omega, grow_eq _ (by omega)]
    rw [grow, Function.update_self, ← g _ fun _ m => (t n l').2 _ (.inl (.inl m)), ← g _ fun _ m => (t n l').2 _ (.inl (.inr m)), ← g _ fun _ m => (t n l').2 _ (.inr m), ev_x, ev_wd, ← BitVec.xor_assoc, eq_comm, ← BitVec.xor_eq_zero_iff, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_eq_zero_iff] at v
    refine er ▸ row_of (P := P) (t n l').1 ?_
    rintro _ (rfl | rfl) <;> simp only [← v]
    exacts [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  generalize ex : P.env y (pubR (encW c) (encW c')) = x
  have e1 : ∀ i < 16, x (o + i) = y (o + i) := fun i l => ex ▸ if_pos (by omega)
  have e2 : ∀ i < 16, tv x (P.pu i) = (pubR (encW c) (encW c') (i / 2)).rotateLeft (32 - 32 * (i % 2)) &&& ~~~LO := fun i l => by rw [← ex, tv, pu, env, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have M : ∀ j, ∀ i < 16, R x j (some (wd (o + i))) ⟨(y (o + i)).extractLsb' j 32⟩ := fun j i l _ e => by cases e; rw [ev_wd, e1 i l]
  have T : ∀ l h, R x 0 (two l h) l ∧ R x 32 (two l h) h := fun l h => ⟨fun _ e => by cases e; simp [Fm.ev, xor, lo_pk], fun _ e => by cases e; simp [Fm.ev, xor, lo_pk]⟩
  have C : ∀ v, ∀ i < 8, R x 0 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) v ∧ R x 32 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) ⟨(pubR (encW c) (encW c') (i / 2)).extractLsb' (32 * (i % 2)) 32⟩ := fun v i l => by
    constructor <;> intro _ e <;> cases e <;> simp [Fm.ev, xor, e2 i (by omega), BitVec.extractLsb'_xor, lo_pk, (halves _).2.2 (i % 2) (by omega)]
  have U : ∀ i < 8, R x 0 (some (0, [(o + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(y (o + 8 + i)).extractLsb' 32 32⟩ ∧ R x 32 (some (0, [(o + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(pubR (encW c) (encW c') ((8 + i) / 2)).extractLsb' (32 * ((8 + i) % 2)) 32⟩ := fun i l => by
    have := e1 (8 + i) (by omega); rw [← Nat.add_assoc] at this
    constructor <;> intro _ e <;> cases e <;> simp only [Fm.ev, xor, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, e2 (8 + i) (by omega)] <;>
      simp [tv, this, BitVec.extractLsb'_xor, (halves _).1, (halves _).2.1, (halves _).2.2 _ (Nat.mod_lt _ two_pos)]
  have m : ∀ j, RS x j (m0 o) (ByteBridge.un (lane y j o) (lane y j (o + 8))) := fun j => by
    simp only [ByteBridge.un, lane, un_pk, Nat.add_assoc]
    exact ⟨M j 0 (by omega), M j 1 (by omega), M j 2 (by omega), M j 3 (by omega), M j 4 (by omega), M j 5 (by omega), M j 6 (by omega), M j 7 (by omega), M j 8 (by omega), M j 9 (by omega), M j 10 (by omega), M j 11 (by omega), M j 12 (by omega), M j 13 (by omega), M j 14 (by omega), M j 15 (by omega)⟩
  subst ex
  have a := rnds_ok (.inl rfl) H 7 0 (P.sL k) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(C _ 0 (by omega)).1, (C _ 1 (by omega)).1, (C _ 2 (by omega)).1, (C _ 3 (by omega)).1, (C _ 4 (by omega)).1, (C _ 5 (by omega)).1, (C _ 6 (by omega)).1, (C _ 7 (by omega)).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have q : ∀ z : UInt64, ByteBridge.lo z = ⟨z.toBitVec.extractLsb' 0 32⟩ ∧ ByteBridge.hi z = ⟨z.toBitVec.extractLsb' 32 32⟩ := fun z => ⟨UInt32.toBitVec_inj.1 (ByteBridge.lo_eq _), UInt32.toBitVec_inj.1 (ByteBridge.hi_eq _)⟩
  have b := rnds_ok (.inr rfl) H 7 0 (P.sL k) _ (ByteBridge.un c ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ (by
    simp only [ByteBridge.un, q c.a, q c.b, q c.c, q c.d]
    exact ⟨(C _ 0 (by omega)).2, (C _ 1 (by omega)).2, (C _ 2 (by omega)).2, (C _ 3 (by omega)).2, (C _ 4 (by omega)).2, (C _ 5 (by omega)).2, (C _ 6 (by omega)).2, (C _ 7 (by omega)).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  rw [i0, i1] at a; rw [i2, i3] at b
  have j := congrArg (ByteBridge.un · c') i3; have j' := congrArg (ByteBridge.un · c') ec
  simp only [stepL] at j'; generalize ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 = tk at b j'
  simp only [ByteBridge.un.eq_1 _ c', lane, ByteBridge.cmp, un_pk, ByteBridge.S.mk.injEq, and_true] at j j'
  simp only [q c'.a, q c'.b, q c'.c, q c'.d] at j'
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7⟩ := j; obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := j'
  intro r m
  obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m
  by_cases s : n < 336
  · exact H _ (List.mem_take_iff_getElem.2 ⟨n, by omega, rfl⟩)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
  have : i < 8 := by omega
  interval_cases i
  · exact out_row h0 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v0, a.v8, j0 ▸ (U 0 (by omega)).1⟩, ⟨_, _, b.v0, b.v8, k0 ▸ (U 0 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h1 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v1, a.v9, j1 ▸ (U 1 (by omega)).1⟩, ⟨_, _, b.v1, b.v9, k1 ▸ (U 1 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h2 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v2, a.v10, j2 ▸ (U 2 (by omega)).1⟩, ⟨_, _, b.v2, b.v10, k2 ▸ (U 2 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h3 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v3, a.v11, j3 ▸ (U 3 (by omega)).1⟩, ⟨_, _, b.v3, b.v11, k3 ▸ (U 3 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h4 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v4, a.v12, j4 ▸ (U 4 (by omega)).1⟩, ⟨_, _, b.v4, b.v12, k4 ▸ (U 4 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h5 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v5, a.v13, j5 ▸ (U 5 (by omega)).1⟩, ⟨_, _, b.v5, b.v13, k5 ▸ (U 5 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h6 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v6, a.v14, j6 ▸ (U 6 (by omega)).1⟩, ⟨_, _, b.v6, b.v14, k6 ▸ (U 6 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact out_row h7 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v7, a.v15, j7 ▸ (U 7 (by omega)).1⟩, ⟨_, _, b.v7, b.v15, k7 ▸ (U 7 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
#print axioms traceL_holds
end Prog
end TowerProofs.SlotPrograms
