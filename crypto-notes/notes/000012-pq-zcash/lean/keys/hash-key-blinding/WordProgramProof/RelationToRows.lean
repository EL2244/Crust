import WordProgramProof.RowRelation
/-! RELATION => ROWS: the device's trace meets the rows of a program that passes the second test. -/
namespace TowerProofs.SlotPrograms
open LedgerRules.ChainCircuits
def ad2 (p q : W) : W := (p.extractLsb' 32 32 + q.extractLsb' 32 32 ++ (p.extractLsb' 0 32 + q.extractLsb' 0 32) : BitVec (32 + 32))
theorem add2' {z p q : W} (h : ∀ o, o = 0 ∨ o = 32 → z.extractLsb' o 32 = p.extractLsb' o 32 + q.extractLsb' o 32) :
    ((z ^^^ q) &&& M1) &&& ((z ^^^ p) &&& M1) = ((z ^^^ p ^^^ q) &&& M1) ^^^ (z ^^^ p ^^^ q).rotateRight 1 := by
  have m : ∀ l < 64, M1.getLsbD l = decide (l % 32 ≠ 31) := by decide
  have c : ∀ o, o = 0 ∨ o = 32 → ∀ l < 32, BitVec.carry l (p.extractLsb' o 32) (q.extractLsb' o 32) false = (z.getLsbD (o + l) ^^ p.getLsbD (o + l) ^^ q.getLsbD (o + l)) := fun o ho l u => by
    have := congrArg (·.getLsbD l) (h o ho)
    simp only [BitVec.getLsbD_add u, BitVec.getLsbD_extractLsb', u, decide_true, Bool.true_and] at this
    rw [this]; generalize BitVec.carry _ _ _ _ = b; revert b; bcs
  refine BitVec.eq_of_getLsbD_eq fun i u => ?_
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, rotr_get _ u, m i u]
  by_cases e : i % 32 = 31
  · have := c ((i + 1) % 64) (by omega) 0 (by omega); rw [Nat.add_zero ((i + 1) % 64), BitVec.carry_zero] at this; rw [← this, decide_eq_false (by omega)]; bcs
  · have a := c (i / 32 * 32) (by omega) (i % 32 + 1) (by omega)
    rw [BitVec.carry_succ, c _ (by omega) _ (by omega), show i / 32 * 32 + (i % 32 + 1) = (i + 1) % 64 by omega] at a
    simp only [BitVec.getLsbD_extractLsb', show i % 32 < 32 by omega, decide_true, Bool.true_and, Bool.atLeastTwo, show i / 32 * 32 + i % 32 = i by omega] at a
    rw [← a, decide_eq_true e]; bcs
theorem ev_congr {x y : ℕ → W} {f : Fm} (h : ∀ t ∈ f.2, x t.1 = y t.1) : f.ev x = f.ev y := by rw [Fm.ev, Fm.ev, List.map_congr_left fun t m => by rw [tv, h t m, ← tv]]
def wd (n : ℕ) : Fm := (0, [(n, 0, BitVec.allOnes 64)])
theorem ev_wd (x n) : (wd n).ev x = x n := by
  simp only [wd, Fm.ev, xor, tv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes]; simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
namespace Prog
variable (P : Prog) (o : ℕ) (k : W4)
/-- row n makes word n -/
def grow (u x : ℕ → W) : ℕ → ℕ → W
  | 0 => x
  | n + 1 => let y := grow u x n; let e := Fm.ev (P.env y u); let l := P.pcs (P.row n); Function.update y n (ad2 (e (P.part 14 l)) (e (P.part 13 l)) ^^^ e ((P.part 15 l).x (wd n)))
/-- THE TRACE on ask = (a0, a1), al, c -/
def trace (a0 a1 al c : W4) : ℕ → W := let tk := ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1
  P.grow (pubR (encW c) (encW (step c al tk))) (fun i => ((ByteBridge.un al tk).l.getD (i - o) 0 ++ (ByteBridge.un a0 a1).l.getD (i - o) 0 : BitVec (32 + 32))) 336
/-- THE SECOND TEST: 336 adder rows in triangular form, 8 output rows, nothing else -/
def full : Bool := let s := ({ P with rows := P.rows.take 336 } : Prog).rndsF 7 0 (P.s0 k) (m0 o)
  ((P.rows.length = 344 ∧ 336 ≤ o ∧ o + 16 ≤ P.NW ∧ P.NP = 8) && (List.range 336).all fun n => let l := P.pcs (P.row n)
    adder l && ((P.part 14 l).2 ++ (P.part 13 l).2 ++ ((P.part 15 l).x (wd n)).2).all fun t => t.1 < n ∨ 336 ≤ t.1) && (P.out o 0 s.v0 s.v8 && P.out o 1 s.v1 s.v9 && P.out o 2 s.v2 s.v10 && P.out o 3 s.v3 s.v11 && P.out o 4 s.v4 s.v12 && P.out o 5 s.v5 s.v13 && P.out o 6 s.v6 s.v14 && P.out o 7 s.v7 s.v15)
variable {P o k}
theorem grow_eq {u x i n} : ∀ m, i < n ∨ n + m ≤ i → P.grow u x (n + m) i = P.grow u x n i
  | 0, _ => rfl
  | m + 1, h => (Function.update_of_ne (show i ≠ n + m by omega) ..).trans (grow_eq m (by omega))
theorem row_of {y u r} (a : adder (P.pcs r) = true) (h : ∀ o, o = 0 ∨ o = 32 → let e := fun f => ((P.part f (P.pcs r)).ev (P.env y u)).extractLsb' o 32; e 15 = e 14 + e 13) :
    P.op 0 (P.env y u) r &&& P.op 1 (P.env y u) r = P.op 2 (P.env y u) r := by
  obtain ⟨s0, s1, s2⟩ := ops (P := P) (y := y) (u := u) _ a
  simp only [pcs, List.map_flatMap, List.map_map, Function.comp_def] at s0 s1 s2
  simp only [op, s0, s1, s2]; exact add2' h
theorem out_row {y u n i f g} (h : P.out n i f g = true) (z : ∀ o, o = 0 ∨ o = 32 → ∃ a b, R (P.env y u) o f a ∧ R (P.env y u) o g b ∧ R (P.env y u) o (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) (a ^^^ b)) {r} (m : P.rows[336 + i]? = some r) :
    P.op 0 (P.env y u) r &&& P.op 1 (P.env y u) r = P.op 2 (P.env y u) r := by
  have h := of_decide_eq_true h
  rw [xO, Option.bind_eq_some_iff] at h; obtain ⟨s, e, h⟩ := h
  simp only [aO, m, Option.bind_some, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, ⟨⟨c, d, k⟩, rfl⟩, h⟩ := h
  refine row_of c fun o ho => ?_
  obtain ⟨a, b, A, B, C⟩ := z o ho
  simp only [← ev_zero h, ← ev_zero d, ← ev_zero k, ((A.xo B).xo C) _ e, ev0]; simp
theorem lane_un (a b : W4) (x : ℕ → W) (j n) (h : ∀ i < 16, (x (n + i)).extractLsb' j 32 = (ByteBridge.un a b).l.getD i 0) : lane x j n = a ∧ lane x j (n + 8) = b := by
  have p : ∀ z, ByteBridge.pk ⟨(ByteBridge.lo z).toBitVec⟩ ⟨(ByteBridge.hi z).toBitVec⟩ = z := fun z => by rw [ByteBridge.lo_eq, ByteBridge.hi_eq]; exact pk_un _
  simp only [lane, Nat.add_assoc, Nat.reduceAdd, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega), ByteBridge.un, ByteBridge.S.l, List.getD_cons_succ, List.getD_cons_zero, p, and_self]
variable (h : P.full o k = true) (a0 a1 al c : W4)
include h
attribute [local irreducible] rndsF out grow in
theorem trace_in : let y := P.trace o k a0 a1 al c; (lane y 0 o = a0 ∧ lane y 0 (o + 8) = a1) ∧ lane y 32 o = al ∧ lane y 32 (o + 8) = ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 := by
  simp only [full, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : ∀ u x i, P.grow u x 336 (o + i) = x (o + i) := fun u x i => (grow_eq (n := 0) 336 (by omega)).trans (by rw [grow])
  refine ⟨lane_un _ _ _ _ _ fun i _ => ?_, lane_un _ _ _ _ _ fun i _ => ?_⟩ <;> rw [trace, e, Nat.add_sub_cancel_left]
  exacts [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
attribute [local irreducible] rndsF ByteBridge.rnds out in
/-- every ask, al, c has words that meet the rows -/
theorem trace_holds : P.Holds (P.trace o k a0 a1 al c) (pubR (encW c) (encW (step c al (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1)))) := by
  obtain ⟨⟨i0, i1⟩, i2, i3⟩ := trace_in h a0 a1 al c
  simp only [full, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true, List.mem_range, List.mem_append] at h
  obtain ⟨n0, n3, n1, n2, t, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ec : step c al _ = c'
  obtain ⟨x0, ey⟩ : ∃ x, P.trace o k a0 a1 al c = P.grow (pubR (encW c) (encW c')) x 336 := ⟨_, by rw [← ec, trace]⟩
  generalize P.trace o k a0 a1 al c = y at *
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
  have a := rnds_ok (.inl rfl) H 7 0 (P.s0 k) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(C _ 0 (by omega)).1, (C _ 1 (by omega)).1, (C _ 2 (by omega)).1, (C _ 3 (by omega)).1, (C _ 4 (by omega)).1, (C _ 5 (by omega)).1, (C _ 6 (by omega)).1, (C _ 7 (by omega)).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have q : ∀ z : UInt64, ByteBridge.lo z = ⟨z.toBitVec.extractLsb' 0 32⟩ ∧ ByteBridge.hi z = ⟨z.toBitVec.extractLsb' 32 32⟩ := fun z => ⟨UInt32.toBitVec_inj.1 (ByteBridge.lo_eq _), UInt32.toBitVec_inj.1 (ByteBridge.hi_eq _)⟩
  have b := rnds_ok (.inr rfl) H 7 0 (P.s0 k) _ (ByteBridge.un c ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 0⟩) _ (by
    simp only [ByteBridge.un, q c.a, q c.b, q c.c, q c.d]
    exact ⟨(C _ 0 (by omega)).2, (C _ 1 (by omega)).2, (C _ 2 (by omega)).2, (C _ 3 (by omega)).2, (C _ 4 (by omega)).2, (C _ 5 (by omega)).2, (C _ 6 (by omega)).2, (C _ 7 (by omega)).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  rw [i0, i1] at a; rw [i2, i3] at b
  have j := congrArg (ByteBridge.un · c') i3; have j' := congrArg (ByteBridge.un · c') ec
  simp only [step] at j'; generalize ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 = tk at b j'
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
#print axioms trace_holds
end Prog
end TowerProofs.SlotPrograms
