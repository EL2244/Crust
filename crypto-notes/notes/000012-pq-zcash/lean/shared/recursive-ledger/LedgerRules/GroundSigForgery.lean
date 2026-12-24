import LedgerRules.SigWordsCorrect
import LedgerRules.SigWordsLayerComplete
import LedgerRules.SigBytesForgery
/-! What a valid signature under an honest key shows: a 32-byte preimage of the key under another P, a second preimage under an honest address (24 bytes, or the 2 (v - 1) bits read as digits),
    a chain value above the honest opening, or the FORS secrets that its digest selects. For any compression function and any secrets. -/
set_option linter.unusedSimpArgs false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits
open ChainSigSet (kL kh ad pop Pairs)
variable {c : Cf} {k : Dg} {z : Sec}
attribute [local irreducible] sumOk grind
/-- f separates the two inputs of each pair -/
def NoHit (f : List K → α) (l : Pairs) : Prop := ∀ p ∈ l, f p.1 = f p.2 → p.1 = p.2
theorem flat_inj : ∀ {a b : List (L K)}, flat a = flat b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => have h := List.cons.inj h; have g := List.cons.inj h.2; have f := List.cons.inj g.2; congr (congrArg _ (Prod.ext h.1 (Prod.ext g.1 f.1))) (flat_inj f.2)
theorem climb_back {adr leaf} : ∀ ss bs j w, ss.length ≤ bs.length → NoHit (th (kL c) k) (climbP c k adr leaf j w bs ss) →
    (climb (kL c) k adr j w bs ss).drop 2 = (node c k adr leaf (j + ss.length) (bs.drop ss.length)).drop 2 → w.drop 2 = (node c k adr leaf j bs).drop 2
  | [], bs, _, _, _, _, e => by cases bs <;> exact e
  | s :: ss, b :: bs, j, w, l, n, e => by
    have n := List.forall_mem_cons.1 n
    rw [climb, List.length_cons, List.drop_succ_cons, Nat.add_comm ss.length, ← Nat.add_assoc] at e
    have := climb_back ss bs _ _ (by simpa using l) n.2 e
    refine congrArg _ (n.1 ?_); cases b
    · exact (List.cons.inj (flat_inj (a := [th (kL c) k w, s]) this)).1
    · exact (List.cons.inj (List.cons.inj (flat_inj (a := [s, th (kL c) k w]) this)).2).1
theorem climb_len {adr leaf} : ∀ ss bs j w, ss.length ≤ bs.length → w.length = (node c k adr leaf j bs).length →
    (climb (kL c) k adr j w bs ss).length = (node c k adr leaf (j + ss.length) (bs.drop ss.length)).length
  | [], bs, _, _, _, e => by cases bs <;> exact e
  | s :: ss, b :: bs, j, w, l, _ => by
    rw [climb, List.length_cons, List.drop_succ_cons, Nat.add_comm ss.length, ← Nat.add_assoc]; exact climb_len ss bs _ _ (by simpa using l) rfl
theorem run_back {l bs t x} : ∀ a ≤ 3, ∀ u, NoHit (th (kL c) k) (runP c k l bs t x a u) → run (step (kL c) k l bs · · t) a u = cval (step (kL c) k l bs · · t) x 0 → u = cval (step (kL c) k l bs · · t) x a
  | 0, _, _, _, e => e
  | p + 1, h, u, n, e => by
    have n := List.forall_mem_cons.1 n
    have := n.1 ((run_back p (by omega) _ n.2 e).trans (by rcases p with _ | _ | _ | p; rfl; rfl; rfl; omega))
    simp only [stepI, List.cons.injEq] at this
    exact Prod.ext this.2.2.1 (Prod.ext this.2.2.2.1 this.2.2.2.2.1)
open Finset in
theorem sum_digit (y : Dg) : tot y = ∑ i ∈ range 128, digit y i := by
  rw [tot, ChainSigSet.sum_digit (y.a, y.b), ChainSigSet.sum_digit (y.c, y.d), sum_range_add _ 64 64]; rfl
theorem digit_gt {v d y y0} (hv : 65 ≤ v) (l : Low (v - 65 + 1) y) (s : sumOk d y) (h : tot y0 ≤ d) (n : (List.range v).any (fun i => digit y0 i < digit y i) = false) : y = y0 := by
  simp only [sumOk, beq_iff_eq, sum_digit, List.any_eq_false, List.mem_range, decide_eq_true_eq] at s h n
  have le : ∀ i ∈ Finset.range 128, digit y i ≤ digit y0 i := fun i _ => by
    by_cases m : i < v
    · have := n i m; omega
    · rw [digit, (l.digit hv (Nat.le_of_not_lt m)).1, (l.digit hv (Nat.le_of_not_lt m)).2]; exact Nat.zero_le _
  have e := (Finset.sum_eq_sum_iff_of_le le).1 (Nat.le_antisymm (Finset.sum_le_sum le) (by omega))
  have b : ∀ i, bt y.a y.c i = bt y0.a y0.c i ∧ bt y.b y.d i = bt y0.b y0.d i := fun i => by
    by_cases m : i < 128
    · have := e i (by simpa using m); unfold digit at this; revert this
      cases bt y.a y.c i <;> cases bt y.b y.d i <;> cases bt y0.a y0.c i <;> cases bt y0.b y0.d i <;> decide
    · simp [bt, show ¬i < 64 by omega, BitVec.getLsbD_of_ge _ _ (show 64 ≤ i - 64 by omega)]
  have p := bt_ext fun i => (b i).1; have q := bt_ext fun i => (b i).2
  exact D.ext p.1 q.1 p.2 q.2
/-- the last digit hides nothing -/
theorem put_inj {v y y0 s t s0 t0} (l : Low (v - 65) y) (l0 : Low (v - 65) y0) (e : put v s t y = put v s0 t0 y0) : y = y0 := by
  have : ∀ (x x0 : K) (s s0 : Bool), x.toNat < 2 ^ (v - 65) → x0.toNat < 2 ^ (v - 65) → (x ^^^ if s then BitVec.twoPow 64 (v - 65) else 0) = (x0 ^^^ if s0 then BitVec.twoPow 64 (v - 65) else 0) → x = x0 :=
    fun x x0 s s0 a b e => BitVec.eq_of_getLsbD_eq fun i _ => by
      by_cases m : v - 65 = i
      · subst m; exact (Nat.testBit_lt_two_pow a).trans (Nat.testBit_lt_two_pow b).symm
      · have := congrArg (·.getLsbD i) e; cases s <;> cases s0 <;> simpa [m] using this
  simp only [put, D.mk.injEq] at e
  exact D.ext e.1 e.2.1 (this _ _ _ _ l.1 l0.1 e.2.2.1) (this _ _ _ _ l.2 l0.2 e.2.2.2)
theorem walk_back {v d a} (hv : 65 ≤ v ∧ v ≤ 80) (d0 : 0 < d) : ∀ ys bs x x0, (ys.map (·.path.length)).sum = bs.length → walk c k v d ys bs x = some a → a = kh (kL c) k (top c k z (ys.map (·.path.length)) x0) →
    NoHit (th (kL c) k) (walkP c k z v d ys bs x x0).1 → NoHit (fun u => cut v (kh (kL c) k u)) (walkP c k z v d ys bs x x0).2.1 → (walkP c k z v d ys bs x x0).2.2 = false → x.drop 2 = x0.drop 2
  | [], _, _, _, _, e, t, n, _, _ => congrArg _ (n _ (.head _) (congrArg lo ((Option.some.inj e).trans t)))
  | y :: r, B, x, x0, f, e, tp, n, m, q => by
    simp only [walk, walkP, NoHit, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, Option.ite_none_right_eq_some, Bool.or_eq_false_iff, List.map_cons] at f e n m q tp
    obtain ⟨n0, n3, n4, n5⟩ := n
    have f1 := f; rw [List.sum_cons] at f1
    have u := walk_back hv d0 r _ _ _ (by simp; omega) e.2 (by rw [tp, ← top_cons f, List.length_map]) n5 m.2 q.2
    have v1 := List.append_inj (s₁ := flat [_]) (s₂ := flat [_]) (climb_back _ _ _ _ (by omega) n3 (u.trans (by rw [Nat.zero_add]))) rfl
    have v0 := flat_inj ((List.take_append_drop 117 _).symm.trans ((congr (congrArg List.append (List.cons.inj (List.cons.inj (n0 (List.cons.inj (flat_inj v1.1)).1)).2).2) v1.2).trans (List.take_append_drop 117 _)))
    have ln : y.vs.length = (z.w r.length B).length := by simpa [ends, vals] using congrArg List.length v0
    have w : y.vs = vals c k z r.length B (digit (msg c k v d r.length B x y.ctr)) := List.ext_getElem (by simp [vals, ln]) fun i a _ => by
      simp only [vals, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      refine run_back _ (digit3 ..) _ (n4 ((y.vs[i], (z.w r.length B)[i]), i) (by simp [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some])) ?_
      simpa [ends, vals, a, ← ln] using congrArg (·[i]?) v0
    have q1 := q.1; rw [beq_iff_eq.2 w, Bool.true_and] at q1
    have lw : Low (v - 65 + 1) (msg c k v d r.length B x y.ctr) := (put_ok hv.2 (cut_low ..) _ _).1
    cases t : ctr c k v d r.length B x0 with
    | none =>
      have p0 : tot Z = 0 := by decide
      rw [t] at q1; have := digit_gt (y0 := Z) hv.1 lw e.1 (by omega) q1
      have s := e.1; rw [this] at s; simp only [sumOk, p0, beq_iff_eq] at s; omega
    | some t0 =>
      have m1 := m.1; rw [t] at q1 m1
      have g := (grind_ok t).1; simp only [sumOk, Bool.and_eq_true, beq_iff_eq] at g
      exact (List.cons.inj (List.cons.inj (m1 (put_inj (cut_low ..) (cut_low ..) (digit_gt (y0 := msg c k v d r.length B x0 t0) hv.1 lw e.1 (Nat.le_of_eq g.1) q1)))).2).2
theorem trees_back {a ib} : ∀ (l : List (L K × List (L K))) n i fb, l.map (·.2.length) = .replicate n a → n * a ≤ fb.length → NoHit (th (kL c) k) (treesP c k z a ib i fb l) →
    (trees (kL c) k a ((kL c).n 0 ib) i fb l).flatten = (roots c k z a ib n i).flatten → l.map (·.1) = (signF c k z a ib n i fb).map (·.1)
  | [], 0, _, _, _, _, _, _ => rfl
  | t :: l, n + 1, i, fb, s, h, q, e => by
    have q := List.forall_mem_append.1 q
    have s := List.cons.inj s; have s1 : t.2.length = a := s.1; rw [Nat.succ_mul] at h
    have u : node c k (adF c ib i) (leafF c z ib i) (0 + t.2.length) ((fb.take a).drop t.2.length) = node c k (adF c ib i) (leafF c z ib i) a [] := by simp [s1]
    have ln := climb_len (c := c) (k := k) (adr := adF c ib i) (leaf := leafF c z ib i) t.2 (fb.take a) 0 (secI c ib i (fb.take a) t.1) (by simp; omega) rfl
    have e := List.append_inj (s₁ := List.drop 2 _) (s₂ := List.drop 2 _) e (by rw [List.length_drop, List.length_drop, ← u, ← ln]; rfl)
    have := flat_inj (a := [t.1]) (b := [z.f ib i (fb.take a)]) (climb_back _ _ _ _ (by simp; omega) q.1 (e.1.trans (by rw [u])))
    exact List.cons_eq_cons.2 ⟨(List.cons.inj this).1, trees_back l n _ _ s.2 (by simp; omega) q.2 e.2⟩
theorem walk_last {v d a} : ∀ ys bs w, walk c k v d ys bs w = some a → kh (kL c) k (walkI c k v d ys bs w) = a
  | [], _, _, e => Option.some.inj e
  | _ :: r, _, _, e => walk_last r _ _ (Option.ite_none_right_eq_some.1 e).2
/-- g verifies under the key of (p, z): then its last call gives the key under another first block, or one of its calls hits the honest call of the same address (on 24 bytes, or on the bits read as digits),
    or a chain is opened above the honest opening, or g holds the secrets that an honest signature with this digest opens, and the digest has its zero bits -/
theorem forge {S : Set} (o : S.Ok) (d0 : 0 < S.d) {m p g} (h : verify c S (root c (key (kL c) S p) z S) m g) : let k := key (kL c) S p; let u := draw S (digest c k m g.r)
    (g.p ≠ p ∧ kh (kL c) (key (kL c) S g.p) (last c S m g) = root c k z S) ∨
    g.p = p ∧ ((∃ q ∈ (addrPairs c z S m g).1, q.1 ≠ q.2 ∧ th (kL c) k q.1 = th (kL c) k q.2) ∨ (∃ q ∈ (addrPairs c z S m g).2.1, q.1 ≠ q.2 ∧ cut S.v (kh (kL c) k q.1) = cut S.v (kh (kL c) k q.2)) ∨
      (addrPairs c z S m g).2.2 = true ∨ g.fors.map (·.1) = (signF c k z S.a u.1 S.k 0 u.2).map (·.1) ∧ (zb S u.2).all (!·) ∧ (zb S u.2).length = S.z ∧ g.r.d &&& 0xffffffff = 0) := by
  simp only [verify, Sig.shape, Sig.ctrs, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨s2, s3⟩, -⟩, c0, -⟩, z0⟩, e⟩ := h
  by_cases ep : g.p = p; swap; exact .inl ⟨ep, walk_last _ _ _ e⟩
  subst ep
  refine .inr ⟨rfl, or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun n' => or_iff_not_imp_left.2 fun q => ⟨?_, z0, by have := o.fb; simp [zb, draw, ChainSigSet.bitsOf]; omega, c0⟩⟩
  have n : NoHit (th (kL c) (key (kL c) S g.p)) (addrPairs c z S m g).1 := fun p m e => Classical.byContradiction fun u => n ⟨p, m, u, e⟩
  have f := draw_fits (c := c) (k := key (kL c) S g.p) (z := z) o (digest c (key (kL c) S g.p) m g.r)
  simp only [addrPairs, NoHit, List.forall_mem_cons, List.forall_mem_append] at n
  have x := List.cons.inj (flat_inj (walk_back ⟨o.v.1, by have := o.v.2; omega⟩ d0 _ _ _ _ (s3 ▸ (f []).1) e (by rw [s3, (f _).2.2]) n.2.2.2 (fun p m e => Classical.byContradiction fun u => n' ⟨p, m, u, e⟩) (Bool.eq_false_iff.2 q)))
  refine trees_back _ _ _ _ s2 (f []).2.1 n.2.2.1 ?_
  rw [← List.take_append_drop 13 (trees ..), ← List.take_append_drop 13 (roots ..), List.flatten_append, List.flatten_append]
  exact congr (congrArg _ (List.cons.inj (List.cons.inj (n.1 x.1)).2).2) (List.cons.inj (List.cons.inj (n.2.1 (List.cons.inj x.2).1)).2).2
end WordSigSet
#print axioms WordSigSet.forge
