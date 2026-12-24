import LedgerRules.SigBytesCorrect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! What a valid signature under an honest key shows: a 32-byte preimage of the key under another P, a second preimage under an honest address, a chain value above the honest opening,
    or the FORS secrets that its digest selects. For any compression function and any secrets. -/
set_option linter.unusedSimpArgs false
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits
variable {c : Cf} {k : Dg} {z : Sec}
attribute [local irreducible] sumOk
def NoHit (c : Cf) (k : Dg) (l : Pairs) : Prop := ∀ p ∈ l, th (kL c) k p.1 = th (kL c) k p.2 → p.1 = p.2
theorem flat_inj : ∀ {a b : List (L K)}, flat a = flat b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => have h := List.cons.inj h; have g := List.cons.inj h.2; congr (congrArg _ (Prod.ext h.1 g.1)) (flat_inj g.2)
theorem climb_back {adr leaf} : ∀ ss bs j x, ss.length ≤ bs.length → NoHit c k (climbP c k adr leaf j x bs ss) →
    lo (climb (kL c) k adr j x bs ss) = lo (node c k adr leaf (j + ss.length) (bs.drop ss.length)) → lo x = lo (node c k adr leaf j bs)
  | [], bs, _, _, _, _, e => by cases bs <;> exact e
  | s :: ss, b :: bs, j, x, l, n, e => by
    have n := List.forall_mem_cons.1 n
    rw [climb_step, List.length_cons, List.drop_succ_cons, Nat.add_comm ss.length, ← Nat.add_assoc] at e
    have := flat_inj (n.1 (climb_back ss bs _ _ (by simpa using l) n.2 e))
    cases b <;> simp at this <;> simp [this]
theorem run_back {l bs t x} : ∀ a ≤ 3, ∀ v, NoHit c k (runP c k l bs t x a v) → run (step (kL c) k l bs · · t) a v = cval (step (kL c) k l bs · · t) x 0 → v = cval (step (kL c) k l bs · · t) x a
  | 0, _, _, _, e => e
  | p + 1, h, v, n, e => by
    have n := List.forall_mem_cons.1 n
    have := n.1 ((run_back p (by omega) _ n.2 e).trans (by rcases p with _ | _ | _ | p; rfl; rfl; rfl; omega))
    simp only [stepI, List.cons.injEq] at this
    exact Prod.ext this.2.2.1 this.2.2.2.1
open Finset in
theorem sum_digit (y : L K) : pop y.1 + 2 * pop y.2 = ∑ i ∈ range 64, digit y i := by
  have : ∀ n x, fsum 1 n x = ∑ i ∈ range n, (Nat.testBit x i).toNat := fun n => by
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro x; rw [fsum, sum_range_succ', ih, Nat.add_comm]; simp only [Nat.testBit_succ, Nat.pow_one, Nat.testBit_zero]
      congr 1; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e]
  simp only [pop, this, digit, sum_add_distrib, mul_sum]; rfl
theorem digit_gt {d y y0} (s : sumOk d y) (h : pop y0.1 + 2 * pop y0.2 ≤ d) (n : (List.range 64).any (fun i => digit y0 i < digit y i) = false) : y = y0 := by
  simp only [sumOk, beq_iff_eq, sum_digit, List.any_eq_false, List.mem_range, decide_eq_true_eq] at s h n
  have le : ∀ i ∈ Finset.range 64, digit y i ≤ digit y0 i := fun i m => by have := n i (by simpa using m); omega
  have e := (Finset.sum_eq_sum_iff_of_le le).1 (Nat.le_antisymm (Finset.sum_le_sum le) (by omega))
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i m => ?_) (BitVec.eq_of_getLsbD_eq fun i m => ?_) <;>
  · have := e i (by simpa using m); unfold digit at this; revert this
    cases y.1.getLsbD i <;> cases y.2.getLsbD i <;> cases y0.1.getLsbD i <;> cases y0.2.getLsbD i <;> decide
theorem walk_back {d v} (d0 : 0 < d) : ∀ ys bs x x0, (ys.map (·.path.length)).sum = bs.length → walk c k d ys bs x = some v → lo v = lo (top c k z (ys.map (·.path.length)) x0) →
    NoHit c k (walkP c k z d ys bs x x0).1 → (walkP c k z d ys bs x x0).2 = false → lo x = lo x0
  | [], _, _, _, _, e, t, _, _ => Option.some.inj e ▸ t
  | y :: r, B, x, x0, f, e, tp, n, q => by
    simp only [walk, walkP, NoHit, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, Option.ite_none_right_eq_some, Bool.or_eq_false_iff, List.map_cons] at f e n q tp
    obtain ⟨n1, n0, n2, n3, n4, n5⟩ := n
    have f1 := f; rw [List.sum_cons] at f1
    have u := walk_back d0 r _ _ _ (by simp; omega) e.2 (by rw [tp, ← top_cons f, List.length_map]) n5 q.2
    have v1 := List.cons.inj (flat_inj (List.cons.inj (List.cons.inj (n2 (climb_back _ _ _ _ (by omega) n3 (u.trans (by rw [Nat.zero_add]))))).2).2)
    have v := (List.take_append_drop 59 _).symm.trans ((congr (congrArg List.append (flat_inj (List.cons.inj (List.cons.inj (n0 v1.1)).2).2)) v1.2).trans (List.take_append_drop 59 _))
    have ln : y.vs.length = (z.w r.length B).length := by simpa [ends, vals] using congrArg List.length v
    have w : y.vs = vals c k z r.length B (digit (msg (kL c) k r.length B x y.ctr)) := List.ext_getElem (by simp [vals, ln]) fun i a _ => by
      simp only [vals, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      refine run_back _ (digit3 ..) _ (n4 ((y.vs[i], (z.w r.length B)[i]), i) (by simp [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some])) ?_
      simpa [ends, vals, a, ← ln] using congrArg (·[i]?) v
    have q1 := q.1; rw [beq_iff_eq.2 w, Bool.true_and] at q1
    cases t : ctr c k d r.length B x0 with
    | none =>
      have p0 : pop 0 = 0 := by decide
      rw [t] at q1; have := digit_gt (y0 := (0, 0)) e.1 (by simp only [p0]; omega) q1
      have s := e.1; rw [this] at s; simp only [sumOk, p0, beq_iff_eq] at s; omega
    | some t0 =>
      rw [t] at q1 n1
      have g := grind_ok _ _ t; simp only [sumOk, Bool.and_eq_true, beq_iff_eq] at g
      have := n1 (digit_gt (y0 := msg (kL c) k r.length B x0 t0) e.1 (Nat.le_of_eq g.1) q1)
      simp only [msgI, List.cons.injEq] at this
      exact Prod.ext this.2.2.1 this.2.2.2.1
theorem trees_back {a ib} : ∀ (l : List (L K × List (L K))) n i fb, l.map (·.2.length) = .replicate n a → n * a ≤ fb.length → NoHit c k (treesP c k z a ib i fb l) →
    trees (kL c) k a ((kL c).n 0 ib) i fb l = roots c k z a ib n i → l.map (·.1) = (signF c k z a ib n i fb).map (·.1)
  | [], 0, _, _, _, _, _, _ => rfl
  | t :: l, n + 1, i, fb, s, h, q, e => by
    simp only [treesP, NoHit, List.forall_mem_cons, List.forall_mem_append] at q
    have s := List.cons.inj s; have e := List.cons.inj e; have s1 : t.2.length = a := s.1; rw [Nat.succ_mul] at h
    have := q.1 (climb_back _ _ _ _ (by simp; omega) q.2.1 (e.1.trans (by simp [s1])))
    simp only [secI, List.cons.injEq] at this
    exact List.cons_eq_cons.2 ⟨Prod.ext this.2.2.1 this.2.2.2.1, trees_back l n _ _ s.2 (by simp; omega) q.2.2 e.2⟩
theorem climb_last {adr} : ∀ ss bs j w, climb (kL c) k adr j (kh (kL c) k w) bs ss = kh (kL c) k (climbI c k adr j w bs ss)
  | [], bs, _, _ => by cases bs <;> rfl
  | _ :: _, [], _, _ => rfl
  | s :: ss, b :: bs, j, w => by rw [climb_step, climb_last ss]; rfl
theorem walk_last {d v} : ∀ ys bs w, walk c k d ys bs (kh (kL c) k w) = some v → kh (kL c) k (walkI c k ys bs w) = v
  | [], _, _, e => Option.some.inj e
  | y :: r, bs, w, e => by
    simp only [walk, Option.ite_none_right_eq_some, up, climb_last] at e
    exact walk_last r _ _ e.2
/-- g verifies under the key of (p, z): then its last call gives the key under another first block, or one of its calls hits the honest call of the same address,
    or a chain is opened above the honest opening, or g holds the secrets that an honest signature with this digest opens -/
theorem forge {S : Set} (o : S.Ok) (d0 : 0 < S.d) {ak m p g} (a : ak = root c (key (kL c) S p) z S) (h : verify c S ak m g) :
    (g.p ≠ p ∧ kh (kL c) (key (kL c) S g.p) (last c S ak m g) = ak) ∨
    g.p = p ∧ ((∃ q ∈ (addrPairs c z S ak m g).1, q.1 ≠ q.2 ∧ th (kL c) (key (kL c) S p) q.1 = th (kL c) (key (kL c) S p) q.2) ∨ (addrPairs c z S ak m g).2 = true ∨
      let u := draw S (digest (kL c) (key (kL c) S p) ak m g.r); g.fors.map (·.1) = (signF c (key (kL c) S p) z S.a u.1 S.k 0 u.2).map (·.1)) := by
  simp only [verify, Sig.shape, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨s2, s3⟩, -⟩, e⟩ := h
  by_cases ep : g.p = p; swap; exact .inl ⟨ep, walk_last _ _ _ e⟩
  subst ep
  refine .inr ⟨rfl, or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun q => ?_⟩
  have n : NoHit c (key (kL c) S g.p) (addrPairs c z S ak m g).1 := fun p m e => Classical.byContradiction fun u => n ⟨p, m, u, e⟩
  have f := draw_fits (c := c) (k := key (kL c) S g.p) (z := z) o (digest (kL c) (key (kL c) S g.p) ak m g.r)
  simp only [addrPairs, NoHit, List.forall_mem_cons, List.forall_mem_append] at n
  have x := walk_back d0 _ _ _ _ (s3 ▸ (f Z).1) e (by rw [s3, (f _).2.2, ← a]) n.2.2 (Bool.eq_false_iff.2 q)
  exact trees_back _ _ _ _ s2 (f Z).2.1 n.2.1 (flat_inj (List.cons.inj (List.cons.inj (n.1 x)).2).2)
/-- both inputs of a pair carry one address -/
theorem target_adr {S : Set} {ak m g} : ∀ p ∈ (addrPairs c z S ak m g).1, p.1.take 2 = p.2.take 2 := by
  have a : ∀ k adr leaf ss bs j x, ∀ p ∈ climbP c k adr leaf j x bs ss, p.1.take 2 = p.2.take 2 := fun k adr leaf ss => by
    induction ss with
    | nil => intro bs; cases bs <;> exact fun _ _ => nofun
    | cons s ss ih => intro bs; cases bs; exact fun _ _ => nofun; exact fun _ _ => List.forall_mem_cons.2 ⟨rfl, ih _ _ _⟩
  have r : ∀ k l bs t x n v, ∀ p ∈ runP c k l bs t x n v, p.1.take 2 = p.2.take 2 := fun k l bs t x n => by
    induction n with
    | zero => exact fun _ => nofun
    | succ n ih => exact fun _ => List.forall_mem_cons.2 ⟨rfl, ih _⟩
  have t : ∀ k n ib l i fb, ∀ p ∈ treesP c k z n ib i fb l, p.1.take 2 = p.2.take 2 := fun k n ib l => by
    induction l with
    | nil => exact fun _ _ => nofun
    | cons u l ih => exact fun _ _ => List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨a _ _ _ _ _ _ _, ih _ _⟩⟩
  have w : ∀ k d l bs x y, ∀ p ∈ (walkP c k z d l bs x y).1, p.1.take 2 = p.2.take 2 := fun k d l => by
    induction l with
    | nil => exact fun _ _ _ => nofun
    | cons u l ih => exact fun _ _ _ => List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨a _ _ _ _ _ _ _,
        List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun _ _ => r _ _ _ _ _ _ _, ih _ _ _⟩⟩⟩⟩⟩
  exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨t _ _ _ _ _ _, w _ _ _ _ _ _⟩⟩
end ChainSigSet
#print axioms ChainSigSet.forge
#print axioms ChainSigSet.target_adr
