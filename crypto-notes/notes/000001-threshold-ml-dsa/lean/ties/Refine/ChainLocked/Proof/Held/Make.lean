import Refine.ChainLocked.Proof.Held.Work
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [Lock] {O : Oracles} {S : Suite} {K : Committee} [X : Ext] {x : held.Scope} {κ : Type} {i : ext.Keys κ} {keys : κ}
  {sign : Bytes → Option Bytes}

omit X in
/-- The certificate that a call of make finds, with the work after it. -/
def formed (S : Suite) (O : Oracles) (C : Scope) (w : Work) (view : ℕ) (order : List ℕ) (k : Bool) : Option Cert × Work :=
  (quorumList (w.g.kind k).plain).elim (if k then w.signed O C view order else w.salted S O C view order) fun l => (some (.list l), w)
omit X in
theorem make_eq {C : Scope} {w : Work} {view order head k} (h : (w.g.kind k).done = none) {r} (e : formed S O C w view order k = r) :
    w.make S O C view order head k = let unseen := r.1.map fun c => (if k then 2 else 0) :: (head ++ c.bytes)
      ⟨r.2.g.set k { r.2.g.kind k with done := r.1, unseen }, r.2.strikes, { r.2.env with out := r.2.env.out ++ unseen.toList }⟩ := by
  subst e
  unfold Work.make formed
  rw [if_neg (by simp [h])]
  cases quorumList (w.g.kind k).plain <;> rfl

theorem make_spec (G : Ground X S O K x i keys sign) (g l e) (view : U64) (head : Slice U8) (order : Slice Usize) (k : Bool)
    (j : Usize) (hj : j.val = k.toNat) (W : WorkGood O (scopeOf K x).s g g l e) (hc : if k then SharesCalm g else RowsCalm g)
    (hv : view.val < 2 ^ 61) (hh : Small head.val) : held.Scope.make i host x g l keys e view head order j ⦃ r =>
      workOf r.1 r.2.1 r.2.2 = (workOf g l e).make S O (scopeOf K x) view.val (nats order.val) (bytesOf head) k ∧
      WorkGood O (scopeOf K x).s g r.1 r.2.1 r.2.2 ∧ (k = false → r.1.shares = g.shares) ⦄ := by
  have U := G.under
  obtain ⟨q, q1, q2, q3⟩ := W.gather.kind k
  have q2 : (workOf g l e).g.kind k = kindOf q := q2
  unfold held.Scope.make
  simp only [at_vec (hj ▸ q1), bind_tc_ok]
  rcases eq : q.done with _ | c
  swap
  · simp only [core.option.Option.is_some, Option.isSome_some, if_true, spec_ok]
    exact ⟨by simp [Work.make, q2, kindOf, eq], W, fun _ => trivial⟩
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  have nK : K.length = (scopeOf K x).s.n := G.good.2
  refine spec_bind (G.keys.list q.plain.deref (by rw [nK]; simpa using q3.1)) fun o ho => ?_
  simp only [deref_val] at ho
  have ql : quorumList ((workOf g l e).g.kind k).plain = o.map bytesOf := by rw [q2, ho]; rfl
  refine spec_bind (Pₘ := fun r : held.Gather × Slice U32 × Node × Option forms.Certificate =>
    formed S O (scopeOf K x) (workOf g l e) view.val (nats order.val) k = (r.2.2.2.map certOf, workOf r.1 r.2.1 r.2.2.1) ∧
    WorkGood O (scopeOf K x).s g r.1 r.2.1 r.2.2.1 ∧ (∀ c ∈ r.2.2.2, CertGood c) ∧ r.1.kinds = g.kinds ∧
      (k = false → r.1.shares = g.shares)) ?_ fun ⟨g1, l1, e1, d⟩ ⟨a1, a2, a3, a4, a5⟩ => ?_
  · rw [formed, ql]
    rcases o with _ | list
    · simp only [held.Scope.opens]
      cases k
      · rw [if_pos (by scalar_tac)]
        refine spec_bind (salted_spec G g l e view order W hc hv) fun ⟨d, g1, l1, e1⟩ ⟨a, b, c, s, t⟩ => ?_
        exact (spec_ok _).2 ⟨a, b, c, t, fun _ => s⟩
      · rw [if_neg (by intro h; rw [h] at hj; cases hj)]
        refine spec_bind (signed_spec G g l e view order W hc) fun ⟨d, g1, l1, e1⟩ ⟨a, b, c, t⟩ => ?_
        exact (spec_ok _).2 ⟨a, b, c, t, fun h => by cases h⟩
    · refine (spec_ok _).2 ⟨rfl, W, ?_, rfl, fun _ => rfl⟩
      rintro _ ⟨⟩
      simpa [CertGood, Small] using quorumList_small q3.1 U.setting.ok.2 ho.symm
  · dsimp only at a1 a2 a3 a4 a5
    simp only [uncurry_apply_pair]
    refine spec_bind (handed_spec G.forms U.wide k j hj head hh d a3) fun u hu => ?_
    refine spec_bind (put_spec e1 u) fun e2 he2 => ?_
    have q1' : g1.kinds.val[j.val]? = some q := by rw [a4, hj]; exact q1
    have lj := (List.getElem?_eq_some_iff.1 q1').1
    have q4 : (g1.kinds.set j { q with done := d }).val[j.val]? = some { q with done := d } := by simp [lj]
    simp only [at_mut q1', at_mut q4, bind_tc_ok, uncurry_apply_pair, spec_ok]
    obtain ⟨b1, b2⟩ := a2.gather.setKind k (v := (g1.kinds.set j { q with done := d }).set j { q with done := d, unseen := u })
      (x := { q with done := d, unseen := u }) (by simp [hj]) ⟨q3.1, a3⟩
    refine ⟨?_, ⟨b2, a2.message, a2.strikes, he2 ▸ a2.node⟩, a5⟩
    have k1 : (gatherOf g1).kind k = kindOf q := by rw [← q2]; simp only [workOf, gatherOf, a4]
    rw [make_eq (by simp [q2, kindOf, eq]) a1]
    simp only [workOf, b1, he2, envOf, k1, kindOf, hu]

end Refine.ChainLocked.Holder
