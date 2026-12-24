import LedgerRules.LiveBorn
import LedgerRules.GameWinReductions
/-! The display of a built plan is the request (game faithful). -/
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {rg : Prop} {all : List (Item W)} {f : W × W × U × U}
theorem align_sub {c : Core W} : ∀ (xs : List (W × Nat × W)) (l : List c.Note), (align l xs).filterMap id <+~ l
  | [], _ => nil_subperm
  | x :: r, l => by
    unfold align; split
    · next m e => exact ((subperm_cons m).2 (align_sub r _)).trans (perm_cons_erase (mem_of_find?_eq_some e)).symm.subperm
    · exact align_sub r l
theorem Built.shows {low ks nk x ck} (hP : P.Ok) {r : PlanRec (core o P Hs low)} (b : Built o P box ks nk x r.req ck r.plan all f rg)
    (own : r.outs.filterMap id <+~ r.plan.outs) : LedgerRules.Shows r (r.plan.q.display o P) :=
  let ⟨a, c, d, e, g, i, j, k, l, m, n, u⟩ := b.disp hP
  ⟨a, c, d, e, g, i, ⟨_, j, b.fee.1⟩, k, l, m, n, (u.map _).filter _,
    let ⟨_, p, s⟩ := own.trans u.symm.subperm; filter_sublist.subperm.trans ⟨_, p.map _, s.map _⟩⟩
theorem plan_outs {low E G} {w : World (core o P Hs low)} (hP : P.Ok) (i : Inv E w G) {r x} (h : w.plan? r = some x)
    (c : x.closed = true) : x.outs.filterMap id <+~ x.plan.outs := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨_, _, _, j, _⟩ := k.join c
  have e : x.outs = b.x.outs := (k.same.2.2.2.2.1 c).trans (map_id'' (fun y => by cases y <;> rfl) _)
  rw [e, (i.born b mb).align]
  exact (align_sub _ _).trans (part_outs hP pt (fun y m => (funded_pk hP i fu y m).2.2) j).symm.subperm
end LedgerRules.ChainCircuits
