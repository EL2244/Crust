import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def viewSays (σ : St) : Stmt ℕ Z := { allSays (fourHd fourSid) σ with count := 2 }

def viewPhases : List (St → List Ac) :=
  opening4 ([0, 1, 2].map (fourDeals fourSid (fourHd fourSid))) ++
  [fun σ => sentBy fourSid 4 0 (.stmt (viewSays σ)) :: each fun a => testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1))] ++
  holding4 (calmSays false) ++ [fun _ => [ar 0 (.part fourSid (.pre 0)), ar 1 (.part fourSid (.pre 0))]]

def usedDeal : Fact ℕ Z → Option (Stmts ℕ Z)
  | .used s _ _ p => if s = fourSid then p.deals.head? else none
  | _ => none

theorem usedDeal_spec {u : Fact ℕ Z} {D : Stmts ℕ Z} (h : usedDeal u = some D) :
    ∃ st r p, u = .used fourSid st r p ∧ p.deals[0]? = some D := by
  cases u <;> simp only [usedDeal, reduceCtorEq] at h
  rename_i s st r p
  split_ifs at h with hs
  subst hs
  refine ⟨st, r, p, rfl, ?_⟩
  cases hp : p.deals <;> simp_all

def twoViewsB (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => (σ.procs[1]?).any fun y =>
    (x.mem.filterMap usedDeal).any fun D => (y.mem.filterMap usedDeal).any fun D' =>
      decide (Ctx.counted Faults.none fourSid 1 D ≠ Ctx.counted Faults.none fourSid 1 D')

theorem pointsTrue_needs_dealAlone : ctxD.Fails (Faults.only .countOwnView) (ctxD.PointsTrue Faults.none) := by
  refine fails_from (ps := viewPhases) (p := twoViewsB) (by decide +kernel) fun σ h hP => ?_
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨D, hD, h⟩ := List.any_eq_true.1 h
  obtain ⟨D', hD', h⟩ := List.any_eq_true.1 h
  obtain ⟨u, hu, eu⟩ := List.mem_filterMap.1 hD
  obtain ⟨v, hv, ev⟩ := List.mem_filterMap.1 hD'
  obtain ⟨st, r, p, rfl, hp⟩ := usedDeal_spec eu
  obtain ⟨st', r', p', rfl, hp'⟩ := usedDeal_spec ev
  exact (hP fourSid).2 (Or.inl ⟨st, st', r, r', p, p', ⟨x, List.mem_of_getElem? hx, hu⟩,
    ⟨y, List.mem_of_getElem? hy, hv⟩, Or.inl ⟨0, D, D', hp, hp', fun e => of_decide_eq_true h (by rw [e])⟩⟩)

end BoxD

end Gyre.Async
