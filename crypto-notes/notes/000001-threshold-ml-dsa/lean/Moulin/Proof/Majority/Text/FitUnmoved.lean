import MoulinUnaided.Proof.Join.Top
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Join

theorem enter_batch {G : Setup} (rid) (s : State G) (e e' : Entered G) (h1 : e.t = e'.t) (h0 : e.t.to = none)
    (h2 : e.told = e'.told) (h3 : ∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j) : enter rid e s = enter rid e' s := by
  refine (enter_honest rid s e { e' with given := e.given, wide := e.wide } h1 h2 (fun j hj => ⟨h3 j hj, rfl⟩) fun _ => rfl).trans ?_
  rw [h1] at h0
  obtain ⟨⟨_ | _ | _⟩, told, sh, gv, wd⟩ := e'
  · cases h0
  · rfl
  · cases h0
end MoulinUnaided.Layout
