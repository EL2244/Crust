import Gyre.Party.Many.Witness.Reach
/-! # Each share on a disk comes from a member or from a newcomer, at each machine -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Common.Threshold
open Gyre.Engine (Setup)
variable {p : Setup} (κ : Fixed) {K : ℕ} (ids : Fin p.N → Seed) (M : Machine) (links : Fin K → Seed) (wide : Bool)

/-- A member made the share, which is then the first of its key, or the machine's call for a newcomer returned it. -/
def Came (e : Entry p M.Held) : Prop := e.root = (M.sharing e.held).name ∨ ∃ (v : Seed) (c : Committee) (old : Sharing) (n : Unread) (held : _) (u σ : Bytes),
  M.receive (identity κ ids e.party (List.ofFn v)) ((Job.reshare old.name e.record n).task c wide (some old)) (place κ ids e.party e.record)
    (List.ofFn (Circuit.nth links e.slot)) held u = .ok (e.held, σ)
variable {κ ids M links wide}
theorem came_answer (g : Table) (x : Move p) (s : State p M.σ M.Held) (hs : ∀ e ∈ s.disk, Came κ ids M links wide e) :
    Leaves (fun r => ∀ e ∈ r.2.disk, Came κ ids M links wide e) (answer κ K ids g M links wide x s) := by
  cases x with
  | hash x => exact hs
  | link j c old =>
    simp only [answer]; split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
    · exact hs
  | join j c job =>
    simp only [answer]
    cases s.slot j (c.purpose (oracles κ g)) with
    | none => exact hs
    | some a =>
      simp only [Option.elim_some]; split
      · refine Leaves.map _ (Leaves.of_forall (fun v => ?_) _)
        generalize M.join _ _ _ _ _ _ = o
        cases o <;> exact hs
      · exact hs
  | deliver n b =>
    simp only [answer]; split
    · exact hs
    cases s.procs[n]? with
    | none => exact hs
    | some x => exact fun e he => (List.mem_append.1 he).elim (hs e) fun he => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; exact .inl rfl
  | approve n ctx m =>
    simp only [answer]; split
    · exact hs
    rcases s.procs[n]? with _ | ⟨j, a, c, _ | ⟨nm, B, w⟩ | _, x⟩
    any_goals exact hs
    simp only [Option.elim_some]
    cases s.stored M.sharing j nm <;> exact hs
  | endorse j r k m =>
    simp only [answer]; split
    · exact hs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
  | receive j c old next b n =>
    simp only [answer]
    cases s.slot j (next.purpose (oracles κ g)) with
    | none => exact hs
    | some a =>
      simp only [Option.elim_some]; split
      swap; · exact hs
      refine Leaves.map _ (Leaves.of_forall (fun v => ?_) _)
      split
      · next y e =>
        exact fun z hz => (List.mem_append.1 hz).elim (hs z) fun hz => List.mem_singleton.1 hz ▸ .inr ⟨v, c, old, n, _, b, y.2, e⟩
      · exact hs
  | erase j name =>
    simp only [answer]
    cases s.stored M.sharing j name <;> exact hs
theorem Reach.came {w : Cast} {H E Ends l s} (h : Reach w wide H E Ends l s) :
    ∀ e ∈ s.disk, Came w.κ w.ids (machine w.O H E Ends w.dec) w.links wide e := by
  induction h with
  | start => nofun
  | move x y _ _ hy ih => exact Party.Witness.leaves_closed (came_answer w.g x _ ih) hy
end Gyre.Party.Many.Witness
