import MoulinMajority.Adaptive.Proof.SaneKept
/-! # The invariants of the game with falls, at its hosts -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β : Type} {F D C : Finset (Party G)} {j : Party G}

section
variable (g : Oracles) (x : Act G)
/-- What a property of the results of a simulator gives for its host. -/
theorem Sure.boxed {f : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)} {z : SimStand G}
    {p : x.Reply × Stand G × Notes G → Prop} (h : Sure p (f x (z.1, z.2.1))) : ∀ r ∈ (boxed g f x z).support, p (r.1, r.2.1, r.2.2.1) := by
  let _ := Bad.of (G := G) ∅
  intro r hr
  rw [MoulinMajority.Adaptive.boxed, PMF.support_map] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact h.onBox g _ y hy
theorem Sure.real {z : Stand G × Unit} {p : x.Reply × Stand G → Prop} (h : Sure p (Stand.answer x z.1)) :
    ∀ r ∈ (realHost g x z).support, p (r.1, r.2.1) := by
  let _ := Bad.of (G := G) ∅
  intro r hr
  rw [realHost, PMF.support_map] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact h.fixed g y hy
theorem realHost_sane (fit : G.Fit) {z : Stand G × Unit} (h : z.1.Sane) : ∀ r ∈ (realHost g x z).support, r.2.1.Sane := by
  refine Sure.real g x (p := fun y => y.2.Sane) ?_
  cases x with
  | move x => exact (z.1.move_steps _ _ x).mono fun _ s => h.step fit s
  | fall j =>
    refine .pure ?_
    split_ifs with may
    exacts [h.without may, h]
theorem late_sane (fit : G.Fit) {z : SimStand G} (h : z.1.Sane) : ∀ r ∈ (boxed g (Sim.late C) x z).support, r.2.1.Sane := by
  refine Sure.boxed g x (p := fun y => y.2.1.Sane) ?_
  cases x with
  | move x => exact ((z.1.move_steps _ _ x).run _).map fun _ s => h.step fit s
  | fall j =>
    refine .pure ?_
    split_ifs with may
    exacts [h.without may, h]
theorem simHost_tidy {z : SimStand G} (h : z.1.Tidy) : ∀ r ∈ (simHost g C x z).support, r.2.1.Tidy := by
  refine Sure.boxed g x (p := fun y => y.2.1.Tidy) ?_
  cases x with
  | move x => exact ((z.1.move_steps _ _ x).run _).map fun _ s => h.step s
  | fall j =>
    refine .pure ?_
    split_ifs with may hj
    · exact h.without may
    · obtain ⟨t, e⟩ := Stand.Tidy.patches (D := z.1.fallen ∪ C) (j := j) (List.range z.1.w.committed.length) (z.1, z.2.1) h
      exact t.without (by rw [Stand.May, Stand.fallen, e]; exact may)
    · exact h
end

end MoulinMajority.Adaptive
