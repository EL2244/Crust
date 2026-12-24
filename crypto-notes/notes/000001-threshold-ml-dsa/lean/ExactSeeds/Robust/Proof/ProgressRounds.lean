import ExactSeeds.Robust.Proof.ProgressRoundsRelease
import ExactSeeds.Robust.Proof.ProgressRoundsReveal
/-! Progress: the rounds of a run or an audit end with a fair fate. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
theorem rounds_spec {left : ℕ} (A : J.At m u o h w)
    (fuel : (if u.au then Y.G.levels #J.r.O .audit + 3 else Y.G.levels #J.r.O .one + 17) < left + u.round) {y : Option (Fate × Y.G.Blame)}
    (run : Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left m u o h) w (y, m', v) w') :
    Apart univ w w' ∧ m'.reqs = m.reqs ∧ Rest m' w' ∧ (∀ z ∈ y, z.2.named ∪ z.2.late ⊆ Y.X.C ∧ Stands J.r (J.b, 0) z.2 w' z.1) ∧
      (y = none → if u.au then (J.b, 0) ∈ w'.L.passed else J.Shut m' v w') := by
  suffices k : ∀ left m u o h w (z : Round.Out Y), J.At m u o h w →
      (if u.au then Y.G.levels #J.r.O .audit + 3 else Y.G.levels #J.r.O .one + 17) < left + u.round →
      Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left m u o h) w z w' → Round.Ends J m u.au w z w' from k _ _ _ _ _ _ _ A fuel run
  intro left
  induction left with
  | zero =>
    intro m u o h w z A fuel _
    have := A.course.round_le A.named A.goes
    omega
  | succ left ih =>
    intro m u o h w z A fuel run
    have ih' {v o' h' w₁} (A' : J.At (m.note u o) v o' h' w₁) (a : v.au = u.au) (r : v.round = u.round + 1) :=
      a ▸ ih (m.note u o) v o' h' w₁ z A' (by rw [a, r]; omega)
    change Round.Ends J (m.note u o) u.au w z w'
    by_cases r : u.Reveals Y.X.t
    · rw [Round.rounds_reveal (pk := Y.X.pk) r] at run
      exact Round.reveal_ends A r ih' run
    by_cases s : ∃ a, u.step Y.X.t = .release a
    · obtain ⟨a, s⟩ := s
      rw [Round.rounds_release (pk := Y.X.pk) r s] at run
      obtain ⟨y, r₁, rfl⟩ := runs_map.1 run
      exact Round.release_ends A r s r₁
    · rw [Round.rounds_send (pk := Y.X.pk) r fun a e => s ⟨a, e⟩] at run
      exact Round.send_ends A r (fun a e => s ⟨a, e⟩) ih' run
end ExactSeeds.Robust.Proof.Progress
