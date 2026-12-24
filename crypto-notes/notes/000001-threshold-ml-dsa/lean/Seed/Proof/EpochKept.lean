import Seed.Statement.Epoch
/-! # The tails that a listed process keeps -/
noncomputable section
namespace Seed.Epoch.Frame
open Classical Seed.Keys Seed.Phase
variable {S U V P Pr K G Col Y R K' G' Col' I Root C : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} {z : w.seed.Draws Y}
  {s : w.seed.State} {r : w.seed.τ.Run} {j : Zp}

theorem kept_some {y} (h : kept z s r j = some y) : ∃ π, w.seed.attempt π = r.1 ∧ w.seed.point π = j ∧
    (s.mem π).joins = r.2 ∧ Session.carry w.seed.plan (w.seed.env z π) (s.mem π) = some y := by
  obtain ⟨π, -, e⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at e with c
  exact ⟨π, c.1, c.2.1, c.2.2, e⟩
theorem kept_at {π} (h : r.2 j = some (w.seed.keys π)) (h1 : w.seed.attempt π = r.1) (h2 : w.seed.point π = j)
    (h3 : (s.mem π).joins = r.2) : kept z s r j = Session.carry w.seed.plan (w.seed.env z π) (s.mem π) := by
  rw [kept, h]
  exact if_pos ⟨h1, h2, h3⟩
end Seed.Epoch.Frame
