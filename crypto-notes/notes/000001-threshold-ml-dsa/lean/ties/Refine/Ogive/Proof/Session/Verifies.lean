import Refine.Ogive.Statement.Session
/-! # A signature of a step passes Verify -/
noncomputable section
namespace Refine.Ogive.Sess
open Classical Common
variable {φ : Fns} {c c' : Coordinator} {s : Session} {r b : List Bytes} {σ : Bytes}

/-- Verify accepts σ on the key, message and context. -/
abbrev Passes (c : Coordinator) (s : Session) (σ : Bytes) : Prop :=
  Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.g.pk s.msg σ s.ctx = some (some true)
theorem bind_ok {α β : Type} {x : Step α} {f : α → Step β} {y : β} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem finish_passes {parts showings} (h : s.finish c parts showings = (c', .released (some σ) b)) : Passes c s σ := by
  unfold Session.finish at h
  dsimp only at h
  split at h
  · cases h
  · simpa using (Option.filter_eq_some_iff.1 (Next.released.inj (Prod.mk.inj h).2).1).2
theorem test_not {tails} : s.test φ c tails ≠ .ok (c', .released (some σ) b) := fun h => by
  unfold Session.test at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  split_ifs at h <;> cases h
theorem passed_passes {key start} (h : s.passed φ c r key start = .ok (c', .released (some σ) b)) : Passes c s σ := by
  unfold Session.passed at h
  dsimp only at h
  split_ifs at h
  · cases h
  · obtain ⟨a, -, h⟩ := bind_ok h
    exact finish_passes (Except.ok.inj h)
theorem walk_passes {a : ℕ} : ∀ {l : List ℕ} {s : Session} {u}, Session.walk φ c r a l s u = .ok (c', .released (some σ) b) → Passes c s σ
  | [], _, _, h => (test_not h).elim
  | m :: l, s, u, h => by
    rw [Session.walk] at h
    split_ifs at h
    · exact passed_passes (s := { s with called := m }) h
    · cases h
    · have := walk_passes h
      exact this
theorem _root_.Refine.Ogive.verifies : Verifies := fun φ c s r c' σ b h => by
  unfold Session.step at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  split at h
  · obtain ⟨-, -, h⟩ := bind_ok h
    exact (test_not h).elim
  · split_ifs at h
    · unfold Session.scored at h
      obtain ⟨-, -, h⟩ := bind_ok h
      obtain ⟨-, -, h⟩ := bind_ok h
      split_ifs at h
      · exact (test_not h).elim
      · cases h
    · unfold Session.flagged at h
      obtain ⟨-, -, h⟩ := bind_ok h
      obtain ⟨-, -, h⟩ := bind_ok h
      have := walk_passes h
      split_ifs at this <;> exact this
  · split_ifs at h
    · unfold Session.unsealed at h
      obtain ⟨-, -, h⟩ := bind_ok h
      obtain ⟨a, -, h⟩ := bind_ok h
      exact finish_passes (Except.ok.inj h)
    · unfold Session.answered at h
      obtain ⟨-, -, h⟩ := bind_ok h
      obtain ⟨a, -, h⟩ := bind_ok h
      exact finish_passes (Except.ok.inj h)
end Refine.Ogive.Sess
