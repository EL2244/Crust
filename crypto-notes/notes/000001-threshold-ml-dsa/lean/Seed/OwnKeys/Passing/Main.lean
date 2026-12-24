import Seed.OwnKeys.Passing.Statement
import Seed.OwnKeys.Proof.Read
/-! # One verdict, with the key in the collision: top theorem -/
noncomputable section
namespace Seed.OwnKeys.Passing
open Classical
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W) (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb)
/-- The releases of g that pass. -/
def kept (g : Fin N → Option W) (j : Fin N) : Option W := (g j).bind fun r => if Passes k H tb j r then some r else none
theorem key_kept (b : Sealed N V W L C) (g : Fin N → Option W) : keyFrom k H tb b (kept k H tb g) = keyFrom k H tb b g := by
  funext j
  unfold keyFrom kept
  cases g j with
  | none => rfl
  | some r => by_cases h : Passes k H tb j r <;> simp [h]
theorem mem_kept {g : Fin N → Option W} {j : Fin N} {r : W} (h : r ∈ kept k H tb g j) : r ∈ g j ∧ Passes k H tb j r := by
  obtain ⟨r', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h2 with hp
  obtain rfl := Option.some.inj h2
  exact ⟨h1, hp⟩
theorem one_verdict_passing : OneVerdictPassing x k H tb l := by
  intro hf b g g' h h'
  have := oneVerdict x k H tb l hf b (kept k H tb g) (kept k H tb g')
  simp only [read, TagMet, Misses, key_kept] at this
  refine (this h h').imp_right (.imp_right (.imp_right ?_))
  rintro ⟨j, r, hr, r', hr', e, -⟩
  exact ⟨j, r, (mem_kept k H tb hr).1, r', (mem_kept k H tb hr').1, e, (mem_kept k H tb hr).2, (mem_kept k H tb hr').2⟩
end Seed.OwnKeys.Passing
