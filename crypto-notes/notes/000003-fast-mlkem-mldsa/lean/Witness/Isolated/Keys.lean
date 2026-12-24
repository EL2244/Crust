import Witness.Isolated.Runs
import Witness.Claims.Uses
/-! # Prepared keys of one byte: faulty functions for the clauses of the statements -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Keys
open NistP.Edge Controls Api Api.Claims

instance {u : Use} {k n i o} [∀ i o, Shown (u.ν.post i o)] : Shown ((u.at k n).post i o) := by dsimp only [Use.at]; infer_instance
instance {u : Use} {k n i} [∀ i, Shown (u.ν.fails i)] : Shown ((u.at k n).fails i) := by dsimp only [Use.at]; infer_instance
instance {u : Use} {k n i} [∀ i, Denied (u.ν.pre i)] : Denied ((u.at k n).pre i) := by dsimp only [Use.at]; infer_instance
instance {l pre i} [∀ i, Denied (pre i)] : Denied ((taking l pre).pre i) := by dsimp only [taking]; infer_instance
instance (priority := 200) {φ : Bytes → Prop} [∀ k, Shown (φ k)] : Shown (∃ k, φ k) := .among [[0], [7], [8]]

abbrev sized (f : String) : Sig := ((showing f).at [] 64).sig

/-- `StandsFor` on the call `toShow c`. -/
abbrev StandsAt (f : String) (c : List Cell) (key : Bytes) : Prop :=
  StandsFor (x86 text) below c key (showing f) on [[sized f, (toShow c).mem, (toShow c).args, (toShow c).ins, whole 1 64]]

theorem not_at {f c key} (h : loses f c key = true) : ¬StandsAt f c key := fun s => by
  simp only [loses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨len, rd⟩, v⟩, h⟩ := h
  rw [StandsAt, len] at s
  obtain ⟨_, _, _, r, g⟩ := s (like_refl _) (valid_ok v rfl) rfl rd
  rcases runs r with r | r <;> simp [r, misses, done_of (μ := (showing f).at key 64) (c := toShow c) g] at h

theorem hides : ¬StandsAt "fastpq_hides" (kept 7) [7] := not_at (by decide +kernel)
theorem balks : ¬StandsAt "fastpq_balks" (kept 7) [7] := not_at (by decide +kernel)
theorem erases : ¬StandsAt "fastpq_erases" (kept 7) [7] := not_at (by decide +kernel)
theorem shows : StandsAt "fastpq_show" (kept 7) [7] := by shown

/-- The key is prepared on the call `toKeep` and then shown. -/
abbrev PreparesAt (f : String) : Prop :=
  Prepares (x86 text) below 1 f 64 1 (fun _ => True) [showing "fastpq_show"] on [[toKeep.mem, whole 0 64, whole 1 1, ([7] : Bytes), showing "fastpq_show",
    sized "fastpq_show", (toShow (m'.read (whole 0 64) 64)).mem, (toShow []).args, (toShow []).ins, whole 1 64]]

theorem not_prepared {f} (h : unprepared f = true) : ¬PreparesAt f := fun s => by
  rw [unprepared, Bool.and_eq_true] at h
  obtain ⟨_, _, _, r, k⟩ := s (valid_ok h.1 trivial)
  rcases runs r with r | r <;> simp only [toKeep] at h r <;> rw [r] at h
  · cases h.2
  · exact not_at h.2 (k (.head _))

theorem lose : ¬PreparesAt "fastpq_lose" := not_prepared (by decide +kernel)
/-- Returns 0 and writes nothing. -/
theorem rejects : ¬PreparesAt "fastpq_rejects" := not_prepared (by decide +kernel)
theorem keep : PreparesAt "fastpq_keep" := by shown

/-- Both keys are the seed. The pair is generated on the call `toPair`, and the private key is then shown. -/
abbrev GeneratesAt (f : String) : Prop :=
  Generates (x86 text) below 1 f 1 64 1 (fun _ => True) (fun _ => False) (fun ξ pk sk => pk = ξ ∧ sk = ξ) [showing "fastpq_show"] on
    [[toPair.mem, whole 0 1, whole 1 64, whole 2 1, ([7] : Bytes), showing "fastpq_show",
      sized "fastpq_show", (toShow (m'.read (whole 1 64) 64)).mem, (toShow []).args, (toShow []).ins, whole 1 64]]

theorem not_paired {f} (h : unpaired f = true) : ¬GeneratesAt f := fun s => by
  rw [unpaired, Bool.and_eq_true] at h
  obtain ⟨_, _, _, r, ⟨-, k⟩ | ⟨ne, _, _, ⟨rfl, rfl⟩, pk, k⟩⟩ := s (valid_ok h.1 trivial)
  · exact k
  rcases runs r with r | r <;> simp only [toPair] at h r <;> rw [r] at h
  · cases h.2
  · exact not_at (by simpa [ne, pk] using h.2) (k (.head _))

theorem gives_up : ¬GeneratesAt "fastpq_gives_up" := not_paired (by decide +kernel)
theorem other_public : ¬GeneratesAt "fastpq_other_public" := not_paired (by decide +kernel)
theorem other_private : ¬GeneratesAt "fastpq_other_private" := not_paired (by decide +kernel)
theorem pair : GeneratesAt "fastpq_pair" := by shown

end PQ.Isolated.Keys
