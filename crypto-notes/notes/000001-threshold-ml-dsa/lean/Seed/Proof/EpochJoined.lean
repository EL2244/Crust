import Seed.Proof.EpochReal
import Seed.Proof.EpochSeeded
import Seed.Proof.EpochLateReal
/-! # The bounds of the epoch over the real layers, for hashed seeds and for a view named late -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
variable (w : World)

theorem seededBounds (Φ : Type) [Fintype Φ] [Nonempty Φ] : w.SeededBounds Φ := by
  rintro N B B' L ε η η' γ c ok 𝒜 k ⟨hq, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k' t g
  obtain ⟨inv, S⟩ := seededClaim w Φ
  obtain ⟨S1, S2⟩ := S L ok.restarts ok.keys.limit 𝒜
  obtain ⟨c0, close⟩ := S1 _ hq
  have pass : ∀ {o : w.Call → Bool} {n}, 𝒜.Calls (fun x => (match x with | .play x => some x | _ => none).any o) n →
      (∀ π, o (.phaseSeed π) = false ∧ o (.seed (.processSeed π)) = false) →
      (∀ n i, o (.look (.peek (.seed n i))) = false) → (toDrawn 𝒜).Calls o n :=
    fun h a b => S2 _ _ a b (calls_eq h fun x => by cases x <;> rfl)
  have T : Tallied some (toDrawn 𝒜) k' := by
    refine ⟨c0, pass h1 ?_ ?_, pass h2 ?_ ?_, pass h3 ?_ ?_, pass h4 ?_ ?_, pass h5 ?_ ?_, pass h6 ?_ ?_,
      pass h7 ?_ ?_, pass h8 ?_ ?_, pass h9 ?_ ?_⟩ <;> first | exact fun _ => ⟨rfl, rfl⟩ | exact fun _ _ => rfl
  obtain ⟨-, m, s, r⟩ := claim w N B B' L ε η η' γ c ok _ k' T
  have e1 := abs_le.1 (close true (fun b e _ => b = e.2.2.1) fun _ _ _ _ => Iff.rfl)
  have e2 := abs_le.1 (close true (fun b _ _ => b) fun _ _ _ _ => Iff.rfl)
  have e3 := abs_le.1 (close false (fun b _ _ => b) fun _ _ _ _ => Iff.rfl)
  have e4 := abs_le.1 (close true (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ) fun _ e sd σ => inv e sd σ)
  rw [abs_le] at m s
  exact ⟨T, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
theorem lateBound [Nonempty w.R] : w.LateBound := by
  rintro N B B' L ε η η' γ c ok leaf hl 𝒜 k s ⟨hq, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hs k' t
  obtain ⟨J, J1, J2⟩ := lateJoined w leaf ok.row.1 hl ok.keys.maps 𝒜
  have hN : #w.keys.keys.base.committee ≤ N := (ok.keys.keys (∅, 0, ∅) (Phase.low_const 0)).sizes.2.1
  have pass : ∀ {o : w.Call → Bool} {n}, 𝒜.Calls (fun x => (match x with | .play x => some x | _ => none).any o) n →
      (∀ r u, o (.start r u) = false) → (∀ r j, o (.seed (onGame (.standing r j))) = false) →
      (∀ a, o (.seed (onGame (.corrupt a))) = false ∧ o (.seed (.longTerm a)) = false) → (toEarly 𝒜).Calls o n :=
    fun h a b d => J2 _ _ a b d (calls_eq h fun x => by cases x <;> rfl)
  have T : Tallied some (toEarly 𝒜) k' := by
    refine ⟨(J1 _ _ hq hs).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _), pass h1 ?_ ?_ ?_,
      pass h2 ?_ ?_ ?_, pass h3 ?_ ?_ ?_, pass h4 ?_ ?_ ?_, pass h5 ?_ ?_ ?_, pass h6 ?_ ?_ ?_, pass h7 ?_ ?_ ?_,
      pass h8 ?_ ?_ ?_, pass h9 ?_ ?_ ?_⟩ <;> first | exact fun _ => ⟨rfl, rfl⟩ | exact fun _ _ => rfl
  obtain ⟨-, m, -, r⟩ := claim w N B B' L ε η η' γ c ok _ k' T
  exact ⟨T, J.trans (mul_le_mul_of_nonneg_left (add_le_add m r) (Nat.cast_nonneg _))⟩
end Seed.EpochReal.World
