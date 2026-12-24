import Refine.Nilas.Laws
import Refine.NilasRoot.Witness.Faces
/-! # Verify of identity keys as a program with no draw, for the bodies of nilas -/
noncomputable section
namespace Refine.NilasRoot.Laws
open Common Fips204 Refine.Nilas Refine.Nilas.Code Refine.Nilas.Laws

/-- Programs that compute FIPS 204 on each table and whose Verify draws nothing give the values of the oracles on which the bodies of
nilas run. One program for both sets, with no draw and at most 36,008 calls of `H`, computes on each table Verify under a listed key
of the set that its length names, and gives the value of these oracles on the table of SHAKE256. -/
theorem tests (domain) : ∃ O : Oracles, O.domain = domain ∧ Runs made O ∧ ∀ Λ,
    (∀ s, ∃ K : Keys, K.Standard real.G Λ (Mldsa.par s) ∧ (∀ k m σ, NoDraw (K.verify k m σ)) ∧ Gives Λ K s O) ∧
    ∃ V : Bytes → Bytes → Bytes → Common.P Prop, ∀ pk m σ, let p := Mldsa.par (setFrom (Code.setOf pk))
      NoDraw (V pk m σ) ∧ (V pk m σ).Calls (fun _ => true) 36008 ∧
      (∀ h, fixed h (V pk m σ) = .pure (Mldsa.Filled p pk ∧ verifyInternal p (xofOf (Λ.long h) real.G) Mldsa.used pk m σ = some true)) ∧
      fixed (shaken Λ) (V pk m σ) = .pure (O.verify (Code.setOf pk) pk m σ = true) := by
  have st (Λ s) := programs_standard real.G Λ (Mldsa.par s)
  have g (Λ s) := gives (real_isReal domain) (st Λ s)
  refine ⟨_, rfl, real_runs domain, fun Λ => ⟨fun s => ⟨_, st Λ s, Code.noDraw_programs _ Λ _, g Λ s⟩,
    fun pk m σ => let p := Mldsa.par (setFrom (Code.setOf pk)); (Mldsa.Filled p pk ∧ ·) <$> (programs real.G Λ p).verify pk m σ,
    fun pk m σ => ⟨_root_.NilasRoot.noDraw_bind (Code.noDraw_programs _ Λ _ pk m σ) fun _ => trivial,
      (Nilas.Programs.calls_verifyP (calls_readLong Λ) _ _ _).map.map.mono (by decide), fun h => ?_, ?_⟩⟩⟩
  · rw [Threshold.Witness.fixed_map, (st Λ _ h).2.2, PMF.pure_map]
  have e : setNo (setFrom (Code.setOf pk)) = Code.setOf pk := by unfold Code.setOf; split <;> rfl
  rw [(g Λ _).2.2, e]
end Refine.NilasRoot.Laws
