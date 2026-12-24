import Refine.Nunatak.Witness.Reach
import Refine.Nunatak.Witness.Whole
import Refine.Mldsa.Proof.Claim
import Fips204.Main
/-!
# The game on the code can be won

An adversary that plays no move and names one fixed pair of message and signature wins both games with a positive chance, under
any corruption: the pair verifies under the key with ρ = 0 and s = 0. So the bounds of Statement.Game speak of an event that
can happen.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function

/-- The adversary that plays no move and outputs o. -/
def guess (o : Output) : Code.Adversary Output := ⟨Unit, fun _ => pure (0, ()), fun _ => pure o⟩
/-- **The game can be won.** -/
def Wins : Prop := ∃ o, ∀ C mac c pair strong, 0 < world.Pr (Code.game C mac c pair strong (guess o))

/-- Under t = 0, the response 0 with no hint is a signature at the challenge of w₁ = 0. -/
theorem zero_verifies : let A := Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (0 : Rho)))
    ∃ sig : Bytes, sig.length = 3309 ∧
      Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of (0, A) 0).encode [0, 0] sig = some true := by
  intro A
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 seed_zero
  have r : (Fips204.pkDecode Fips204.ml65 (PK.of (0, A) 0).encode).1 = .ofFn (0 : Rho) := by
    simp [Fips204.pkDecode, Fips204.part, PK.encode_form, PK.of]
  obtain ⟨len, back⟩ := Fips204.sigDecode_sigEncode (p := Fips204.ml65) (Mldsa.par_stock .MlDsa65) (ctOf H (muOf (0, A) 0 [0, 0]) 0)
    (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ false)) (take_length _)
    (fun i j => by simp [Fips204.ml65]) (by simp [Fips204.weight, Vector.count_replicate])
  refine ⟨_, len, (Fips204.agrees _ _ _ _ _ T (by decide) (PK.length_encode _) (r ▸ hT) ?_).2 ⟨len, _, _, _, back, ?_⟩⟩
  · rw [back, ball_whole]; exact (congrArg _ (if_pos (whole_zero A))).trans rfl
  · have x := PK.encode_inj (Fips204.encode_toPK (PK.length_encode (PK.of (0, A) 0)) T)
    have z : modq (Fips204.toVec (n := 5) (.replicate _ (.replicate _ (0 : ℤ)))) = 0 := by funext i; simp [modq, Fips204.toVec]
    have h : Fips204.toVec (n := 6) (.replicate _ (.replicate _ false)) = fun _ => false := by funext i; simp [Fips204.toVec]
    rw [Fips204.fixed_accepts, Fips204.pure_eq_true, Fips204.encode_toPK (PK.length_encode _), x.2]
    simp only [Fips204.toSig, z, h]
    refine ⟨⟨by simp [size, centred, modpm], ?_⟩, by simp [weight]⟩
    have w : (fun i => useHint false (((Fips204.toPK (PK.of (0, A) 0).encode T).A.app 0 - scale (sampleInBall (Fips204.real.out
        (ctOf H (muOf (0, A) 0 [0, 0]) 0))) fun i => ((((PK.of (0, A) 0).t1 i).val * 2 ^ 13 : Fq))) i)) = (0 : Vec 6 (ZMod 16)) := by
      have t : (fun i => ((((PK.of (0, A) 0).t1 i).val * 2 ^ 13 : Fq))) = (0 : Vec 6 Fq) := by
        funext i; simp [PK.of, high_form, modpm]
      rw [t, app_zero, scale_zero]
      funext i
      show useHint false (0 - 0) = 0
      decide +kernel
    rw [w]; rfl
theorem wins : Wins := by
  obtain ⟨σ, l, e⟩ := zero_verifies
  refine ⟨⟨.from (unbytes [0, 0]) (by rw [unbytes_length]; scalar_tac), .from (unbytes σ) (by rw [unbytes_length]; scalar_tac)⟩,
    fun C mac c pair strong => ?_⟩
  rw [Code.game, bind_pure_comp]
  refine Reach.pos ⟨0, mem_unif _, 0, zero_key, .inr fun pk h => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [State.find] at f⟩⟩
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk
    (.from (unbytes [0, 0]) (by rw [unbytes_length]; scalar_tac)) (.from (unbytes σ) (by rw [unbytes_length]; scalar_tac)) default).2.2
  rw [eb, hb.2 (by simpa [h, keysOf, image_zero, Mldsa.par] using e)]
  simp

end Refine.Nunatak.Witness
