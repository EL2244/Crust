import Refine.Rime.Proof.Standard
import Refine.Rime.Witness.Forges
import Fips204.Proof.RoundTrips
/-! # The win at Verify of FIPS 204 can hold -/
noncomputable section
namespace Rime.Tie.Witness.Standard
open Classical Function Rime.Encoding Fips204 Refine.Mldsa Rime.Tie.Witness.Forges
open Common hiding fixed
attribute [local instance] mode
/-- At toy functions, where each identity signature verifies, and on streams of zeros, Verify at the least bounds of Appendix C
accepts a signature under recovery data that pass Check, and both wins hold. The claim is on one table and gives no chance. -/
def Holds : Prop := ∃ (φ : Fns), ∃ ρ ∈ served, ∃ (κ : Caps ρ.n) (O : Oracles φ κ), ∃ k f s,
  ∀ weak, Tie.Standard.Forged Fips204.Bound.least O k True weak f s
def flat0 : Oracles fns caps := ⟨fun _ _ => 0, fun _ _ => 0⟩
def X0 : Xof := ⟨fun _ _ => 0, fun _ _ => 0⟩
def sig0 : Bytes := sigEncode ml65 (List.replicate 48 0) (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ false))
theorem accepts0 (pk M : Bytes) (l : pk.length = 1952) : verifyInternal ml65 X0 .least pk M sig0 = some true := by
  have r (y) : rejNTTPoly X0 .least y = rejNTTPoly X0 .least [] := rfl
  have a (y) : (Fips204.expandA ml65 X0 .least y).isSome := by simp only [Fips204.expandA, r]; decide +kernel
  have c (y) : (Fips204.sampleInBall ml65 X0 .least y).isSome := by
    show (Fips204.sampleInBall ml65 X0 .least []).isSome; decide +kernel
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (a (pkDecode ml65 pk).1)
  obtain ⟨n, d⟩ := sigDecode_sigEncode (p := ml65) (.inr (.inl rfl)) (List.replicate 48 0) (.replicate _ (.replicate _ 0))
    (.replicate _ (.replicate _ false)) (by decide) (fun i j => by simp) (by decide +kernel)
  refine (Fips204.agrees X0 .least pk M sig0 B (by decide) l hB (c _)).2 ⟨n, _, _, _, d, ?_⟩
  rw [still_law X0.out () _ (by simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)]
  refine congrArg PMF.pure (eq_true ?_)
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call, toSig]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [size, centred, Common.modq, toVec]
  · show _ = take 48 (X0.out []); decide +kernel
  · simp [Common.weight, toVec]
theorem holds : Holds := by
  refine ⟨fns, row, List.mem_append_left _ (.head _), caps, flat0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨record, [], [], sig0⟩,
    ⟨0, fun _ => none, some desc, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, fun weak => ?_⟩
  have c := run_check flat0 () desc record isRecord
  rw [if_pos fun j => show Certified flat0 desc record j from rfl] at c
  refine ⟨desc, rfl, _, c, ?_, ?_, le_rfl, ⟨(0 : Fin 2), by decide, .inl trivial, le_rfl⟩, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  · rw [Fips204.verify, if_neg (by decide)]; exact congrArg (some <$> ·) (accepts0 _ _ (PK.length_encode _))
  · cases weak
    · rintro _ _ ⟨_, _, _, ⟨_, _, h⟩, _⟩; cases h
    · intro _ _ _ h; cases h
end Rime.Tie.Witness.Standard
