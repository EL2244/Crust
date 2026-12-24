import Sylvanite.Spec.Claims.PwCalls
import Sylvanite.Proof.Impl.Pw.Verified
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

theorem HardenCall.runs {α} {p : Hon K St SK α} {x : Job η α} (h : HardenCall H p x) : H.Runs x p := by
  cases h with
  | serve S keys c rates tenant msg now t a b e => exact weaken H (serve_spec H _ S · keys c rates tenant msg now t a b e)
  | enrol a pw k w b c d => exact weaken H (enrol_spec H w · a pw k b c d)
  | rekey o w b => exact weaken H (rekey_spec H w · o b)
  | verify a pw r w b c => exact weaken H (verify_spec H w · a pw r b c)
  | enrolled p s r a b => exact weaken H (enrolled_spec H · p s r a b)
  | verified p s r a => exact weaken H (verified_spec H · p s r a)
  | costs a b c =>
    refine HostSpec.Gives.runs H (WP.spec_mono (stretch_new_spec a b c) fun r x => ?_)
    subst x; split <;> simp [*, resV, errV]
  | spend S t r nm now n c a b =>
    refine fun h => WP.spec_bind (spend_spec H S t r nm now n c a b) fun ⟨x, t'⟩ ⟨e, h1, h2, h3⟩ =>
      (WP.spec_ok _).2 ⟨⟨e.map fun q => if c then q else S.view t, ?_, ?_⟩, trivial⟩
    · rcases e with _ | q
      · exact resV_with (f := fun _ => ()) h2 fun _ _ _ c => by cases c
      · exact resV_with (f := fun _ => ()) h2 fun _ _ _ c _ => by cases c; exact (h3 q rfl).1
    · rw [exec_run_bind, h1]; cases e <;> rfl

end Sylvanite.Impl.Pw
