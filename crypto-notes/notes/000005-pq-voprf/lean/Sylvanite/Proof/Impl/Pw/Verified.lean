import Sylvanite.Spec.Code.Pw.Verified
import Sylvanite.Proof.Impl.Pw.PlayApi
import Sylvanite.Proof.Impl.Pw.Harden
import Sylvanite.Proof.Math.Passwords.Enc
/-! Lemmas for the parties of the entry points of code/pw: `HostSpec.Gives.runs`, `weaken` and `resV_with`. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK κ D α : Type} {I : host.Host η K St SK}
  (H : HostSpec I)
theorem HostSpec.Gives.runs {ρ} {x : Result (Res ρ)} {p : Party K St SK α} {v ok} (h : H.Gives x p v ok) :
    H.Runs (.gives x v ok) p.run := fun t =>
  WP.spec_bind h fun _ ⟨⟨e, h1, h2⟩, h3⟩ => (WP.spec_ok _).2 ⟨⟨e, h1, h2 t⟩, h3⟩

theorem weaken {ρ α} {f : η → Result (Res ρ × η)} {p : Party K St SK α} {v} {ok ok' : ρ → Prop}
    (h : ∀ t, H.Does (f t) t p v ok) (w : ∀ a, ok a → ok' a := by first | exact fun _ h => h | exact fun _ _ => trivial) :
    H.Runs (.does f v ok') p.run := fun t => WP.spec_mono (h t) fun _ x => ⟨x.1, fun a e => w a (x.2 a e)⟩

theorem resV_with {ρ α β} {v : ρ → β} {w : ρ → α} {f : α → β} {r : Res ρ} {e : Except Err α}
    (h : resV v r = some (e.map f)) (hw : ∀ a x, r = .Ok a → e = .ok x → v a = f x → w a = x) : resV w r = some e := by
  rcases r with a | x <;> rcases e with y | y
  · cases h
  · exact congrArg (fun z => some (Except.ok z)) (hw a y rfl rfl (Except.ok.inj (Option.some.inj h)))
  · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2; exact congrArg (Option.map _) h1
  · obtain ⟨z, -, h2⟩ := Option.map_eq_some_iff.1 h; cases h2

end Sylvanite.Impl.Pw
