import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
open Common
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Finset
open Common (Two keeps)
open Common (Layer Nothing onBelow)
open MoulinUnaided.Whole.Parts.Layouts (Cnt serve_calls via_calls)
section
variable {I I' Q Q' Q₀ Z σ τ α α' β γ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool}
  {h : (x : Q) → σ → Prog Q' R' (R x × σ)}

theorem none_bind {p : Prog Q' R' β} {f : β → Prog Q' R' γ} (hp : Law.Calls c p 0) (hf : ∀ b, Law.Calls c (f b) 0) :
    Law.Calls c (p >>= f) 0 := Hop.calls_add (n := 0) (m := 0) hp hf
theorem none_run (L : Layer I R α I' R' α') {A : I → Prog Q R α} (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0)
    (host : ∀ y s, Law.Calls (onBelow c) ((A y).serve L.host s) 0) (last : ∀ a s, Law.Calls (onBelow c) (L.last a s) 0) (i) :
    Law.Calls c (L.run A i) 0 :=
  none_bind (serve_calls (k := 1) (n := 0) (c := onBelow c) (fun
      | .inl _, _ => ⟨by simp, fun _ => trivial⟩
      | .inr z, T => by
        simp only [keeps]
        split
        exacts [trivial, fun _ _ => trivial])
    (none_bind (first i) fun y => none_bind (host y.1 y.2) fun r => last r.1 r.2) _) fun _ => trivial
end

end MoulinUnaided.Whole.KeyStore
