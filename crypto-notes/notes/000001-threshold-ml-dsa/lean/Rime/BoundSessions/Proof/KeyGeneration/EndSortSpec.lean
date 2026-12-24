import Common.Hops.Statement.LastCall
import Rime.BoundSessions.Proof.KeyGeneration.EndSpec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (width)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Γ : Type} [AddCommGroup Γ]
abbrev Aside (T : Signer G) : Empty ⊕ Ora T ⊕ Cell G → Type := Two Nothing (Below T)
structure Agree (enc : (x : Call T) → x.Reply → Γ) (enc' : (y : Dealt.Call T) → y.Reply → Γ) (low : (z : _) → Aside T z → Γ) : Prop where
  s : ∀ x r, enc (.ora (.s x)) r = enc' (.s x) r
  f : ∀ y r, enc (.ora (.f y)) r = enc' (.f y) r
  rho : ∀ V c cs ds r, enc (.ora (.h (.rho V c))) r = low (.inr (.inr (.toss cs ds))) r
  image : ∀ V j x d, ∃ b, ∀ y, enc (.ora (.h (.image V j x))) (d, y) = b + low (.inr (.inr (.pad V j d))) y
def Sorts : Prop := ∀ G (T : Signer G) C' ld (Γ : Type) [AddCommGroup Γ] (enc : (x : Call T) → x.Reply → Γ) enc' low,
  Agree enc enc' low → Hop.Sorted Call.isOra Dealt.Call.isOra enc enc' low (readsOf C' ld) (width G)
end Rime.BoundSessions.Keygen
