import Ml87.Common.MLDSA
import Common.Threshold
-- A copy of `Glaze.Pins.Statement` at the constants of ML-DSA-87.
/-! # Networks that pin a game

A bound on forgery holds as well in a weaker game: one whose win asks that no party is ever asked to sign, whose caps are zero, or that bars a move. The networks here tell such games from the
stated ones. They are played under a key with `t₁ = 0`, for which anyone can sign. -/
noncomputable section
namespace Glaze.Pins
open Common hiding Vec
open Common.Threshold
variable {τ : Types} {O Q α : Type} {RO : O → Type} {R : Q → Type} {S : Scheme τ O RO}

/-- The signature with the response zero. It is valid if `t₁ = 0`. -/
def zeroSigned {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (msg : Bytes) : M Sig := do
  let (ct, _) ← challengeOf hash (← digest hash k msg) 0
  pure ⟨ct, 0, fun _ => false⟩
/-- Sends `x` to party `i` and has it approve the request `r`. If the game served `x`, it ends on the message `M`, and else on the approved one. -/
def probing (i : τ.Id) (x : S.In) (r : τ.Pub → Request τ) (M : τ.Msg) (last : τ.Pub → τ.Msg → Prog O RO α) : Adversary S α := fun a => do
  let y ← call (Q := Move S) (R := Move.Reply) (.step i 1 (.inr x))
  let _ ← call (Q := Move S) (R := Move.Reply) (.step i 0 (.inl (.sign (r a.1))))
  (last a.1 (if y.isSome then M else (r a.1).msg)).via fun z => call (Q := Move S) (R := Move.Reply) (.oracle z)
/-- Makes the calls of a list in turn, and outputs `a`. -/
def making (a : α) : List Q → Prog Q R α
  | [] => pure a
  | x :: l => call (R := R) x >>= fun _ => making a l
/-- The sum of `f` over all protocol messages that honest parties were sent. -/
def asked (f : S.In → ℕ) (w : Log S) : ℕ := (w.events.map fun | .step _ _ (.inr x) _ _ => f x | _ => 0).sum
/-- Each call of the program meets `ok`. -/
def Within (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Within ok (k b) | .ask x k => ok x ∧ ∀ r, Within ok (k r)
/-- No honest party was asked to sign `M` under the holding `h`. -/
def Unasked (w : Log S) (h : Holding τ) (M : τ.Msg) : Prop := ∀ i run r, w.Started i run (.sign r) → r.share = h → r.msg ≠ M
/-- No party was asked to move a key. -/
def Unmoved (w : Log S) : Prop := ∀ i run h new aux, ¬ w.Started i run (.reshare h new aux)

end Glaze.Pins
