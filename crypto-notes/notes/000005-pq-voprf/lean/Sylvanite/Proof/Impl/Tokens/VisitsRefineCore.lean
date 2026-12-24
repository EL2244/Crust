import Sylvanite.Proof.Impl.Tokens.VisitsFill
import Sylvanite.Proof.Math.Tokens.Bis
/-! One step of a refill, on the client and on its model. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visits
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind Ind
variable {l : Limits} {slack : ℕ} {k : Kind} {ok : accept.Config → Prop} {code : U8}
  {Q : Type} {R : Q → Type} {M : Model Q R} {Leak Dev : Type} {one : Dev}
  {short : Bytes → Comp Q R (Option Bytes)} {mac : Bytes → Bytes → Comp Q R Bytes}

noncomputable def added (k : Kind) (s : Stock) (p : Client.Plan) (got : List Blank) : Stock :=
  ⟨s.version + 1, Client.add (Client.others k.value p s.held) got⟩

/-- The object after a step of the model. -/
noncomputable def landed (b : Busy) (now : U64) (y : Client.Next L Unit Unit Stock) : Seat :=
  ⟨y.1, if ended (rust y.2.2) then none else
    some { b with pos := hollow y.2.1, todo := rust y.2.2, swap := writes y.2.2, asked := now.val }⟩

noncomputable def cut (b : Busy) (now : U64) (y : Client.Next L Unit Unit Stock) : Client.Next L Unit Unit Stock :=
  if Stale b.began now ∧ timed b.drawn (rust y.2.2) then Client.stop y.1 .network else y

end Sylvanite.Tok.Visits
