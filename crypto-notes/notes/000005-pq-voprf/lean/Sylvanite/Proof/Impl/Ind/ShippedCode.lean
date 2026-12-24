import Sylvanite.Proof.Impl.Ind.ShippedBlind
import Sylvanite.Proof.Impl.Ind.ShippedFin
import Sylvanite.Proof.Impl.Ind.ShippedKeys
import Sylvanite.Proof.Impl.Ind.ShippedMisc
import Sylvanite.Proof.Impl.Ind.ShippedRec
import Sylvanite.Proof.Impl.BridgeHolderOps
/-! code/bridge/src/holder.rs plays the game of Proof/Impl/Ind/ShippedModel.lean. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {shows : Bool}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)}

theorem follows (ρ : Serves I g sh S short H) (hM : M.Fixed H) : Follows g shows sh short I S M :=
  have O := Hold.ops I Bridge.once
  follows_of (ρ := ρ) hM fun
    | .step n (.on v x e) => both_on n v x e (match x with
      | .Validate _ => steps_validate O hM _ _
      | .Load _ => steps_load O hM _ _
      | .Blind .. => steps_blind O hM _ _ _ _ _
      | .Finalize .. => steps_finalize O hM _ _ _ _
      | .Cancel _ => steps_cancel O _ _)
    | .step _ (.open _) => both_open O _ _
    | .step _ (.close _) => both_close _ _
    | .step _ (.clock _) => both_clock _ _
    | .step _ .stop => both_stop _
    | .step _ (.collect _) => both_collect _ _
    | .tell .. => both_tell _ _ _
    | .ask (.vouch ..) => both_vouch (vouches (ρ := ρ) hM) _ _
    | .ask (.publish _) => both_publish _
    | .peek _ => both_peek _

end Sylvanite.Ind.Shipped
