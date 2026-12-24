import Refine.MoulinBlock.Statement.Programs
import Refine.MoulinBlock.Statement.Narrow
import MoulinUnaided.Statement.Outputs
/-! # Key generation and resharing in the model with blocks

Refine.MoulinUnaided ties the placements and programs of key generation and resharing to MoulinUnaided.Layout, which has room for 176
ciphertexts and 192 pairs. Block.Joined words these two kinds again, with room for 656 and 728. The claim says that
both texts give one layout and one program, so the claims on the code in Refine.MoulinUnaided speak of these sessions too. -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Common _root_.Moulin Function
open _root_.Block.Joined (Params Job layout keyingOf dealtOf)
open _root_.Block.Joined.Layout (Kind placing kindOf)
open _root_.MoulinBlock.Engine (Form Cell Rounds Results Layout Setup)

/-- The same form, with the factor 0 on all further slots. -/
def formUp (f : Engine.Form) : Form := (extend upVar f.1 0, f.2)
def cellsDown (cells : Fin 728 → Cell → Fp) (p : Fin 192) : Cell → Fp := cells (upPair p)
def holderDown : Holder → MoulinUnaided.Holder | .party σ least => .party (σ ∘ upVar) least | .coordinator => .coordinator
def kindDown : Kind → _root_.MoulinUnaided.Layout.Kind | .keygen => .keygen | _ => .reshare

variable {G : Setup} (End : Results → Engine.Results → Prop)
/-- Both programs open the same forms round by round, refuse the same replies, and end in outputs that meet End. -/
def Same : Rounds G (Option Results) → Engine.Rounds G (Option Engine.Results) → Prop
  | .done x, .done x' => Option.Rel End x x'
  | .step a b v next, .step a' b' v' next' => a = a' ∧ b = b' ∧ v = v'.map formUp ∧ ∀ h, Same (next h) (next' h)
  | _, _ => False
/-- The layouts are alike, and they run the same program under all public signs. -/
structure Shrinks (L : Layout G) (L' : Engine.Layout G) : Prop extends Alike L L' where
  run : ∀ cells g y, Same End (L.run cells g y) (L'.run (cellsDown cells) g)
/-- Both games hand the scheme the same shares and the same dealt points, at each holder. -/
def Hands (k : Kind) (o : Results) (o' : Engine.Results) : Prop :=
  ∀ [Params] Z C R (t : Job Z C R) Z' C' R' (t' : _root_.MoulinUnaided.Joined.Job Z' C' R') h, kindOf t = k →
    _root_.MoulinUnaided.Layout.kindOf t' = kindDown k →
    keyingOf h.least t (told o) (kept h o) =
      _root_.MoulinUnaided.Joined.keyingOf h.least t' (MoulinUnaided.told o') (MoulinUnaided.kept (holderDown h) o') ∧
    ∀ x, dealtOf t (told o) x = _root_.MoulinUnaided.Joined.dealtOf t' (MoulinUnaided.told o') x
/-- **Key generation and resharing have one layout and one program at both sizes**, at each row and for each committee that
receives. The game with blocks runs them at the large row. A form narrows to itself again, and a holder has the same share of it in both. -/
def Programs : Prop :=
  (∀ (G : Setup) (k : Kind) r dst, k.Deals → Shrinks (G := G) (Hands k) ((placing k).layout k r dst)
    ((_root_.MoulinUnaided.Layout.placing (kindDown k)).layout (kindDown k) r dst)) ∧
  (∀ [Params] Z C R (t : Job Z C R), (kindOf t).Deals →
    layout t = (placing (kindOf t)).layout (kindOf t) (_root_.MoulinUnaided.Joined.rowOf .large) t.to) ∧
  ∀ f, narrowForm (formUp f) = f ∧ ∀ h : Holder, h.share (formUp f) = (holderDown h).share f
end Refine.MoulinBlock.Shorter
