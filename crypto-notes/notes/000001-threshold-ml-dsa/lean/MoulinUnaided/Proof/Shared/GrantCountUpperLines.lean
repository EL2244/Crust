import Moulin.Proof.Majority.Grant.CountUpperBase
import MoulinUnaided.Proof.Shared.GrantUpperLines
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical
open _root_.Common (ofCoins Two)
open List (Sublist sublist_nil nil_sublist)
open _root_.Common (Nothing)
open Moulin.Proof.Taken
open Moulin.Proof.Taken.Grant (Among)
variable {G : Setup} {It Pad Share Long P σ₀ Q O E α κ : Type} {R : Q → Type}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  {st : Party G → Moulin.Engine.Task G → List E} {nt : ℕ → Party G → It → List E} {B : Stack G It Pad Share Long σ₀ R} {note : Q → List E}

def Stack.Sparing (B : Stack G It Pad Share Long σ₀ R) (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E)
    (note : Q → List E) : Prop := ∀ d, Grant.Single (note · = []) (fun q => Sublist (note q) (d.notes st nt)) (B.act d)
theorem Stack.Sparing.layer (g : B.Sparing st nt note) (h : B.Faithful st nt note) (A nb c b) :
    Grant.Single (note · = []) (fun q => Sublist (note q) (Call.notes st nt c)) (DigestLayer.layer A B nb c b) := by
  rcases c with ⟨y, off⟩ | _ | q
  · refine .late h.look fun v => ?_
    dsimp only
    split
    · next d e =>
      exact Grant.Single.early (deed_notes e ▸ g d :) fun _ => h.look.bind fun _ => (Grant.Coins.unif _).bind fun _ => .pure _
    · exact .pure _
  · exact h.look.map.single
  · exact .ite (fun f => Grant.Coins.single (.map (.call (h.free q f)))) fun _ => .pure _

end MoulinUnaided.Whole.DigestLayer
