import Refine.RangeKeys.Proof.Game.Answer
import Refine.RangeKeys.Proof.Game.Opening
import Refine.RangeKeys.Proof.Game.Check
import Refine.RangeKeys.Proof.Game.Deals
/-! # Each fair step plays the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G}

theorem follows (hF : F.Ok) (hl : l ∉ F.G.C) {x : Local} (h : Plays W κ l s x) (hO : Reads W κ O x.sid) {c : Call}
    (fair : Fair W κ l s O x c) : Follows W κ l s O x c := by
  have idle : step O F.g x c = (x, none) → W.after κ l x x = W → Follows W κ l s O x c := fun e e' => by
    simp only [Follows, e, e']
    refine ⟨s, .refl s, h, ⟨by cases x <;> cases c <;> rfl, by
      cases x <;> cases c <;> first | rfl | exact (if_neg fun k => k.1 k.2).symm⟩, ?_⟩
    cases c <;> try rfl
    exact (if_neg (by cases x <;> first | exact id | exact fun k => k.1 k.2)).mpr rfl
  cases x with
  | idle => cases c with
    | hello => exact follows_hello h fair
    | _ => exact idle rfl rfl
  | greeted => cases c with
    | join => exact follows_join h fair
    | _ => exact idle rfl rfl
  | joined => cases c with
    | deal => exact follows_deal hF hl h hO fair
    | _ => exact idle rfl rfl
  | dealt => cases c with
    | check => exact follows_check hF hl h fair
    | _ => exact idle rfl rfl
  | checked => cases c with
    | echoDeal => exact follows_echoDeal hF hl h _
    | _ => exact idle rfl rfl
  | echoed => cases c with
    | spares => exact follows_spares hF hl h hO fair
    | _ => exact idle rfl rfl
  | spared => cases c with
    | echoPlan => exact follows_echoPlan hF hl h _
    | _ => exact idle rfl rfl
  | planned => cases c with
    | openKey => exact follows_openKey hF hl h hO fair
    | _ => exact idle rfl rfl
  | opened => cases c with
    | vouch => exact follows_vouch hF hl h hO ..
    | _ => exact idle rfl rfl
  | signer => cases c with
    | request => exact follows_request hl h hO ..
    | «open» => exact follows_open hF hl h _ fair
    | answer => exact follows_answer hF hl h hO _ fair
    | forget => exact follows_forget h _
    | _ => exact idle rfl rfl
  | gone => cases c <;> exact idle rfl rfl

end Refine.RangeKeys.Bridge
