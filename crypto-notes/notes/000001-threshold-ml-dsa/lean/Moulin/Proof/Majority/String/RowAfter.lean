import Moulin.Proof.Majority.Link.RowAfter
import Moulin.Proof.Majority.String.AfterCount
import Moulin.Proof.Majority.String.RowBox
open Quantum Shared.Gauss.Core MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open MoulinUnaided.Whole.Parts.Layouts (Open Small asks tally yields_of serve_calls yields_serve)
open MoulinUnaided.Whole.CheckLayer (Low Notes padded waived Reply)
open MoulinUnaided.Whole.CheckLayer.Maj (takes_moves)
open Moulin.Engine (Top)
open Shared.Gauss.Core (calls_map calls_if)
open Quantum (Yields yields_bind)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α τ ι Q : Type} {R : Q → Type}

theorem naming_yields {h : Rings G ι → (x : Ask G) → τ → Prog Q R (CheckLayer.Reply x × τ)} {keep} {P : τ → Prop}
    (x : Ask G × Option ι) (z) (c : ∀ l, Quantum.Yields (h l x.1 z.2) (P ·.2)) (p : P z.2) : Quantum.Yields (naming h keep x z) (P ·.2.2) := by
  rcases x with ⟨_ | _ | _, _ | _⟩ <;> first | exact Quantum.yields_map.2 (c _) | exact p
theorem layer_moves (β K x log) : Law.Calls Maj.moving (layer (G := G) β K x log) 1 := by
  unfold layer
  split
  · exact calls_if trivial ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => takes_moves ..⟩⟩
  all_goals exact ⟨Bool.toNat_le _, fun _ => trivial⟩
variable {last : α → Box.State G → X Bool} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
theorem commits_move (K) (x : Low G) (z : Notes G × PadLayer.State G) :
    Law.Calls (fun _ => true) (commits K true CheckLayer.padded x z) (1024 * (Maj.moving x).toNat) ∧
    Quantum.Yields (commits K true CheckLayer.padded x z) fun r => True ∧ tally r.2.2.w.1 ≤ tally z.2.w.1 + (Maj.moving x).toNat := by
  have S := PadLayer.small true hl
  have pass (y : Ask G) (h : Maj.moving (.pass y) = true) :
      Law.Calls (fun _ => true) (commits K true CheckLayer.padded (.pass y) z) (1024 * (Maj.moving (.pass y)).toNat) ∧
      Quantum.Yields (commits K true CheckLayer.padded (.pass y) z) fun r => True ∧ tally r.2.2.w.1 ≤ tally z.2.w.1 + (Maj.moving (.pass y)).toNat := by
    rw [h]; exact ⟨Shared.Gauss.Core.calls_map _ (S.calls (.base y) z.2), yields_bind.2 ((S.adds (.base y) z.2).imp fun _ h => h)⟩
  rcases x with (⟨y, h⟩ | _ | _) | _ | _ | _ | ⟨r, j, l⟩
  · cases y
    case look => exact ⟨trivial, trivial, le_rfl⟩
    all_goals exact pass _ rfl
  · exact pass _ rfl
  · exact pass _ rfl
  · exact ⟨trivial, trivial, le_rfl⟩
  · exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, le_rfl⟩⟩
  · exact ⟨trivial, trivial, le_rfl⟩
  · refine ⟨trivial, trivial, le_of_eq ?_⟩
    show tally (waived _ r j l) = _
    unfold waived; split <;> rfl
theorem answer_adds (pads : Bool) (x z) : Quantum.Yields ((bound pads last).answer x z) fun r =>
    True ∧ tally r.2.2.2.2.w.1 ≤ tally z.2.2.2.w.1 + 1 := by
  refine naming_yields (h := fun l => host 0 (l.keys id) true CheckLayer.padded) (keep := only)
    (P := fun s => True ∧ tally s.2.2.w.1 ≤ tally z.2.2.2.w.1 + 1) x z (fun l => ?_) ⟨trivial, Nat.le_succ _⟩
  exact yields_bind.2 ((Parts.Layouts.yields_serve (fun s : Notes G × PadLayer.State G => tally s.2.w.1) (fun _ => True)
    (fun y s _ => (commits_move hl (l.keys id) y s).2) (layer_moves 0 (l.keys id) x.1 z.2.1) (s := z.2.2) trivial).imp fun _ h => h)
theorem small (pads : Bool) : Parts.Layouts.Small (bound pads last) (fun y => y.1.isOra && y.2.isNone) 1024 (tally ·.2.2.2.w.1) where
  outer y h := Maj.open_face.outer y.1 (Bool.and_eq_true_iff.1 h).1
  box e n h := boxes G _ _ e n fun y hy => h y fun u => hy (Bool.and_eq_true_iff.1 u).1
  plain := ⟨fun | (.up ⟨.ora z, _⟩, _) => (fun r => ((r, none), [])) <$> call z
                | (x, _) => (fun r => (r.1, [])) <$> PadLayer.answer x ⟨(.init, []), fun _ => none, 0⟩, by
    rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
    cases x <;> try cases h
    exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩⟩
  init := rfl
  calls
    | .base x, z => naming_calls (h := fun l => host 0 (l.keys id) true CheckLayer.padded) (keep := only) (n := 1024 * 1) x z fun l =>
        Shared.Gauss.Core.calls_map _ (serve_calls (fun y s => (commits_move hl (l.keys id) y s).1) (layer_moves 0 (l.keys id) x.1 z.2.1) z.2.2)
    | .draw .., _ => fun _ _ => trivial
    | .enter v e, z => Shared.Gauss.Core.calls_map _ ((PadLayer.small pads hl).calls (.enter v.1 e) z.2.2.2)
  adds
    | .base x, z => answer_adds hl pads x z
    | .draw .., _ => fun _ _ => ⟨trivial, le_rfl⟩
    | .enter v e, z => yields_bind.2 (((PadLayer.small pads hl).adds (.enter v.1 e) z.2.2.2).imp fun _ h => h)
  last a z := hl a _
end MoulinUnaided.Whole.CheckKeys
