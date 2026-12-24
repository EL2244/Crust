import Glaze.Game.OnCalls.Closed.Statement
import Glaze.Game.OnCalls.Main
import Glaze.Game.Closed.Numbers
/-! # The term at single calls, with values from hashes and in numbers: the theorems -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnCalls
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Moulin.Engine (Setup Face After)
open MoulinUnaided.EngineWire (Suite Wider Asking Small Small.Ans Pad)
open MoulinUnaided.EngineWire.Bytes

section
variable {G : Setup} {α B : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] {Ψ : Wider Φ} {W : Writing G B} (Ξ : OnKeys.Widest Ψ)
/-- The ear for moves, parts and one further family of calls. -/
abbrev ear (W : Writing G B) {Z : Type} (V : Z → Type) : Ear G (Two (Asking F Φ) V) := ((moves W).beside (V := Small.Ans)).beside
theorem mute_ora (z) : (ear W _).Mute (OnKeys.ora (F := F) (Φ := Φ) z) := fun _ => And.intro True.intro fun _ => rfl
theorem mute_veil (p i d) : (ear W _).Mute (OnKeys.veil (F := F) Ξ p i d) := by
  refine .map _ (.mapM (fun j => .map _ ?_) _)
  split_ifs
  exacts [.map _ (mute_ora _), fun _ => And.intro True.intro fun _ => rfl]
theorem mute_key (n i c) (z) : (ear W _).Mute (OnKeys.ora (F := F) (Φ := Φ) (.pair z) >>= fun k => OnKeys.pass (.key n i c k)) :=
  fun _ => (mute_ora _).andThen fun _ => And.intro True.intro fun _ => rfl
theorem hears_layer (p) (x) (b τ) (fits : (ear W (OnKeys.Ora₆.Ans F Φ)).Fits τ x) :
    (ear W _).Hears (OnKeys.layer (F := F) Ξ p x b) τ fun r τ' => τ' = (ear W (OnKeys.Ora₆.Ans F Φ)).after τ x r.1 := by
  rcases x with (x | x) | x
  swap; · exact And.intro True.intro fun _ => rfl
  swap; · exact And.intro True.intro fun _ => rfl
  cases x with
  | key => exact rfl
  | start j t =>
    rw [OnKeys.layer]
    split
    · exact (Ear.Mute.mapM (fun c => mute_key _ j c _) _).andThen fun _ => And.intro fits fun _ => rfl
    · exact rfl
  | reply c r held sum tags =>
    rw [OnKeys.layer]
    rcases b.views[c]? with _ | ⟨i, d⟩
    · exact rfl
    refine And.intro fits fun y => ?_
    rcases y with _ | m
    · exact rfl
    exact (mute_veil Ξ p i _).andThen fun _ => rfl
  | pass c v tags =>
    rw [OnKeys.layer]
    rcases b.views[c]? with _ | ⟨i, d⟩
    · exact rfl
    exact (mute_ora _).andThen fun _ => And.intro True.intro fun _ => rfl
  | _ => exact And.intro fits fun _ => rfl
theorem hears_tracked {A : OnKeys.Caller F Φ α} (pk T known x) (a : (ear W _).InForm (A x)) :
    (moves W).beside.InForm (OnKeys.tracked Ξ A pk T known x) := fun T' => by
  have b : (ear W _).Hears (OnKeys.layered Ξ (known x.1) A x) .empty fun _ _ => True := hears_map.2 (Ear.Hears.serve a (hears_layer Ξ _) _)
  refine hears_map.2 (Ear.Hears.keeps (S := fun _ _ => True) (Ear.Hears.via (E := ear W fun _ => Pad) (hears_map.2 (Ear.Hears.serve (S := fun _ _ => True)
    (hears_map.2 (b.keeps _ _)) (hears_paddingParts Ψ) _)) fun y _ e => ?_) _ _)
  rcases y with y | y
  exacts [And.intro e fun _ => rfl, And.intro True.intro fun _ => rfl]
end

namespace Main
theorem keys : Keys := fun _ _ _ _ _ Φ _ Ξ _ _ _ _ X B V h bytes =>
  ⟨fun a => ((parts _ Φ X B V h bytes _ _ _ _ _).1 fun x => hears_map.2 (hears_tracked Ξ _ _ _ x (a x))).1, fun _ => screens.passing.passing.hears ..⟩
theorem inNumbers : InNumbers := by
  intro reciprocal root starts ρ row L Qa Qs q₀ qM hQa hQs Γ n D oneKey C R Qr Φ r U j A₀ m q X B V h bytes sub bounded counted c1 c2 c3 c4 c5 c6 A K
  have t := (Tested.tests _ _ Φ _ _ V.writing).1 A₀
  have a := (Closed.inNumbers reciprocal root starts ρ row L Qa Qs q₀ qM hQa hQs oneKey C R Qr Φ r U j A m q sub
    ⟨fun x => ((t x).2.2 _ _).1 (bounded.messages x), fun x => ((t x).2.2 _ _).1 (bounded.hashes x), bounded.tosses⟩
    (fun x => ⟨((t x).2.2 _ _).2 (counted x).1, ((t x).2.2 _ _).2 (counted x).2⟩) c1 c2 c3 c4 c5 c6).1
  have b := (wire _ Φ X B V h bytes _ _ (rules r) K A).1 (wire _ Φ X B V h bytes _ _ (rules r) K A₀).2
  refine a.trans (add_le_add_left (add_le_add_right ?_ _) _)
  rw [swapped]; linarith
end Main
end Glaze.Game.OnCalls
