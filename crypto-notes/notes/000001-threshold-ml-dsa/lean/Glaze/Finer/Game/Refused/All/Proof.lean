import Glaze.Finer.Game.Refused.All.Statement
import Glaze.Finer.Game.Refused.Layers.Proof
import Glaze.Finer.Game.All.Main
import Common.Threshold.Refused.Proof.Dealt
/-! # The step to ideal coins holds for each model, and the swap carries the rest -/
noncomputable section
namespace Glaze.Game.All.Refused.Proof
open Common hiding Vec
open Common.Threshold Function Classical OnEngine Common.Threshold.Refused.Dealt
open Finset hiding image
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {d Qr : ℕ} {n : Numbers}
theorem deaf : (model D oneKey d n Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  have e : D.log (sameLog (setup := dealer D oneKey d) w.voided) = (D.log (sameLog (setup := dealer D oneKey d) w)).voided := by
    refine congrArg (Log.mk _) (((List.map_map ..).trans (List.map_map ..)).trans
      (Eq.trans (List.map_congr_left fun e _ => ?_) ((List.map_map ..).trans (List.map_map ..)).symm))
    rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, l⟩ | i <;> rfl
  have := (Refused.Layers.Proof.deaf₃ (Γ := Γ) (Qa := n.Qa) (Qs := n.Qs) (Qr := Qr)).allows
    (D.log (sameLog (setup := dealer D oneKey d) w)) i run x
  rw [← e] at this
  rcases x with (_ | _ | _ | _ | _) | _ <;> exact this
theorem mute (i run x c s) : Leaves (fun r => r.1.2 = []) ((protocol D oneKey d).scheme.step i run x c s) := by
  have via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {I : β → Prop} (f : (y : Q) → Prog Q' R' (R y)) {p : Prog Q R β}
      (u : Leaves I p) : Leaves I (p.via f) := by
    induction p with
    | ret a => exact u
    | draw q k ih => exact fun b => ih b (u b)
    | ask y k ih => exact then_leaves _ (all _) fun r _ => ih r (u r)
  refine then_leaves _ (via _ (I := fun r => r.1.2 = []) ?_) fun r (e : r.1.2 = []) => e
  show Leaves _ (ite _ _ _)
  split_ifs
  exacts [rfl, map_leaves _ fun _ => rfl]
theorem over_coins {C : Finset (Party Γ.ρ)} (few : #C < Γ.ρ.T) (B) : OnEngine.advantage (model D oneKey d n Qr).bearing C B ≤
    OnEngine.advantage (model D oneKey d n Qr) C ((protocol D oneKey d).scheme.swap.run B) := by
  refine (bearing_le (fun _ _ => id) mute (fun w h c g => ?_) _ B).trans_eq (Common.Threshold.Refused.swap_exact _ _ _ _ _ _ deaf ..)
  obtain rfl : h = holding w.pub.1 := g
  have : #{j ∈ (holding (Γ := Γ) w.pub.1).com.parties | ¬ (model D oneKey d n Qr).Honest w (holding w.pub.1) j} ≤ #C :=
    card_le_card fun j hj => (c j).1 (by_contra fun u => (mem_filter.1 hj).2
      ⟨⟨j, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u ((show _ = j from e) ▸ v)⟩)
  exact ⟨this.trans_lt few, this.trans (Nat.le_sub_one_of_lt few)⟩
theorem quiet : Quiet := fun _ _ _ _ _ _ => ⟨mute, fun _ _ => id, deaf⟩
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls unseeded Draws.recast in
theorem around : Around := fun Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA => by
  have t := OnEngine.Main.wireToIdealCoins Γ _ _ C R Φ r A m q row few hB
  have c : Moves n.q n.qM ((protocol P.draws oneKey d).scheme.swap.run (OnWire.reduce r A)) := fun x =>
    ⟨Refused.Layers.Proof.swap_law (fun _ _ _ => rfl) (t.2 _ _ hA x).1, Refused.Layers.Proof.swap_law (fun _ _ _ => rfl) (t.2 _ _ hA x).2⟩
  have s := seeds Γ P.draws oneKey d C n Qr _ row sound few c
  have a := Fixed.Main.sampled Γ P e C n Qr _ row sound e0 e1 meets s.2
  refine ⟨a.2, fun x p => t.1.trans (OnWire.total_mono ((over_coins few _).trans
    (s.1.trans ((add_comm ..).trans_le (add_le_add_right (a.1.trans ?_) _)))))⟩
  have z : 0 ≤ advantage₃ C n Qr (P.draws.recast (unseeded C ((protocol P.draws oneKey d).scheme.swap.run (OnWire.reduce r A)))) :=
    ENNReal.toReal_nonneg
  unfold redrawn
  gcongr
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls unseeded Draws.recast in
theorem secure : Secure := fun Γ P e oneKey d C R n Qr Φ r U j A m q sp e0 e1 meets sub hB hA cap => by
  have T : 2 ≤ Γ.ρ.T := by
    have := sp.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have a := around Γ P e oneKey d C R n Qr Φ r A m q sp.row sp.dealer ((card_le_card sub).trans_lt (by rw [U.2]; omega)) e0 e1 meets hB hA
  exact ⟨a.2 _ (Whole.printed Γ C n Qr U j _ sp sub a.1 cap), (Whole.unforgeable Γ C n Qr U j _ sp sub a.1).2⟩
end Glaze.Game.All.Refused.Proof
