import Refine.Freshet.Proof.Prepare.Dealings.Draw
import Refine.Freshet.Proof.Prepare.Dealings.Seal
/-! # Rounds 1 to 4 of a party -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (branch_ok branch_err residual_eq)
open Refine.RangeKeys (Gives A32 A64)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem Dealings.deal_spec [X : Ext] (U : On X O grp g) (seed : A64) (lasting : A32) (req : Slice U8) (x : party.Joined)
    (hx : Own g x.session.group ((joinedOf x).Ok g)) : x.deal grp req seed lasting ⦃ r =>
      Gives id (fun y => (dealtOf y.1, dealOf y.2)) (fun y => DealtGood g y.1) r
        ((joinedOf x).deal O g (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄ := by
  unfold party.Joined.deal Joined.deal
  apply spec_bind (draw_spec U seed lasting req x hx)
  rintro (y | e) hr
  · rw [hr.1]
    simp only [branch_ok, bind_tc_ok]
    exact seal_spec U y fun _ => hr.2
  · rw [show Joined.draw O g _ _ _ _ = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl

theorem dealings (O : Oracles) (g : Group) : Dealings O g := fun _ U seed lasting req =>
  ⟨Dealings.hello_spec U.at seed lasting, Dealings.join_spec U seed lasting req,
    fun sid l h => spec_mono (join_body_spec U.runs U.wide sid l req h) fun _ h => h.1,
    fun x hx => ⟨Dealings.draw_spec U seed lasting req x hx, Dealings.deal_spec U seed lasting req x hx⟩, Dealings.seal_spec U,
    fun x i pc => Dealings.take_spec U x i req pc, Dealings.check_spec U.at⟩

end Refine.Freshet.Prepare
