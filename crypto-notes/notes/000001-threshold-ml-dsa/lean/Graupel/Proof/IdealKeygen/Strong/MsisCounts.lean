import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.MsisCounts
open Graupel.Proof
/-! # Graupel after the ideal key generation: the counts of the reduction to MSIS -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold
open Graupel.Proof.Whole (Pays costs_map costs_ite)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong.Front (Single pays_course profile_course asks_course costs_release release_oracle)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ) {d : ℕ}
theorem single : Single (isOracle F T N) (Strong.hash F T N) := fun y => ⟨.inl (.inl (.oracle (.H y))), id, rfl, rfl⟩
theorem answer_oracle (test z s) : IdealKeygen.answer F T N C test (.inl (.inl (.oracle z))) s = (·, s) <$> call z :=
  (if_pos (.inr rfl)).trans (congrArg (_ <$> ·) (release_oracle F T N C test z s.2))
theorem pays_toMsis : Pays ((course F T N C Opens).toMsis C n) (fun _ => 0) d
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * 0) fun _ => 0) fun _ => 0)
    (d * 3) (d * (7 * 1 * n)) := by
  refine pays_course C n _ ?_
  rintro (x | c) s
  · exact costs_ite (fun _ => costs_map (costs_release F T N C _ x _)) trivial
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial
theorem profile_toMsis : ((course F T N C Opens).toMsis C n).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := by
  refine profile_course C n _ ?_
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨z, id, answer_oracle F T N C _ z s⟩
theorem asks_msis (A : Lister F T N) (x) : Asks (((course F T N C Opens).toMsis C n).run A x) 0 := asks_course C n _ A x
end Graupel.IdealKeygen.Strong
