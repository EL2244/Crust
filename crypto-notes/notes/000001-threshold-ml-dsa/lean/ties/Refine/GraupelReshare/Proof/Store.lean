import Refine.GraupelReshare.Proof.Mark
import Refine.GraupelReshare.Proof.Keep
/-! # Steps of a participant -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
theorem weighs (_ : c.table = C.table) : C.Weighs c g r := Weigh.weighs C c g r
theorem stores (h : c.table = C.table) : C.Stores c g r := Keep.stores C c g r h
theorem marks : Marks := Mark.marks
theorem signs : Signs := Mark.signs
end Refine.GraupelReshare
