import Refine.GraupelReshare.Proof.Hand
/-! # Steps of a participant -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
theorem hands (_ : c.table = C.table) : C.Hands c g r := hands' C c g r
theorem adds (_ : c.table = C.table) : C.Adds c g r := adds' C c g r
theorem lists (h : c.table = C.table) : C.Lists c g r := lists' C c g r h
end Refine.GraupelReshare
