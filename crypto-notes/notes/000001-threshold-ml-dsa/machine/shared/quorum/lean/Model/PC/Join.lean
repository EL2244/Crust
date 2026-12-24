import Model.PC.Final
set_option exponentiation.threshold 400
namespace E2E.PC
open Skel Skel.Dist Skel.Prog Classical MM E2E.PB
open E2E.PA (Safe)

theorem liftX_free {α : Type} (C : Prog VQ VA α) : Budget XQ.isTie (liftX C) 0 := by
  induction C with
  | ret x => trivial
  | ask q k ih =>
    simp only [liftX]
    exact ⟨Nat.le_refl _, fun a => by cases a with | v a => exact ih a | vb _ => exact fun b _ => b.elim⟩
  | coin d k ih => exact fun b _ => ih b
theorem map_free {α β : Type} (C : Prog VQ VA α) (g : α → β) : Budget XQ.isTie ((liftX C).map g) 0 :=
  Budget.bind (n := 0) (m := 0) (liftX_free C) fun _ => trivial
theorem askTie_one {α : Type} (c : TK) {k : VB → Prog XQ XA α} (h : ∀ v, Budget XQ.isTie (k v) 0) : Budget XQ.isTie (askTie c k) 1 :=
  ⟨Nat.le_refl _, fun a => by cases a with | vb v => exact h v | v _ => exact fun b _ => b.elim⟩
def proj (x : XS) (n : Nat) : Option (Rid × Vec) := (x.frz n).map fun y => (y.1, y.2.1)

end E2E.PC
