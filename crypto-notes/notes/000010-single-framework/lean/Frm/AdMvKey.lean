import Frm.AdMv
namespace Frm.Ad.Mv
open Skel Classical Lean.Grind
open Frm.Mod (smul)
variable {K Pt O : Type} [CommRing K] [Mod K O]
variable (d : Nat)
theorem cancel (a : K) (y w : O) : smul a y + (w + smul (-a) y) = w := by
  rw [Mod.add_comm (K := K), Mod.add_assoc (K := K), ← Mod.add_smul, show -a + a = 0 by grind, Mod.zero_smul, Key.add_zero K]
/-- A key is guessed with probability at most ε. -/
def Guess (O : Type) [Mod K O] (u : Dist K) (ε : Rat) : Prop :=
  0 ≤ ε ∧ ∀ y y' t w : O, y ≠ y' → u.Pr (fun a => decide (t = smul a y + (w + smul (-a) y'))) ≤ ε
theorem pot_le {n n' : Nat} {ε : Rat} (h0 : 0 ≤ ε) (h : n ≤ n') : ((d - n' : Nat) : Rat) * ε ≤ ((d - n : Nat) : Rat) * ε :=
  Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left h d) h0

/-- Each key may be drawn again. -/
def Fresh (DK : Dist (Pt → K)) (u : Dist K) (Ps : List Pt) : Prop := ∀ k ∈ Ps, ∀ F, DK.E F = DK.E fun α => u.E fun a => F (put α k a)

end Frm.Ad.Mv
