import Moulin.Model.Window.Defs

open scoped BigOperators Classical
open Finset

namespace Moulin.Proof.Window.Cells

variable (Pm Dc Th ThM : ℕ) [NeZero Pm]

def okC (l : ZMod Pm) (lam : ℕ) : Prop :=
  ∀ r : ℕ, Dc * lam ≤ r → r < min (Dc * (lam + 1)) Pm →
    Th ≤ (l - (r : ZMod Pm)).val ∧ (l - (r : ZMod Pm)).val < ThM

def cellAll (l : ZMod Pm) (lam : ℕ) : Prop := okC Pm Dc Th ThM l lam

variable {Pm Dc Th ThM}

lemma val_sub_natCast' (l v : ZMod Pm) : ((((l - v).val : ℕ) : ZMod Pm)) = l - v :=
  ZMod.natCast_zmod_val _

lemma okC_mem (hD : 0 < Dc) (hP : ThM ≤ Pm) {l v : ZMod Pm} (h1 : Th + Dc ≤ v.val)
    (h2 : v.val + Dc ≤ ThM) : okC Pm Dc Th ThM l ((l - v).val / Dc) := by
  intro r hr1 hr2
  set r0 := (l - v).val with hr0
  have hr2' : r < Dc * ((r0 / Dc) + 1) := lt_of_lt_of_le hr2 (min_le_left _ _)
  have a1 : Dc * (r0 / Dc) ≤ r0 := Nat.mul_div_le r0 Dc
  have a2 : r0 < Dc * (r0 / Dc + 1) := by
    rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ r0 hD
  rw [mul_add, mul_one] at hr2' a2
  have hle : r ≤ v.val + r0 := by omega
  have key : l - (r : ZMod Pm) = ((v.val + r0 - r : ℕ) : ZMod Pm) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [ZMod.natCast_zmod_val, hr0, val_sub_natCast']
    ring
  have hi : v.val + r0 - r < Pm := by omega
  rw [key, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  constructor <;> omega

theorem ne_All (hD : 0 < Dc) (hP : ThM ≤ Pm) (hcells : Th + 2 * Dc < ThM) :
    ∀ l : ZMod Pm, ∃ lam, Dc * lam < Pm ∧ cellAll Pm Dc Th ThM l lam := by
  intro l
  have hlt : Th + Dc < Pm := by omega
  set v0 : ZMod Pm := ((Th + Dc : ℕ) : ZMod Pm)
  have hv0 : v0.val = Th + Dc := by simp only [v0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact ⟨(l - v0).val / Dc, lt_of_le_of_lt (Nat.mul_div_le _ _) (ZMod.val_lt _),
    okC_mem hD hP (by omega) (by omega)⟩

end Moulin.Proof.Window.Cells
