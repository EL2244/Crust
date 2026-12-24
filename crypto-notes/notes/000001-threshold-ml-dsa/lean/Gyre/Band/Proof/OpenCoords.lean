import Gyre.Band.Proof.Plan
import Gyre.Online.Proof.LawView
/-! # Views as coordinates

For fixed masks, a view is in bijection with `(b, ξ, u)`, where `w = A y - b`. The true run is the slice `b = 0`. -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (View toParts shift scaled rounded)
open scoped BigOperators
attribute [local irreducible] wave
variable (A : Mat) (s : Pair) (c : Vec 6 (ZMod 16) → Fin 256 → ℤ) (d : Vec 6 Fq)

/-- The nonce and the commitment that a view and its masks fix. -/
def yAt (v : View) (i : Fin (5 * 256)) (a : Fin 32768) : Fq :=
  nonceOf (v.2.1 i - 8 * (a.val : Fq) - (8 • scale (c v.1) (modq s.1) : Vec 5 Fq) i)
def wAt (v : View) (k : Fin (6 * 256)) (a : Fin 8192) : Fq :=
  commitOf (d k) (v.1 k) (v.2.2 k - 16 * (a.val : Fq) + (16 • scale (c v.1) (modq s.2) : Vec 6 Fq) k)
theorem excess_eq (v : View) (m : Masks) : excess A s (c v.1) d v m =
    wave A (univ.erase 0) (fun i => yAt s c v i (m.1 i)) fun k => wAt s c d v k (m.2 k) := rfl

def coverE (m : Masks) : View ≃ View where
  toFun v := cover v m
  invFun v := (v.1, fun i => v.2.1 i - 8 * ((m.1 i).val : Fq), fun k => v.2.2 k - 16 * ((m.2 k).val : Fq))
  left_inv v := by simp only [cover, add_sub_cancel_right]
  right_inv v := by simp only [cover, sub_add_cancel]
abbrev Parts := Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)
def viewCoords (m : Masks) : Parts ≃ View :=
  ((toParts A 0 d).trans (shift (fun w => 8 • scale (c w) (modq s.1)) fun w => 16 • scale (c w) (modq s.2))).trans (coverE m)
theorem viewCoords_apply (m : Masks) (p : Parts) : viewCoords A s c d m p =
    let x := scaled A p.2.1 (p.1 + 0) p.2.2
    let w1 := rounded d x p.2.2
    cover (w1, p.2.1 + 8 • scale (c w1) (modq s.1), x - 16 • scale (c w1) (modq s.2)) m := rfl

theorem yAt_viewCoords (m : Masks) (p : Parts) :
    (fun i => yAt s c (viewCoords A s c d m p) i (m.1 i)) = fun i => nonceOf (p.2.1 i) := by
  funext i
  simp only [viewCoords_apply, yAt, cover, Pi.add_apply, add_sub_cancel_right]
theorem wAt_viewCoords (m : Masks) (p : Parts) :
    (fun k => wAt s c d (viewCoords A s c d m p) k (m.2 k)) = A.app (fun i => nonceOf (p.2.1 i)) - p.1 := by
  funext k
  simp only [viewCoords_apply, wAt, cover, Pi.sub_apply, add_sub_cancel_right, sub_add_cancel, commitOf, rounded, add_zero]
  have h16 : (16 : Fq) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 16 q).1 (by exact_mod_cast h)
    exact absurd this (by norm_num [q])
  simp only [scaled, add_sub_cancel_right, mul_div_cancel_left₀ _ h16]
  rfl

theorem expect_viewCoords (F : View → Masks → ℂ) :
    (𝔼 v, 𝔼 m, F v m) = 𝔼 m, 𝔼 xi, 𝔼 u, 𝔼 b, F (viewCoords A s c d m (b, xi, u)) m := by
  rw [expect_comm]
  refine expect_congr rfl fun m _ => ?_
  rw [← Fintype.expect_equiv (viewCoords A s c d m) (fun p => F (viewCoords A s c d m p) m) _ fun _ => rfl,
    ← univ_product_univ, expect_product, expect_comm, ← univ_product_univ, expect_product]

theorem expect_sub {α : Type} [Fintype α] [AddGroup α] (a : α) (g : α → ℂ) : (𝔼 b, g (a - b)) = 𝔼 _b : α, 𝔼 u, g u := by
  rw [Fintype.expect_const]
  exact Fintype.expect_equiv (Equiv.subLeft a) _ _ fun _ => rfl
theorem expect_at {α : Type} [Fintype α] [AddGroup α] (a : α) {N : ℂ} (hN : N = Fintype.card α) (G : α → ℂ)
    [∀ b, Decidable (a = a - b)] : (𝔼 b, (if a = a - b then N else 0) * G b) = G 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single 0 (fun b _ hb => by
    rw [if_neg fun h => hb (sub_eq_self.1 h.symm), zero_mul]) (by simp), if_pos (sub_zero a).symm, hN,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- In these coordinates `w` is uniform and independent of `y` and the masks. -/
theorem flat_at (g : Vec 5 Fq → Vec 6 Fq → Masks → ℂ) :
    (𝔼 v, 𝔼 m : Masks, g (fun i => yAt s c v i (m.1 i)) (fun k => wAt s c d v k (m.2 k)) m) =
      𝔼 v, 𝔼 m : Masks, 𝔼 u, g (fun i => yAt s c v i (m.1 i)) u m := by
  rw [expect_viewCoords 0 s c d, expect_viewCoords 0 s c d]
  refine expect_congr rfl fun m _ => expect_congr rfl fun xi _ => expect_congr rfl fun u _ => ?_
  simp only [yAt_viewCoords, wAt_viewCoords]
  exact expect_sub _ fun w => g _ w m

theorem wave_univ (y : Vec 5 Fq) (w : Vec 6 Fq) : wave A univ y w = 1 + wave A (univ.erase 0) y w := by
  rw [wave, wave, ← add_sum_erase _ _ (mem_univ (0 : Vec 6 Fq))]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, AddChar.map_zero_eq_one]
theorem card_pi (n : ℕ) : (Fintype.card (Fin n → Fq) : ℂ) = (q : ℂ) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

theorem expect_add₂ {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℂ) :
    (𝔼 a, 𝔼 b, f a b) + (𝔼 a, 𝔼 b, g a b) = 𝔼 a, 𝔼 b, (f a b + g a b) := by
  simp only [expect_add_distrib]
theorem slice (hw : WaveAll) (y : Vec 5 Fq) (G : Vec 6 Fq → ℂ) : (𝔼 b, wave A univ y (A.app y - b) * G b) = G 0 := by
  refine (expect_congr rfl fun b _ => congrArg (· * G b) (hw A y _)).trans ?_
  generalize A.app y = a
  exact expect_at a (card_pi (6 * 256)).symm G

/-- The true run against uniform views. -/
theorem true_run (hw : WaveAll) (F : View → Masks → ℂ) :
    (𝔼 m, 𝔼 xi, 𝔼 u, F (viewCoords A s c d m (0, xi, u)) m) =
      (𝔼 v, 𝔼 m, F v m) + 𝔼 v, 𝔼 m, excess A s (c v.1) d v m * F v m := by
  have e (v m) : F v m + excess A s (c v.1) d v m * F v m =
      wave A univ (fun i => yAt s c v i (m.1 i)) (fun k => wAt s c d v k (m.2 k)) * F v m := by
    rw [wave_univ, excess_eq, add_mul, one_mul]
  refine Eq.symm ((expect_add₂ _ _).trans ((expect_viewCoords A s c d _).trans ?_))
  refine expect_congr rfl fun m _ => expect_congr rfl fun xi _ => expect_congr rfl fun u _ => ?_
  have h := slice A hw (fun i => nonceOf (xi i)) fun b => F (viewCoords A s c d m (b, xi, u)) m
  refine Eq.trans (expect_congr rfl fun b _ => ?_) h
  rw [e, yAt_viewCoords, wAt_viewCoords]
end Gyre.Band
