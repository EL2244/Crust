import MoulinTables.Statement.Vault
import MoulinCores.Witness.Engine.Words
import SeedEngine.Proof.SharingTools
import Mathlib.FieldTheory.Finite.GaloisField

/-! # A true sharing gives the points of Commit

The vault lets the adversary name the weighted points of a nonce, with units that sum to 1 over the honest members of each panel. A sharing of
degree `f` in a Galois ring, through the named points of `C⁺`, has this form. -/
noncomputable section
namespace MoulinTables.Witness
open Common Finset Function Classical SeedEngine

/-- Points for values in `V`, with the value at 0 and a projection that is linear over `V`. -/
structure Held (H V : Type) [CommRing V] where
  R : Type
  [ring : CommRing R] [alg : Algebra V R]
  pts : Points H R
  zero : pts.Slot 0
  pr : R →ₗ[V] V
  one : pr 1 = 1
attribute [instance] Held.ring Held.alg
namespace Held
variable {H V : Type} [CommRing V] (h : Held H V) (S B : Finset H) (k : ℕ) (y : H → h.R)
/-- `pr(L_j k x(j))` among the panel `S`, for the polynomial with the value `x` and the points `y` on `B`. -/
def share (x : V) (j : H) : V := h.pr (h.pts.weight 0 S j * (k * h.pts.fill 0 B (algebraMap V h.R x) y j))
def unit (j : H) : V := h.pr (h.pts.weight 0 S j * h.pts.phi 0 B (h.pts.x j))
theorem share_eq (x : V) (j : H) : h.share S B k y x j = h.unit S B j * k * x + h.share S B k y 0 j := by
  have e : h.pts.weight 0 S j * (k * h.pts.fill 0 B (algebraMap V h.R x) y j) = ((k : V) * x) • (h.pts.weight 0 S j * h.pts.phi 0 B (h.pts.x j)) +
      h.pts.weight 0 S j * (k * h.pts.fill 0 B (algebraMap V h.R 0) y j) := by
    simp only [Points.fill, Algebra.smul_def, map_mul, map_natCast, map_zero]; ring
  rw [share, e, map_add, map_smul, smul_eq_mul, unit, share]; ring
theorem unit_mem {j : H} (hj : j ∈ B) : h.unit S B j = 0 := by rw [unit, h.pts.phi_mem 0 hj, mul_zero, map_zero]
theorem sum_share (hS : #B < #S) (x : V) : ∑ j ∈ S, h.share S B k y x j = k * x := by
  have := ((Points.shares_fill h.zero S B (algebraMap V h.R x) y).const_mul (k : h.R)).interpolate subset_rfl hS
  simp only [share]
  rw [← map_sum, this, ← map_natCast (algebraMap V h.R), ← map_mul, Algebra.algebraMap_eq_smul_one, map_smul, h.one, smul_eq_mul, mul_one]
theorem sum_unit [DecidableEq H] (hS : #B < #S) {C : Finset H} (hC : C ⊆ B) : ∑ j ∈ S \ C, h.unit S B j = 1 := by
  have := (Points.Shares.phi h.pts 0 0 S B).interpolate subset_rfl hS
  rw [Points.phi_slot h.zero] at this
  rw [← h.one, ← this, map_sum]
  exact sum_subset sdiff_subset fun j hj n => h.unit_mem S B (hC (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩)))
end Held

/-- Up to 31 holders have such points for values modulo each power of 2. -/
theorem held_exists {N : ℕ} (hN : N ≤ 31) (n : ℕ) : Nonempty (Held (Fin N) (ZMod (2 ^ (n + 1)))) := by
  obtain ⟨G, -⟩ := (MoulinCores.Run.Witness.Cover.base n).exists_over (GaloisField 2 5) (ZMod.castHom (dvd_refl 2) _)
  let := Fintype.ofFinite (GaloisField 2 5)
  obtain ⟨e⟩ : Nonempty (Option (Fin N) ↪ GaloisField 2 5) := Embedding.nonempty_of_card_le (by
    rw [← Nat.card_eq_fintype_card (α := GaloisField 2 5), GaloisField.card 2 5 (by norm_num)]; simp; omega)
  exact ⟨⟨G.R, ⟨fun j => G.lift (e (some j) - e none), fun j l d => G.unit (by
      rw [map_sub, G.red_lift, G.red_lift, sub_sub_sub_cancel_right]; exact sub_ne_zero.2 (by simpa using d))⟩,
    fun j => G.unit (by rw [map_sub, map_zero, G.red_lift, zero_sub, neg_ne_zero]; exact sub_ne_zero.2 (by simp)),
    G.basis.coord G.first, by simp [← G.one]⟩⟩

variable {p : Profile} (h₁ : Held p.Party Short) (h₂ : Held p.Party (ZMod (2 ^ 16))) (C' : Finset p.Party)
  (y₁ : Fin (5 * 256) → p.Party → h₁.R) (y₂ : Fin (6 * 256) → p.Party → h₂.R) (a : Name)
/-- The split of a sharing through the points `y₁` and `y₂` of `C⁺`, with no move. -/
def shared : Split p where
  unit₁ j i := h₁.unit (p.wide a i) C' j
  base₁ j i := h₁.share (p.wide a i) C' Row.three.k₁ (y₁ i) 0 j
  unit₂ j i := h₂.unit (p.narrow a i) C' j
  base₂ j i := h₂.share (p.narrow a i) C' Row.three.k₂ (y₂ i) 0 j
  move₁ := 0
  move₂ := 0
/-- **A true sharing meets the premise on points.** Its units sum to 1 over the honest members of each panel and vanish on `C⁺`, the value that the noise
of a member reads is its weighted point, and the bases of a panel sum to 0. -/
theorem true_sharing (ok : p.Ok) {C : Finset p.Party} (hC : C ⊆ C') (hf : #C' ≤ p.f) : let s := shared h₁ h₂ C' y₁ y₂ a
    s.Sums C a ∧ (∀ j ∈ C', s.unit₁ j = 0 ∧ s.unit₂ j = 0) ∧
    (∀ (x : Pair) j, (∀ i, s.unit₁ j i * Row.three.k₁ * x.1 i + s.base₁ j i = h₁.share (p.wide a i) C' Row.three.k₁ (y₁ i) (x.1 i) j) ∧
      ∀ i, s.unit₂ j i * Row.three.k₂ * x.2 i + s.base₂ j i = h₂.share (p.narrow a i) C' Row.three.k₂ (y₂ i) (x.2 i) j) ∧
    (∀ i, ∑ j ∈ p.wide a i, s.base₁ j i = 0) ∧ ∀ i, ∑ j ∈ p.narrow a i, s.base₂ j i = 0 := by
  have w (i) : #C' < #(p.wide a i) := by have := (ok.panels a).1 i; have := ok.sizes.2.2.1; omega
  have n (i) : #C' < #(p.narrow a i) := by have := (ok.panels a).2 i; have := ok.sizes.2.2.2; omega
  exact ⟨⟨fun i => h₁.sum_unit _ _ (w i) hC, fun i => h₂.sum_unit _ _ (n i) hC⟩,
    fun j hj => ⟨funext fun _ => h₁.unit_mem _ _ hj, funext fun _ => h₂.unit_mem _ _ hj⟩,
    fun x j => ⟨fun i => (h₁.share_eq ..).symm, fun i => (h₂.share_eq ..).symm⟩,
    fun i => (h₁.sum_share _ _ _ _ (w i) 0).trans (mul_zero _), fun i => (h₂.sum_share _ _ _ _ (n i) 0).trans (mul_zero _)⟩

end MoulinTables.Witness
