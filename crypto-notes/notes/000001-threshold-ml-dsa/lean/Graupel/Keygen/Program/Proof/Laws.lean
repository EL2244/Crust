import Graupel.Keygen.Program.Proof.Picks
import Graupel.Keygen.Program.Proof.Numbers
import Graupel.Keygen.Program.Proof.Uniform
/-! # Uniform choices give the laws of the keys -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole

namespace Laws
open Function
/-! ## One coefficient -/
def halfSum (b : Fin 2 → Bool) : ℤ := (b 0).toNat + (b 1).toNat - 1
def thinned (b : Fin 2 ⊕ Fin 3 → Bool) : ℤ := halfSum (b ∘ .inl) * (b (.inr 0)).toNat * (b (.inr 1)).toNat * (b (.inr 2)).toNat
def nine (t : Fin 2 → Fin 3) : ℤ := (t 0).val - 1 + 3 * ((t 1).val - 1)
/-- A coefficient of a lock secret reads two places if c holds, and none otherwise. -/
def halfSumIf (c : Prop) [Decidable c] (b : {_j : Fin 2 // c} → Bool) : ℤ := if h : c then halfSum fun j => b ⟨j, h⟩ else 0
theorem ternary_eq : ternary = (unif _).map halfSum := same_counts (by decide +kernel)
theorem sparse_eq : sparseTernary = (unif _).map thinned := same_counts (by decide +kernel)
theorem nine_eq : (unif (Fin 9)).map (fun v => -4 + (v.val : ℤ)) = (unif _).map nine := same_counts (by decide +kernel)
theorem lock_eq (c : Prop) [Decidable c] : (if c then ternary else pure 0) = (unif _).map (halfSumIf c) := ext_mean fun φ => by
  split_ifs with h
  · rw [ternary_eq, mean_map, mean_map, mean_read (f := fun j => (⟨j, h⟩ : {_j : Fin 2 // c})) fun _ _ e => congrArg Subtype.val e]
    simp only [halfSumIf, dif_pos h, comp_def]
  · simp [halfSumIf, h]
theorem box_eq (n : ℕ) : boxInt n (-4) 8 = (unif _).map fun (x : (_ : Fin (n * 256)) × Fin 2 → Fin 3) i => nine fun j => x ⟨i, j⟩ := by
  rw [← each_eq fun _ => nine_eq, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, ← unif_eq_pi]
  rfl

/-! ## The places that the coefficients read -/
/-- The bits of sk, ok and the lock secrets, among the bits of the free values (left) and of the twins (right). -/
def bitAt : ((_ : Fin 4) × (_ : Fin 15360) × (Fin 2 ⊕ Fin 3)) ⊕ ((_ : Fin 15360) × Fin 2) ⊕
    ((_ : Fin 5) × (i : Fin (4 * 256)) × {_j : Fin 2 // i.val % 256 < 240}) → Fin 163200 ⊕ Fin 184320
  | .inl ⟨a, k, .inl j⟩ => .inl (.ofNat _ (61440 * j + (15360 * a + k)))
  | .inl ⟨a, k, .inr j⟩ => .inr (.ofNat _ (61440 * j + (15360 * a + k)))
  | .inr (.inl ⟨k, j⟩) => .inl (.ofNat _ (122880 + 15360 * j + k))
  | .inr (.inr ⟨a, i, j⟩) => .inl (.ofNat _ (153600 + 4800 * j.1 + (960 * a + 240 * (i / 256) + i % 256)))
/-- The trits of the two parts of s. -/
def tritAt : ((_ : Fin (5 * 256)) × Fin 2) ⊕ ((_ : Fin (6 * 256)) × Fin 2) → Fin 5632
  | .inl ⟨i, j⟩ => .ofNat _ (2816 * j + i)
  | .inr ⟨i, j⟩ => .ofNat _ (1280 + 2816 * j + i)
theorem bitAt_inj : Injective bitAt := by
  rintro (⟨a, k, j | j⟩ | ⟨k, j⟩ | ⟨a, k, j, h⟩) (⟨a', k', j' | j'⟩ | ⟨k', j'⟩ | ⟨a', k', j', h'⟩) e <;>
    simp (disch := omega) only [bitAt, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_ofNat, reduceCtorEq, Nat.mod_eq_of_lt] at e
  all_goals first | omega | skip
  all_goals obtain rfl : j = j' := by omega
  all_goals obtain rfl : k = k' := by omega
  all_goals first | (obtain rfl : a = a' := (by omega); rfl) | rfl
theorem tritAt_inj : Injective tritAt := by
  rintro (⟨k, j⟩ | ⟨k, j⟩) (⟨k', j'⟩ | ⟨k', j'⟩) e <;> simp [tritAt, Fin.ext_iff, -Fin.ofNat_eq_cast] at e ⊢ <;> omega
theorem bare_read : Injective fun x : Bare => Fin.ofNat 34188 x.no := fun x y e => bare_inj <| by
  have := bare_lt x; have := bare_lt y
  simp only [Fin.ext_iff, Fin.val_ofNat] at e
  omega
/-- The 16 small rows, coin by coin. -/
def grid {β γ : Type} (e : β ≃ γ) : (Fin 16 → β) ≃ (Fin 4 → Fin 4 → γ) :=
  ((finProdFinEquiv (m := 4) (n := 4)).symm.arrowCongr e).trans (Equiv.curry ..)
end Laws
open Laws

/-- Each law on the right is written as a map of uniform functions, and these are read at distinct places of the choices. -/
theorem laws : (unif Picks).map Picks.drawn = Drawn.law := ext_mean fun G => by
  simp only [Drawn.law, Made.law, Stock.key, mean_bind', mean_pure', partsOf, coefficientsOf, lockSecret, box_eq,
    each_eq fun _ : Fin 4 => each_eq fun _ : Fin 15360 => sparse_eq, each_eq fun _ : Fin 15360 => ternary_eq,
    each_eq fun _ : Fin 5 => each_eq fun i : Fin (4 * 256) => lock_eq (i.val % 256 < 240), mean_map, mean_unif_prod, mean_join]
  rw [mean_read bitAt_inj]
  simp only [mean_read tritAt_inj, mean_read bare_read, ← mean_unif_congr (grid (.refl (Fin 3 → Fp))), ← mean_unif_congr (grid coords.symm.toEquiv),
    ← mean_unif_congr coords.symm.toEquiv]
  iterate 6 refine congrArg _ (funext fun _ => ?_)
  refine congrArg G (congrArg (Drawn.mk · _ _ _ _) ?_)
  simp [Picks.made, Picks.sign, Picks.thin, Picks.trit, thinned, halfSum, halfSumIf, nine, bitAt, tritAt]
end Graupel.Keygen.Program
