import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.KerRing
-- A copy of `Moulin.Proof.Engine.KerLaw`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Module
open scoped ENNReal
variable {Q' ι β : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))

theorem lawOf_below_eq (N : ℕ) :
    lawOf a (below N : Prog Q' R ℤ) = (PMF.uniformOfFintype (Fin (N - 1 + 1))).map fun i : Fin (N - 1 + 1) => ((i : ℕ) : ℤ) := by
  rw [below, lawOf_coin]
  rfl
theorem lawOf_family_flat [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [Nonempty X] (f : X → β) (p : Prog Q' R β)
    (hp : lawOf a p = (PMF.uniformOfFintype X).map f) :
    lawOf a (family fun _ : ι => p) = (PMF.uniformOfFintype (ι → X)).map fun (v : ι → X) i => f (v i) := by
  have h1 : lawOf a (family fun _ : ι => p) = lawOf a (family fun _ : ι => f <$> (unif X : Prog Q' R X)) :=
    lawOf_family_congr a a fun _ => by rw [hp, lawOf_map, lawOf_unif]
  rw [h1, lawOf_family_map a (fun _ => f)]
  congr 1
  ext v
  rw [lawOf_family, PMF.uniformOfFintype_apply]
  simp only [lawOf_unif, PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fun, ENNReal.inv_pow,
    Nat.cast_pow]
theorem lawOf_elt_below_eq (d N : ℕ) : lawOf a (elt d (below N) : Prog Q' R O) =
    (PMF.uniformOfFintype (Fin (16384 / d) → Fin (N - 1 + 1))).map
      fun v : Fin (16384 / d) → Fin (N - 1 + 1) => poly d (nth fun i => ((v i : ℕ) : ℤ)) := by
  rw [lawOf_elt_family, lawOf_family_flat a _ _ (lawOf_below_eq a N), PMF.map_comp]
  congr 1
theorem lawOf_elt_below_basis {d : ℕ} (hd : d ∣ 16384) (N : ℕ) : lawOf a (elt d (below N) : Prog Q' R O) =
    (PMF.uniformOfFintype (Fin (16384 / d) → Fin (N - 1 + 1))).map
      fun v : Fin (16384 / d) → Fin (N - 1 + 1) => ((ofFin (basis hd) v : sub hd) : O) := by
  rw [lawOf_elt_below_eq]
  congr 1
  funext v
  rw [ofFin_val]
end Moulin.Engine.Ker
