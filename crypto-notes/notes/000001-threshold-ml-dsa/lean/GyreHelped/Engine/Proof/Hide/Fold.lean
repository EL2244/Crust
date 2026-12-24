import GyreHelped.Engine.Proof.Hide.Pair
import GyreHelped.Engine.Proof.Check.Lanes
/-! # The parts of a fold, by name

The fold of the check written with named parts, equal by definition to `fold`: its shows, its kept values and the new vectors. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable {κ : ℕ} {S α : Type} [AddCommGroup S] [Module Fq S]

/-- The value at `x` of the polynomial through entry `p` of the chunks. -/
def atF (K lo len : ℕ) (w : ℕ → Ext S) (mask : Ext S) (x : Ext Fq) (p : ℕ) : Ext S :=
  interp lo (K + 1 - lo) (fun c => chunk K len w mask c p) x
/-- The entries of each chunk. -/
def foldM (K lo len : ℕ) : ℕ := if lo = 0 then 1 else (len + K - 1) / K
/-- The place of a shown node. -/
def foldPos (K lo c : ℕ) : ℕ := if c < K then c - lo else c - lo - 1
/-- The shown nodes. -/
def foldShown (K lo : ℕ) : List ℕ := (List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)
/-- The fold's shows. -/
def foldShows (τ' : ℕ → S) (K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) : List (Show S) :=
  (foldShown K lo).flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
    prodShow ((List.range (foldM K lo len)).map fun p => (atF K lo len u a (.of ((c : ℕ) : Fq)) p,
      atF K lo len v b (.of ((c : ℕ) : Fq)) p)) (τ' (i + 16 * foldPos K lo c + kk)) kk
/-- The kept value at a shown node. -/
def foldHs (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ' : ℕ → S) (K lo i : ℕ) (o : List (Fin κ → Fq)) (c : ℕ) : Ext S :=
  fun kk => kept pub (τ' (i + 16 * foldPos K lo c + kk)) (o.getD (16 * foldPos K lo c + kk) 0)
/-- The values at all nodes: the kept ones, and at node `K` the claim less the others. -/
def foldHv (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ' : ℕ → S) (K lo i : ℕ) (z : Ext S) (o : List (Fin κ → Fq)) (c : ℕ) : Ext S :=
  if c = K then z - ∑ c' ∈ Ico 1 K, foldHs pub τ' K lo i o c' else foldHs pub τ' K lo i o c

theorem fold_eq (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ)
    (u v : ℕ → Ext S) (z : Ext S) (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) :
    fold g pub τ' f K lo a b i len u v z k = .show (foldShows τ' K lo a b i len u v) fun o =>
      .echo (coinPlan g τ' (i + 16 * (foldShown K lo).length) (.coin (f + 1)) fun r =>
        if IsNode lo (2 * K + 1 - 2 * lo) r then .stop else
          k (i + 16 * (foldShown K lo).length + coinShares g.κ) r (atF K lo len u a r) (atF K lo len v b r)
            (interp lo (2 * K + 1 - 2 * lo) (foldHv pub τ' K lo i z o) r)) := rfl

/-- Coordinate `k` of a product's show, at one point. -/
theorem prodShow_value_fq (ab : List (Ext Fq × Ext Fq)) (l : Fq) (k : Fin 16) :
    (prodShow ab l k).value = (ab.map fun p => p.1.mul p.2).sum k - l := by
  have key : ∀ ab : List (Ext Fq × Ext Fq),
      ((ab.flatMap fun p => (List.finRange 16).map fun i => ((if i ≤ k then 1 else 5 : Fq) • p.1 i, p.2 (k - i))).map
        fun q => q.1 * q.2).sum = (ab.map fun p => p.1.mul p.2).sum k := by
    intro ab
    induction ab with
    | nil => simp
    | cons p ab ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, Pi.add_apply]
      congr 1
  simp only [prodShow, Show.value, key]
  ring

/-- The first and second components of sixteen pairs. -/
def fstE (x : Ext (Fq × Fq)) : Ext Fq := fun k => (x k).1
def sndE (x : Ext (Fq × Fq)) : Ext Fq := fun k => (x k).2

theorem prodShow_value_pair (ab : List (Ext (Fq × Fq) × Ext (Fq × Fq))) (l : Fq × Fq) (k : Fin 16) :
    (prodShow ab l k).value = ((ab.map fun p => (fstE p.1).mul (fstE p.2)).sum k - l.1,
      (ab.map fun p => (sndE p.1).mul (sndE p.2)).sum k - l.2) := by
  have h1 := value_map_ringHom (RingHom.fst Fq Fq) (prodShow ab l k)
  have h2 := value_map_ringHom (RingHom.snd Fq Fq) (prodShow ab l k)
  rw [show (⇑(RingHom.fst Fq Fq) : Fq × Fq → Fq) = ⇑(LinearMap.fst Fq Fq Fq) from rfl, map_prodShow,
    prodShow_value_fq] at h1
  rw [show (⇑(RingHom.snd Fq Fq) : Fq × Fq → Fq) = ⇑(LinearMap.snd Fq Fq Fq) from rfl, map_prodShow,
    prodShow_value_fq] at h2
  refine Prod.ext ?_ ?_
  · have := h1.symm
    simp only [LinearMap.fst_apply, List.map_map] at this
    exact this
  · have := h2.symm
    simp only [LinearMap.snd_apply, List.map_map] at this
    exact this
end Hide
end GyreHelped.Engine
