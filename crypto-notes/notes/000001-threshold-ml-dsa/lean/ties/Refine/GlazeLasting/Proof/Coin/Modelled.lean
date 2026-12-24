import Refine.GlazeLasting.Statement.Modelled
import Refine.GlazeLasting.Proof.Coin.Pure
/-! # The formulas are those of the program -/
noncomputable section
namespace Refine.GlazeLasting
open Glaze (F) 
open Finset

theorem getD_map {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] (φ : M →ₗ[F] N) (l : List M) (j) :
    (l.map φ).getD j 0 = φ (l.getD j 0) := by
  rw [← map_zero φ, List.getD_map]
/-- The value of a formula on the atoms a. -/
def evalAt (A : ℕ) (a : ℕ → F) : (ℕ → F) →ₗ[F] F := ∑ i ∈ range A, a i • LinearMap.proj i
theorem evalAt_apply (A a f) : evalAt A a f = ∑ i ∈ range A, f i * a i := by simp [evalAt, LinearMap.sum_apply, mul_comm]
namespace Layout
variable (L : Layout) (far : ℕ) (q t : ℕ → F)
theorem start_atoms {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) : L.start a q = L.start a' q := by
  have e : a L.one = a' L.one := h _ (by unfold atoms; omega)
  unfold start
  rw [e, List.map_congr_left (g := fun i => (L.bitCell i, (Coin.oneHalf * (Glaze.Lasting.root (q i))⁻¹) • a' i + Coin.oneHalf • a' L.one))
    fun i hi => by rw [h i (by have := List.mem_range.1 hi; unfold atoms one squares; omega)]]
theorem cells_atoms {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) {r} (hr : r ≤ L.rounds) : L.cells far a q t r = L.cells far a' q t r := by
  induction r with
  | zero => exact L.start_atoms q h
  | succ r ih =>
    rw [cells, cells, ih (by omega)]
    unfold take
    refine List.foldl_ext _ _ _ fun c x hx => ?_
    have := List.snd_lt_of_mem_zipIdx hx
    rw [L.length_round far hr] at this
    have := served_le (L := L) (r + 1); rw [served_succ hr] at this
    dsimp only
    rw [h L.one (by unfold atoms; omega), h (L.sources + _) (by unfold atoms one squares; omega), h (L.one + 1 + _) (by unfold atoms; omega)]
theorem opens_atoms {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) {r} (hr : r ≤ L.rounds) : L.opens far a q t r = L.opens far a' q t r := by
  have e := L.opens_length far a q t r
  have := served_each hr
  unfold opens at *
  rw [L.cells_atoms far q t h hr]
  refine List.map_congr_left fun x hx => ?_
  have := List.snd_lt_of_mem_zipIdx hx
  simp only [List.length_map, List.length_zipIdx] at e
  dsimp only
  rw [h _ (by unfold atoms one squares; omega)]
end Layout

theorem Program.modelled : Program.Modelled := by
  intro L far q t _
  refine ⟨fun n a r j => ?_, fun a h1 h2 o => ?_⟩
  · let A : ℕ → Fin n → F := fun x i => a i x
    have e (i) : L.opens far (a i) q t r = (L.opens far A q t r).map (LinearMap.proj i : (Fin n → F) →ₗ[F] F) :=
      L.opens_map (LinearMap.proj i : (Fin n → F) →ₗ[F] F) far A q t r
    have e' : L.opens far (∑ i, a i) q t r = (L.opens far A q t r).map (∑ i, LinearMap.proj i : (Fin n → F) →ₗ[F] F) := by
      rw [← L.opens_map]; congr 1; funext x; simp [A, LinearMap.sum_apply]
    simp only [e, e', getD_map, LinearMap.sum_apply]
  · have e : (List.range (L.rounds + 1)).flatMap (L.opens far a q t) = (L.formulas far q t).map (evalAt L.atoms a) := by
      rw [Layout.formulas, List.map_flatMap]
      refine List.flatMap_congr fun r hr => ?_
      rw [← L.opens_map]
      refine L.opens_atoms far q t (fun i hi => ?_) (by have := List.mem_range.1 hr; omega)
      simp [evalAt_apply, Pi.single_apply, hi]
    have lt : o.val < (L.formulas far q t).length := by rw [L.formulas_length]; exact o.2
    rw [e, getElem!_pos _ _ (by simpa using lt), List.getElem_map, ← getElem!_pos (L.formulas far q t) _ lt, evalAt_apply]
    simp only [Glaze.Lasting.Coin.truth, Glaze.Lasting.Coin.rest, Layout.coin, Layout.number, Fintype.sum_sum_type, univ_unique, sum_singleton]
    generalize (L.formulas far q t)[o.val]! = f
    rw [Layout.atoms, sum_range_add, sum_range_succ, h1, Layout.one, sum_range_succ, Layout.squares, sum_range_add, ← Layout.squares, ← Layout.one,
      sum_congr (s₁ := range L.masks) (f := fun m => f (L.one + 1 + m) * a (L.one + 1 + m)) rfl fun m hm => by rw [h2 m (mem_range.1 hm)], Fin.sum_univ_eq_sum_range (fun m => f (L.one + 1 + m) * a (L.sources + m) ^ 2),
      Fin.sum_univ_eq_sum_range (fun m => f m * a m), Fin.sum_univ_eq_sum_range (fun m => f (L.sources + m) * a (L.sources + m))]
    ring

end Refine.GlazeLasting
