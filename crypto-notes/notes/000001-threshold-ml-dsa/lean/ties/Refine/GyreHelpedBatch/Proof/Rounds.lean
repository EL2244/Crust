import Refine.GyreHelpedBatch.Proof.Shows
import Refine.GyreHelped.Proof.Links
/-! # Rounds whose opened shows come first -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

instance : Inhabited shows.Show := ⟨⟨alloc.vec.Vec.new _, 0#u32, .Open⟩⟩
instance : Inhabited shows.Out := ⟨.Kept 0#u32⟩
theorem masks_len (τ : ℕ → Fq) : ∀ (v : List shows.Show) i, (masks τ i v).length = v.length
  | [], _ => rfl
  | s :: v, i => by unfold masks; split <;> simp [masks_len τ v]
theorem masks_at (τ : ℕ → Fq) : ∀ (v : List shows.Show) i t, t < v.length →
    (masks τ i v).getD t 0 = if v[t]!.kind = .Keep then τ (i + keptIn (v.take t)) else 0
  | s :: v, i, 0, _ => by unfold masks; split <;> simp_all [keptIn]
  | s :: v, i, t + 1, h => by
    unfold masks
    split <;> rename_i c <;> rw [List.getD_cons_succ, masks_at τ v _ t (by simpa using h)] <;>
      simp [keptIn, List.countP_cons, c, Nat.add_assoc, Nat.add_comm 1]
/-- The first m shows open, and the others are kept. -/
def Round (v : List shows.Show) (m n : ℕ) (x : ℕ → Show Fq) : Prop :=
  v.length = n ∧ ∀ t < n, IsShow v[t]! (x t) ∧ v[t]!.kind = if t < m then .Open else .Keep
theorem Round.kept {v m n x} (h : Round v m n x) : ∀ t ≤ n, keptIn (v.take t) = t - m
  | 0, _ => by simp [keptIn]
  | t + 1, ht => by
    have ih := h.kept t (by omega)
    have k := (h.2 t (by omega)).2
    have hl := h.1
    rw [getElem!_pos v t (by omega)] at k
    unfold keptIn at *
    rw [List.take_add_one, List.countP_append, ih, List.getElem?_eq_getElem (by omega)]
    split_ifs at k <;> simp [k] <;> omega
theorem Round.kept_all {v m n x} (h : Round v m n x) : keptIn v = n - m := by
  have := h.kept n le_rfl
  rwa [List.take_of_length_le h.1.le] at this
theorem Round.mask {v m n x} (h : Round v m n x) (τ i) {t} (ht : t < n) :
    (masks τ i v).getD t 0 = if t < m then 0 else τ (i + (t - m)) := by
  rw [masks_at τ v i t (h.1 ▸ ht), (h.2 t ht).2, h.kept t ht.le]
  split_ifs <;> simp_all
theorem Round.asks {v m n x} (h : Round v m n x) (τ i) {y : List (Show Fq)} (hy : y.length = n)
    (e : ∀ t (ht : t < y.length), y[t].pairs = (x t).pairs ∧ Small (x t).pairs ∧
      y[t].lin + (if t < m then 0 else τ (i + (t - m))) = (x t).lin) : Asks τ i v y := by
  have hl := h.1
  refine List.forall₂_iff_get.2 ⟨by simp [masks_len, hl, hy], fun t h1 h2 => ?_⟩
  obtain ⟨a, b, c⟩ := e t h2
  have m' := h.mask τ i (hy ▸ h2)
  have s := (h.2 t (by omega)).1
  rw [List.getD_eq_getElem _ _ (by rw [masks_len]; omega)] at m'
  rw [getElem!_pos v t (by omega)] at s
  simp only [List.get_eq_getElem, List.getElem_zip, m', a, c]
  exact ⟨s, b⟩
theorem Round.answers {κ} {pub : (Fin κ → Fq) →ₗ[Fq] Fq} {v m n x} (h : Round v m n x) {τ i o outs} (ho : o.length = n)
    (a : Answers pub τ i v o outs) : outs.length = n ∧ ∀ t < n,
      if t < m then ∃ w p, outs[t]! = .Opened w p ∧ Holds w.val (ofFn (o.getD t 0))
      else ∃ p, outs[t]! = .Kept p ∧ Is p (GyreHelped.Engine.kept pub (τ (i + (t - m))) (o.getD t 0)) := by
  have hl := h.1
  obtain ⟨l, g⟩ := List.forall₂_iff_get.1 a
  have l' : outs.length = n := by simpa [masks_len, hl, ho] using l.symm
  refine ⟨l', fun t ht => ?_⟩
  have := g t (by omega) (by omega)
  have m' := h.mask τ i ht
  have k := (h.2 t ht).2
  rw [List.getD_eq_getElem _ _ (by rw [masks_len]; omega)] at m'
  rw [getElem!_pos v t (by omega)] at k
  simp only [List.get_eq_getElem, List.getElem_zip, m', k] at this
  rw [getElem!_pos outs t (by omega), List.getD_eq_getElem _ _ (by omega)]
  by_cases c : t < m
  · simp only [c, if_true, reduceCtorEq, if_false] at this ⊢
    obtain ⟨w, p, a, b, _⟩ := this; exact ⟨w, p, a, b⟩
  · simp only [c, if_true, if_false] at this ⊢
    exact this
theorem at_one (t : Fq) (o : Fin 1 → Fq) : At 1 t o = o 0 := by simp [at_eq, laneBasis]
theorem take_push (l : List ℕ) (m k : ℕ) : (l ++ [k]).take m = if (l.take m).length < m then l.take m ++ [k] else l.take m := by
  rw [List.take_append, List.length_take]
  split_ifs with c
  · rw [List.take_of_length_le (l := [k]) (by simp; omega)]
  · rw [show m - l.length = 0 by omega]; simp
end Refine.GyreHelpedBatch
