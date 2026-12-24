import Refine.Nunatak.Proof.Check.Parts
import Nunatak.Engine.Proof.Check.HidesTop
import Nunatak.Engine.Proof.Check.Complete
/-! # An honest prover's messages are read back, and pass the test -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (Holds test pair₁ pair₂ level given₂ Sent posOf_sent claimAt_congr_sent takeAt_sharesL_congr
  width_pos complete)

theorem chunk {α : Type} (g : ℕ → List α) {s : ℕ} (h : ∀ q, (g q).length = s) : ∀ n, ((List.range n).flatMap g).length = s * n ∧
    ∀ p < n, (((List.range n).flatMap g).drop (s * p)).take s = g p
  | 0 => by simp
  | n + 1 => by
    obtain ⟨a, b⟩ := chunk g h n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, a, h, Nat.mul_succ], fun p hp => ?_⟩
    by_cases e : p = n
    · rw [e, List.drop_left' a, List.take_of_length_le (h n).le]
    · have : s * p + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), b p (by omega)]
/-- V₂'s pair reads the counted places of the messages alone. -/
theorem pair₂_congr {pr : List ℕ} {v l : ℕ → R.K} {w pv pts} {m m' : Fin 5 → ℕ → R.E}
    (h : ∀ i : Fin 5, ∀ p < count pr.sum i, m i p = m' i p) :
    pair₂ R.φ R.nd pr v l w m pv pts = pair₂ R.φ R.nd pr v l w m' pv pts := by
  have g (k : ℕ) (hk : k < 5) (y : ℕ) (hy : Sent pr.sum k y) : given₂ pr.sum m k y = given₂ pr.sum m' k y := by
    simp only [given₂, dif_pos hk]; exact h ⟨k, hk⟩ _ (posOf_sent _ _ _ hy).1
  have := width_pos pr.sum 4
  unfold pair₂ Nunatak.Engine.Check.pairOf
  rw [claimAt_congr_sent _ _ _ _ _ pts 4 fun k hk => g k (by omega)]
  exact Prod.ext rfl (takeAt_sharesL_congr _ _ 0 _ (by omega) (by omega) _
    (fun y hy e => g 4 (by omega) y ⟨(mem_Icc.1 hy).2, e⟩) _)
variable (L : Laws fi R)
include L
theorem read_message (n k : ℕ) (vals : ℕ → R.E) : Readable (R := R) n k (message n vals k) ∧
    ∀ p < count n k, readVals (message n vals k) p = vals p := by
  obtain ⟨a, b⟩ := chunk (fun p => R.enc (vals p)) (fun _ => (L.code _).1) (count n k)
  refine ⟨⟨a, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [message, b p hp, (L.code _).2]; simp
  · rw [readVals, message, b p hp, (L.code _).2]; rfl
theorem honest_test {pr : List ℕ} {u v l₁ l₂ : List B} {C : Coins R} {st} {m : Fin 5 → ℕ → R.E} (cap : pr.sum ≤ 2 ^ 24)
    (h : Holds pr (tab R u) (tab R v) (tab R l₁) (tab R l₂))
    (e : ∀ i : Fin 5, ∀ p < count pr.sum i, m i p = levelVals R pr u v C st i p) :
    test (pair₁ R.φ R.nd pr (tab R u) (tab R l₁) C.w st C.pts) (pair₂ R.φ R.nd pr (tab R v) (tab R l₂) C.w m C.v0 C.pts) := by
  rw [pair₂_congr e]
  exact complete R.φ R.nd L.nodes pr (fits cap) _ _ _ _ h C.w st C.v0 C.pts

end Refine.Nunatak.Check
