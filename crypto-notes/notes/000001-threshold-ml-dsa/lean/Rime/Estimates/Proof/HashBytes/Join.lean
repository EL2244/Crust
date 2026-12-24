import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.Statement.Terms
import Rime.Model.FewerAttempts
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Shared.Games Common Rime.Estimates.Bound
theorem fit_at (G : Setting) (h : G.t ≤ G.n) (h' : 1 ≤ G.t) (e : G.W.C = ∅) (m : G.W.qRun = 0)
    (s : ∀ x c m rnd, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = none) : ∃ C' ld, Fit (G := G) C' ld := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.t - 1) (by simp; omega)
  have : ∃ i, i ∉ S := by
    by_contra c; push Not at c
    have := card_le_card (fun i _ => c i : (univ : Finset (Party G)) ⊆ S); simp at this; omega
  obtain ⟨i, hi⟩ := this
  obtain ⟨ld, hl⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := List.finRange G.n) (p := fun j => decide (j ∉ S)).2 ⟨i, by simp, by simpa⟩)
  exact ⟨⟨S, hS⟩, ld, by simp [Honest, e], by simp [e], hl, by simp [m], fun x c m r y h => by simp [s] at h⟩
def silent (n : ℕ) (h : 0 < n) (a b : ℕ) : World n := ⟨∅, ⟨0, h⟩, ⟨B a, Unit, Unit, fun _ => (0, ()), fun _ _ _ _ => none, fun _ _ _ _ => false⟩,
  ⟨B b, Unit, B b, fun _ => (0, ()), fun _ => true, fun _ _ => (0, 0), fun _ _ => 0⟩, fun _ _ _ _ => 0, 0, 0, 0, 0, 0⟩
end Rime.Estimates.Whole
