import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Keys.Misses
/-! # Indicators of slots and covers lie on polynomials -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Polynomial Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

namespace OnCurve
variable {R : Type} [CommRing R] {x : ℕ → R} {a : R} {S d : ℕ} {y : ℕ → R} {v : R}
theorem line (x : ℕ → R) (a : R) (S : ℕ) (c u : R) : OnCurve x a S 1 (fun j => (x j - c) * u) ((a - c) * u) :=
  mul_right (sub ⟨X, natDegree_X_le, eval_X, fun _ _ => eval_X⟩ (const x a S 1 c)) u
theorem prod {ι : Type} (s : Finset ι) {f : ι → ℕ → R} {e : ι → R} (h : ∀ i ∈ s, OnCurve x a S 1 (f i) (e i)) :
    OnCurve x a S s.card (fun j => ∏ i ∈ s, f i j) (∏ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const x a S 0 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (by simp)).mul (ih fun k hk => h k (by simp [hk]))).mono (by omega)
theorem elsewhere (h : OnCurve x a S d y v) (b : R) : ∃ u, OnCurve x b S d y u := by
  obtain ⟨g, h1, -, h3⟩ := h
  exact ⟨_, g, h1, rfl, h3⟩
/-- The lanes of some lists, end to end. -/
theorem flat {ι : Type} (L : List ι) {f : ℕ → ι → List R} {e : ι → List R}
    (h : ∀ p ∈ L, (∀ j ∈ members S, (f j p).length = (e p).length) ∧ ∀ i, OnCurve x a S d (fun j => (f j p).getD i 0) ((e p).getD i 0)) (l : ℕ) :
    OnCurve x a S d (fun j => (L.flatMap (f j)).getD l 0) ((L.flatMap e).getD l 0) := by
  induction L generalizing l with
  | nil => simpa using zero x a S d
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := h p (by simp)
    simp only [List.flatMap_cons]
    by_cases c : l < (e p).length
    · rw [List.getD_append _ _ _ _ c]
      exact (h2 l).congr (fun j hj => (List.getD_append _ _ _ _ (h1 j hj ▸ c)).symm) rfl
    · rw [List.getD_append_right _ _ _ _ (not_lt.1 c)]
      exact (ih (fun p hp => h p (by simp [hp])) _).congr
        (fun j hj => by rw [List.getD_append_right _ _ _ _ (h1 j hj ▸ not_lt.1 c), h1 j hj]) rfl

variable {κ n s : ℕ} {b : ℕ → R}
/-- The values of all slots, joined by the indicators. -/
theorem packed {z : ℕ → ℕ → R} {τ : ℕ → R} (hb : ∀ t < κ, t ≠ s → IsUnit (b s - b t)) (hs : s < κ)
    (h : ∀ t < κ, OnCurve x (b t) S d (z t) (τ t)) :
    OnCurve x (b s) S (κ - 1 + d) (fun j => ∑ t ∈ range κ, indicator κ b t (x j) * z t j) (τ s) := by
  have ind (t : ℕ) (ht : t < κ) : OnCurve x (b s) S (κ - 1) (fun j => indicator κ b t (x j)) (indicator κ b t (b s)) := by
    have := prod ((range κ).erase t) fun u _ => line x (b s) S (b u) (Ring.inverse (b t - b u))
    rwa [card_erase_of_mem (mem_range.2 ht), card_range] at this
  have each (t : ℕ) (ht : t ∈ range κ) :
      OnCurve x (b s) S (κ - 1 + d) (fun j => indicator κ b t (x j) * z t j) (if t = s then τ s else 0) := by
    have ht := mem_range.1 ht
    split
    · subst t
      refine ((ind s hs).mul (h s hs)).congr (fun _ _ => rfl) ?_
      rw [indicator, prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (hb u (mem_range.1 (mem_of_mem_erase hu)) (ne_of_mem_erase hu)), one_mul]
    · rename_i ne
      obtain ⟨u, hu⟩ := (h t ht).elsewhere (b s)
      refine ((ind t ht).mul hu).congr (fun _ _ => rfl) ?_
      rw [indicator, prod_eq_zero (mem_erase.2 ⟨Ne.symm ne, mem_range.2 hs⟩) (by rw [sub_self, zero_mul]), zero_mul]
  simpa [hs] using sum (range κ) each
/-- The word of a set of κ + 1 holders vanishes on all slots. -/
theorem word {B : ℕ} (hs : s < κ) (hB : members B ⊆ range n) (hc : (members B).card = κ + 1) :
    OnCurve x (b s) S (n - 1) (fun j => coverWord n κ x b B j) 0 := by
  have h1 := prod (range κ) fun u _ => line x (b s) S (b u) 1
  have h2 := prod (range n \ members B) fun u _ => line x (b s) S (x u) 1
  have := card_le_card hB
  rw [card_range] at h1 this
  rw [card_sdiff_of_subset hB, card_range] at h2
  refine ((h1.mul h2).mono (by omega)).congr (fun j _ => by simp [coverWord]) ?_
  rw [prod_eq_zero (mem_range.2 hs) (by rw [sub_self, zero_mul]), zero_mul]
end OnCurve

theorem sum_places {M : Type} [AddCommMonoid M] (l : List ℕ) (f : ℕ → M) : ∑ b ∈ range l.length, f l[b]! = (l.map f).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, List.map_append, List.sum_append, ← ih]
    congr 1
    · exact sum_congr rfl fun b hb => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (mem_range.1 hb)]
    · simp
theorem sum_filter_zero {M : Type} [AddCommMonoid M] (l : List ℕ) (p : ℕ → Bool) (f : ℕ → M) (h : ∀ a ∈ l, p a = false → f a = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun b hb => h b (by simp [hb])
    cases e : p a
    · simp [e, this, h a (by simp) e]
    · simp [e, this]

/-- The covers of all holders lie on one polynomial of degree under n that vanishes on all slots. -/
theorem covers_curve {R : Type} [CommRing R] {t : keys.Terms} {k : ℕ → keys.Keys} (x b : ℕ → R) {S s : ℕ} (hS : S < 2 ^ t.n.val)
    (hk : ∀ j < t.n.val, Fit (k j) ∧ (k j).terms = t ∧ (k j).me.val = j) (hs : s < t.slots.val) (W : ℕ → R) :
    OnCurve x (b s) S (t.n.val - 1) (fun j => ∑ c ∈ range (k j).crews.val.length,
      W (nats (k j).crews.val)[c]! * coverWord t.n.val t.slots.val x b (nats (k j).crews.val)[c]! j) 0 := by
  have := OnCurve.list_sum (x := x) (a := b s) (S := S) (d := t.n.val - 1) (covers t)
    (f := fun B j => W B * coverWord t.n.val t.slots.val x b B j) (e := fun _ => 0) fun B hB => by
      obtain ⟨h1, -, i, h2, h3⟩ := mem_covers.1 hB
      have c := h3.1
      rw [card_erase_of_mem h2] at c
      have := card_pos.2 ⟨i, h2⟩
      simpa using (OnCurve.word (x := x) (b := b) (S := S) hs (members_subset h1) (by omega)).mul_left (W B)
  refine this.congr (fun j hj => ?_) (by simp)
  have hj := lt_of_member hS hj
  obtain ⟨fit, e, me⟩ := hk j hj
  rw [← nats_length, sum_places _ fun B => W B * coverWord t.n.val t.slots.val x b B j, fit.crews, e, me, coversOf, sum_filter_zero]
  intro B _ hB
  rw [coverWord, prod_eq_zero (i := j) (s := range t.n.val \ members B) (by simp [mem_members, hj, hB]) (sub_self _), mul_zero, mul_zero]

end Refine.SeedEngine.Batch
