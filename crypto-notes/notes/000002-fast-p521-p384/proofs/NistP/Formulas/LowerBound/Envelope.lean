import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Upper envelopes of lines, and their energy

The envelope of `0` and of lines with slopes in `ℕ` is a sum of hinges `max (x - s) 0`. A family of such envelopes, one for
each point of a curve, has an energy: the degree of the surface that a set of homogeneous values maps to.
-/
namespace NistP.LowerBound

/-- The sum of the hinges at the members of `M`. -/
noncomputable def rep (M : Multiset ℝ) (x : ℝ) : ℝ := (M.map fun s => max (x - s) 0).sum

@[simp] theorem rep_zero (x : ℝ) : rep 0 x = 0 := by simp [rep]
@[simp] theorem rep_cons (s : ℝ) (M : Multiset ℝ) (x : ℝ) : rep (s ::ₘ M) x = max (x - s) 0 + rep M x := by
  simp [rep]
theorem rep_add (M N : Multiset ℝ) (x : ℝ) : rep (M + N) x = rep M x + rep N x := by simp [rep]
theorem rep_replicate (n : ℕ) (s x : ℝ) : rep (Multiset.replicate n s) x = n * max (x - s) 0 := by
  simp [rep]

theorem rep_nonneg (M : Multiset ℝ) (x : ℝ) : 0 ≤ rep M x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih => rw [rep_cons]; positivity

theorem rep_sub_le (M : Multiset ℝ) {x y : ℝ} (h : x ≤ y) : rep M y - rep M x ≤ M.card * (y - x) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    have : max (y - s) 0 - max (x - s) 0 ≤ y - x := by
      rcases le_total (y - s) 0 with h1 | h1
      · rw [max_eq_right h1]; linarith [le_max_right (x - s) 0]
      · rw [max_eq_left h1]; linarith [le_max_left (x - s) 0]
    simp only [rep_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem continuous_rep (M : Multiset ℝ) : Continuous (rep M) := by
  induction M using Multiset.induction_on with
  | empty => exact continuous_const.congr fun x => (rep_zero x).symm
  | cons s M ih =>
    exact (((continuous_id.sub continuous_const).max continuous_const).add ih).congr fun x =>
      (rep_cons s M x).symm

theorem rep_of_ge {M : Multiset ℝ} {x : ℝ} (h : ∀ s ∈ M, s ≤ x) : rep M x = M.card * x - M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    rw [rep_cons, ih fun t ht => h t (Multiset.mem_cons_of_mem ht),
      max_eq_left (by linarith [h s (Multiset.mem_cons_self ..)])]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons]; ring

theorem rep_of_le {M : Multiset ℝ} {x : ℝ} (h : ∀ s ∈ M, x ≤ s) : rep M x = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    rw [rep_cons, ih fun t ht => h t (Multiset.mem_cons_of_mem ht),
      max_eq_right (by linarith [h s (Multiset.mem_cons_self ..)]), add_zero]

theorem exists_bounds (M : Multiset ℝ) : ∃ b : ℝ, ∀ s ∈ M, -b ≤ s ∧ s ≤ b := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons s M ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b |s|, fun t ht => ?_⟩
    have := le_max_left b |s|
    have := le_max_right b |s|
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · constructor <;> linarith [le_abs_self t, neg_abs_le t]
    · constructor <;> linarith [hb t ht]

/-- A line below the envelope with the top slope has an intercept of at least the sum of the corners. -/
theorem sum_le_of_line {M : Multiset ℝ} {o : ℝ} (h : ∀ x, M.card * x - o ≤ rep M x) : M.sum ≤ o := by
  obtain ⟨b, hb⟩ := exists_bounds M
  have := h b
  rw [rep_of_ge fun s hs => (hb s hs).2] at this
  linarith

theorem hinge_convex (s x δ : ℝ) : 2 * max (x - s) 0 ≤ max (x + δ - s) 0 + max (x - δ - s) 0 := by
  rcases le_total (x - s) 0 with h | h
  · rw [max_eq_right h]; linarith [le_max_right (x + δ - s) 0, le_max_right (x - δ - s) 0]
  · rw [max_eq_left h]; linarith [le_max_left (x + δ - s) 0, le_max_left (x - δ - s) 0]

theorem rep_convex (M : Multiset ℝ) (x δ : ℝ) : 2 * rep M x ≤ rep M (x + δ) + rep M (x - δ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih => simp only [rep_cons]; linarith [hinge_convex s x δ]

/-- The members of `M` are the corners of the envelope. -/
theorem mem_iff_corner {M : Multiset ℝ} {x : ℝ} :
    x ∈ M ↔ ∀ δ > 0, 2 * rep M x < rep M (x + δ) + rep M (x - δ) := by
  constructor
  · intro h δ hδ
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem h
    simp only [rep_cons]
    rw [sub_self, max_self, add_sub_cancel_left, max_eq_left hδ.le]
    linarith [rep_convex N x δ, le_max_right (x - δ - x) 0]
  · intro h
    by_contra hx
    suffices ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → rep M (x + δ) + rep M (x - δ) = 2 * rep M x by
      obtain ⟨δ, hδ, e⟩ := this
      linarith [h δ hδ, e δ hδ le_rfl]
    clear h
    induction M using Multiset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | cons s M ih =>
      obtain ⟨δ₀, h₀, e⟩ := ih fun h => hx (Multiset.mem_cons_of_mem h)
      have hs : x - s ≠ 0 := fun h => hx (by rw [sub_eq_zero.1 h]; exact Multiset.mem_cons_self ..)
      refine ⟨min δ₀ |x - s|, lt_min h₀ (abs_pos.2 hs), fun δ hδ hle => ?_⟩
      have e' := e δ hδ (hle.trans (min_le_left ..))
      have hle' := hle.trans (min_le_right ..)
      simp only [rep_cons]
      rcases le_total 0 (x - s) with h | h
      · rw [abs_of_nonneg h] at hle'
        rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [abs_of_nonpos h] at hle'
        rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]; linarith

theorem rep_map_min_of_le (M : Multiset ℝ) {x x₀ : ℝ} (h : x ≤ x₀) :
    rep (M.map fun s => min s x₀) x = rep M x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    rw [Multiset.map_cons, rep_cons, rep_cons, ih]
    rcases le_total s x₀ with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', max_eq_right (by linarith), max_eq_right (by linarith)]

/-- A line of the top slope or steeper is added to an envelope. -/
theorem exists_rep_max (M : Multiset ℝ) {w : ℕ} (hw : M.card ≤ w) (h0 : 0 < w) (o : ℝ) :
    ∃ N : Multiset ℝ, N.card = w ∧ ∀ x, rep N x = max (rep M x) (w * x - o) := by
  have hw' : (M.card : ℝ) ≤ w := by exact_mod_cast hw
  have h0' : (1 : ℝ) ≤ w := by exact_mod_cast h0
  by_cases hc : ∃ x₁, rep M x₁ ≤ w * x₁ - o
  swap
  · push Not at hc
    have : M.card = w := by
      by_contra hne
      have hlt : (M.card : ℝ) + 1 ≤ w := by exact_mod_cast lt_of_le_of_ne hw hne
      obtain ⟨b, hb⟩ := exists_bounds M
      have h1 := hc (max (max b 0) (o - M.sum))
      have l1 := le_max_left (max b 0) (o - M.sum)
      have l2 := le_max_right (max b 0) (o - M.sum)
      rw [rep_of_ge fun s hs => (hb s hs).2.trans ((le_max_left b 0).trans l1)] at h1
      nlinarith [le_max_right b 0]
    exact ⟨M, this, fun x => (max_eq_left (hc x).le).symm⟩
  obtain ⟨x₁, h₁⟩ := hc
  obtain ⟨x₀, h₀⟩ : ∃ x₀, w * x₀ - o - rep M x₀ = 0 := by
    have cont : Continuous fun x : ℝ => w * x - o - rep M x :=
      ((continuous_const.mul continuous_id).sub continuous_const).sub (continuous_rep M)
    refine intermediate_value_univ (-|o|) x₁ cont ⟨?_, by linarith⟩
    have := rep_nonneg M (-|o|)
    nlinarith [abs_nonneg o, neg_abs_le o]
  have mono : ∀ {x y : ℝ}, x ≤ y → w * x - rep M x ≤ w * y - rep M y := fun {x y} h => by
    nlinarith [rep_sub_le M h]
  have hcard : (M.map (fun s => min s x₀) + Multiset.replicate (w - M.card) x₀).card = w := by
    simp; omega
  have low : ∀ x ≤ x₀, rep (M.map (fun s => min s x₀) + Multiset.replicate (w - M.card) x₀) x = rep M x :=
    fun x h => by
      rw [rep_add, rep_map_min_of_le M h, rep_replicate, max_eq_right (by linarith), mul_zero, add_zero]
  refine ⟨_, hcard, fun x => ?_⟩
  rcases le_total x x₀ with h | h
  · rw [low x h, max_eq_left (by linarith [mono h])]
  · have all : ∀ s ∈ M.map (fun s => min s x₀) + Multiset.replicate (w - M.card) x₀, s ≤ x₀ := fun s hs => by
      rcases Multiset.mem_add.1 hs with hs | hs
      · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hs
        exact min_le_right ..
      · exact (Multiset.eq_of_mem_replicate hs).le
    have e := low x₀ le_rfl
    rw [rep_of_ge all, hcard] at e
    rw [rep_of_ge fun s hs => (all s hs).trans h, hcard, max_eq_right (by linarith [mono h])]
    linarith

/-- At its own corners the new envelope is the old one. -/
theorem rep_eq_of_mem {M N : Multiset ℝ} {w o : ℝ} (h : ∀ x, rep N x = max (rep M x) (w * x - o)) {s : ℝ}
    (hs : s ∈ N) : rep N s = rep M s := by
  rw [h]
  by_contra hne
  have hlt : rep M s < w * s - o := by
    by_contra hle
    exact hne (max_eq_left (not_lt.1 hle))
  have cont : Continuous fun x : ℝ => w * x - o - rep M x :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub (continuous_rep M)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const cont) s
    (show (0 : ℝ) < w * s - o - rep M s by linarith)
  have p : (0 : ℝ) < w * (s + δ / 2) - o - rep M (s + δ / 2) :=
    hb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
  have q : (0 : ℝ) < w * (s - δ / 2) - o - rep M (s - δ / 2) :=
    hb (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)
  have := mem_iff_corner.1 hs (δ / 2) (by linarith)
  rw [h, h, h, max_eq_right hlt.le, max_eq_right (by linarith), max_eq_right (by linarith)] at this
  linarith

/-- If the new line is steeper, it gives the sum of the corners. -/
theorem sum_eq_of_lt {M N : Multiset ℝ} {o : ℝ} (h : ∀ x, rep N x = max (rep M x) (N.card * x - o))
    (hlt : M.card < N.card) : N.sum = o := by
  refine le_antisymm (sum_le_of_line fun x => (h x).symm ▸ le_max_right ..) ?_
  obtain ⟨b, hb⟩ := exists_bounds (M + N)
  have hlt' : (M.card : ℝ) + 1 ≤ N.card := by exact_mod_cast hlt
  obtain ⟨x, l0, l1, l2⟩ : ∃ x, 0 ≤ x ∧ b ≤ x ∧ o - M.sum ≤ x :=
    ⟨max 0 (max b (o - M.sum)), le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  have e := h x
  rw [rep_of_ge fun s hs => (hb s (Multiset.mem_add.2 (.inr hs))).2.trans l1,
    rep_of_ge fun s hs => (hb s (Multiset.mem_add.2 (.inl hs))).2.trans l1,
    max_eq_right (by nlinarith)] at e
  linarith

theorem eq_zero_of_rep {M : Multiset ℝ} (h : ∀ x, rep M x = M.card * max x 0) : ∀ s ∈ M, s = 0 := by
  intro s hs
  by_contra hne
  have := mem_iff_corner.1 hs |s| (abs_pos.2 hne)
  rw [h, h, h] at this
  rcases le_total 0 s with h' | h'
  · rw [abs_of_nonneg h', sub_self, max_self, max_eq_left h', max_eq_left (by linarith)] at this
    linarith
  · rw [abs_of_nonpos h', add_neg_cancel, max_self, max_eq_right h', max_eq_right (by linarith)] at this
    linarith

/-! ## The pairing at one point -/

/-- The local pairing of two envelopes. -/
noncomputable def loc (M N : Multiset ℝ) : ℝ := -(N.map fun t => (M.map fun s => min s t).sum).sum

theorem loc_comm (M N : Multiset ℝ) : loc M N = loc N M := by
  rw [loc, loc, Multiset.sum_map_sum_map]
  simp only [min_comm]

theorem loc_eq (M N : Multiset ℝ) : loc M N = (N.map (rep M)).sum - M.card * N.sum := by
  have one : ∀ t, (M.map fun s => min s t).sum = M.card * t - rep M t := fun t => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons s M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, rep_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      rcases le_total s t with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  simp only [loc, one]
  induction N using Multiset.induction_on with
  | empty => simp
  | cons t N ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith

/-- The corners of `x ↦ rep M (D x - c)`. -/
noncomputable def pull (D : ℕ) (c : ℝ) (M : Multiset ℝ) : Multiset ℝ := D • M.map fun s => (s + c) / D

theorem card_pull (D : ℕ) (c : ℝ) (M : Multiset ℝ) : (pull D c M).card = D * M.card := by simp [pull]

theorem sum_map_pull (D : ℕ) (c : ℝ) (M : Multiset ℝ) (f : ℝ → ℝ) :
    ((pull D c M).map f).sum = D * (M.map fun s => f ((s + c) / D)).sum := by
  rw [pull, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_map, nsmul_eq_mul]; rfl

theorem rep_pull {D : ℕ} (hD : 0 < D) (c : ℝ) (M : Multiset ℝ) (x : ℝ) :
    rep (pull D c M) x = rep M (D * x - c) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [rep, sum_map_pull, rep, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun s _ => ?_
  rw [mul_max_of_nonneg _ _ hD'.le, mul_zero]
  congr 1
  field_simp; ring

theorem sum_pull {D : ℕ} (hD : 0 < D) (c : ℝ) (M : Multiset ℝ) : (pull D c M).sum = M.sum + M.card * c := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have := sum_map_pull D c M id
  rw [Multiset.map_id] at this
  rw [this, ← Multiset.sum_map_mul_left]
  simp only [id, mul_div_cancel₀ _ hD', Multiset.sum_map_add]
  simp

theorem loc_pull {D : ℕ} (hD : 0 < D) (c : ℝ) (M : Multiset ℝ) :
    loc (pull D c M) (pull D c M) = D * loc M M - D * M.card ^ 2 * c := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [loc_eq, loc_eq, sum_map_pull, sum_pull hD, card_pull]
  simp only [rep_pull hD, mul_div_cancel₀ _ hD', add_sub_cancel_right]
  push_cast; ring

end NistP.LowerBound
