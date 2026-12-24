import RimeCapped.Levers.Statement.Rows
import Common.Tools.ChallengeMoment
/-! # Challenges that vanish on fixed places: their number, and the mean of the squares of the autocorrelation -/
noncomputable section
namespace RimeCapped.Levers.Share
open Classical Finset Function Common
open Common.Challenge (mem_ball sum_ball_prod)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball
variable {F : Finset (Fin 256)} {w : ℕ} {d : Challenge}

/-- The challenges of weight w that vanish on F. -/
def rests (F : Finset (Fin 256)) (w : ℕ) : Finset Challenge := {d ∈ Challenge.ball w | ∀ i ∈ F, d i = 0}
theorem card_rests (F : Finset (Fin 256)) (w : ℕ) : (#(rests F w) : ℝ) = Nat.choose (256 - #F) w * 2 ^ w := by
  have h := sum_ball_prod w fun k j => if k ∈ F then (if j = 0 then 1 else 0) else 1
  have l (c : Challenge) : (∏ k, if k ∈ F then (if c k = 0 then (1 : ℝ) else 0) else 1) = if ∀ i ∈ F, c i = 0 then 1 else 0 := by
    rw [Fintype.prod_ite_mem, prod_boole]; congr
  have r (S : Finset (Fin 256)) (hS : S ∈ powersetCard w univ) :
      (∏ k, if k ∈ S then (if k ∈ F then (if (-1 : ℤ) = 0 then (1 : ℝ) else 0) else 1) + (if k ∈ F then (if (1 : ℤ) = 0 then (1 : ℝ) else 0) else 1)
        else if k ∈ F then (if (0 : ℤ) = 0 then (1 : ℝ) else 0) else 1) = if S ⊆ Fᶜ then 2 ^ w else 0 := by
    by_cases c : S ⊆ Fᶜ
    · rw [if_pos c, ← (mem_powersetCard.1 hS).2, ← prod_const, ← Fintype.prod_ite_mem S fun _ => (2 : ℝ)]
      refine prod_congr rfl fun k _ => ?_
      by_cases a : k ∈ S
      · have : k ∉ F := mem_compl.1 (c a)
        simp [a, this, one_add_one_eq_two]
      · simp [a]
    · rw [if_neg c]
      obtain ⟨k, a, b⟩ := not_subset.1 c
      exact prod_eq_zero (mem_univ k) (by simp [a, not_not.1 (mt mem_compl.2 b)])
  rw [sum_congr rfl fun c _ => l c, sum_congr rfl r, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    show {S ∈ powersetCard w (univ : Finset (Fin 256)) | S ⊆ Fᶜ} = powersetCard w Fᶜ from Finset.ext fun S => by simp [mem_powersetCard, and_comm],
    card_powersetCard, card_compl, Fintype.card_fin] at h
  exact h

/-- The sign at the place k is changed. -/
def turned (k : Fin 256) (d : Challenge) : Challenge := update d k (-d k)
theorem turned_turned (k : Fin 256) (d : Challenge) : turned k (turned k d) = d := by simp [turned]
theorem turned_mem (k : Fin 256) (h : d ∈ rests F w) : turned k d ∈ rests F w := by
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨h3, h4⟩ := mem_ball.1 h1
  have z (i) : turned k d i = 0 ↔ d i = 0 := by
    by_cases e : i = k
    · subst e; simp [turned]
    · rw [turned, update_of_ne e]
  refine mem_filter.2 ⟨mem_ball.2 ⟨fun i => ?_, h4 ▸ congrArg card (filter_congr fun i _ => not_congr (z i))⟩, fun i hi => (z i).2 (h2 i hi)⟩
  by_cases e : i = k
  · subst e; have := h3 i; simp only [turned, update_self]; omega
  · rw [turned, update_of_ne e]; exact h3 i
/-- A value that changes sign with one coefficient sums to zero. -/
theorem sum_odd (k : Fin 256) {φ : Challenge → ℤ} (h : ∀ d, φ (turned k d) = -φ d) : ∑ d ∈ rests F w, φ d = 0 := by
  have e : ∑ d ∈ rests F w, φ (turned k d) = ∑ d ∈ rests F w, φ d :=
    sum_nbij' (turned k) (turned k) (fun _ => turned_mem k) (fun _ => turned_mem k) (fun d _ => turned_turned k d) (fun d _ => turned_turned k d)
      fun _ _ => rfl
  simp only [h, sum_neg_distrib] at e
  omega
theorem cross {i j j' : Fin 256} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 127) (ne : j ≠ j') :
    ∑ d ∈ rests F w, d j * d (j + i) * (d j' * d (j' + i)) = 0 := by
  have step (a : Fin 256) : a + i ≠ a := fun e => by have := congrArg Fin.val e; rw [Fin.val_add] at this; omega
  by_cases c : j = j' + i
  · have two : j + i ≠ j' := fun e => by
      have := congrArg Fin.val e; rw [c, Fin.val_add, Fin.val_add] at this; omega
    refine sum_odd j' fun d => ?_
    simp only [turned, update_self, update_of_ne ne, update_of_ne two, update_of_ne (step j')]; ring
  · refine sum_odd j fun d => ?_
    simp only [turned, update_self, update_of_ne ne.symm, update_of_ne (Ne.symm c), update_of_ne (step j)]; ring

/-- Pairs of places at the distances 1 to 127 are at most half of all pairs. -/
theorem pairs_le {u : Fin 256 → ℤ} (h0 : ∀ j, u j * u j = u j) (hw : ∑ j, u j = w) :
    2 * ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, ∑ j, u j * u (j + i) ≤ w ^ 2 - w := by
  let T (i : Fin 256) := ∑ j, u j * u (j + i)
  have pos (j) : 0 ≤ u j := h0 j ▸ mul_self_nonneg _
  have all : ∑ i, T i = w ^ 2 := by
    rw [sum_comm, sq, ← hw, sum_mul]
    exact sum_congr rfl fun j _ => by rw [← mul_sum]; exact congrArg _ (Equiv.sum_comp (Equiv.addLeft j) u)
  have back (i) : T (-i) = T i := by
    exact (Equiv.sum_comp (Equiv.addRight i) fun j => u j * u (j + -i)).symm.trans (sum_congr rfl fun j _ => by simp [mul_comm])
  have zero : T 0 = w := by simp only [T, add_zero, h0, hw]
  set L : Finset (Fin 256) := {i | 1 ≤ i.val ∧ i.val ≤ 127}
  have neg (i : Fin 256) (hi : i ∈ L) : (-i).val = 256 - i.val := by
    have := (mem_filter.1 hi).2; rw [Fin.val_neg']; omega
  have other : ∑ i ∈ L.image Neg.neg, T i = ∑ i ∈ L, T i := by rw [sum_image fun _ _ _ _ e => neg_injective e]; simp only [back]
  have apart : Disjoint L (L.image Neg.neg) := disjoint_left.2 fun i hi hi' => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi'
    have := neg a ha; have := (mem_filter.1 ha).2; have := (mem_filter.1 hi).2; omega
  have out : (0 : Fin 256) ∉ L ∪ L.image Neg.neg := fun c => by
    rcases mem_union.1 c with c | c
    · exact absurd (mem_filter.1 c).2.1 (by simp)
    · obtain ⟨a, ha, e⟩ := mem_image.1 c
      have := neg a ha; have := (mem_filter.1 ha).2; rw [e] at *; simp at *; omega
  have := sum_le_sum_of_subset_of_nonneg (f := T) (subset_univ (insert 0 (L ∪ L.image Neg.neg))) fun i _ _ =>
    sum_nonneg fun j _ => mul_nonneg (pos _) (pos _)
  rw [sum_insert out, sum_union apart, other, zero, all] at this
  show 2 * ∑ i ∈ L, T i ≤ _
  linarith
/-- The squares of the autocorrelation at 1 to 127. -/
def squares (d : Challenge) : ℤ := ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, auto d i ^ 2
theorem sum_squares : 2 * ∑ d ∈ rests F w, squares d ≤ #(rests F w) * ((w : ℤ) ^ 2 - w) := by
  have one (i : Fin 256) (hi : i ∈ ({i | 1 ≤ i.val ∧ i.val ≤ 127} : Finset (Fin 256))) :
      ∑ d ∈ rests F w, auto d i ^ 2 = ∑ d ∈ rests F w, ∑ j, d j ^ 2 * d (j + i) ^ 2 := by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    simp only [auto, sq, sum_mul_sum]
    rw [sum_comm, sum_comm (s := rests F w)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, sum_eq_single j (fun j' _ ne => ?_) fun c => absurd (mem_univ j) c]
    · exact sum_congr rfl fun d _ => by split_ifs <;> ring
    · rw [sum_congr rfl fun d _ => (by ring : _ = (if j.val + i.val < 256 then 1 else -1) * (if j'.val + i.val < 256 then 1 else -1) *
        (d j * d (j + i) * (d j' * d (j' + i)))), ← mul_sum, cross h1 h2 ne.symm, mul_zero]
  unfold squares
  rw [sum_comm, sum_congr rfl one, sum_comm, mul_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  obtain ⟨h3, h4⟩ := mem_ball.1 (mem_filter.1 hd).1
  refine pairs_le (u := fun j => d j ^ 2) (fun j => by rcases h3 j with e | e | e <;> simp [e]) ?_
  rw [← h4, Challenge.weight, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by rcases h3 j with e | e | e <;> simp [e]
/-- Markov's inequality at 2,049. -/
theorem few_long : 2 * 2049 * (#{d ∈ rests F w | 2048 < squares d} : ℝ) ≤ #(rests F w) * ((w : ℝ) ^ 2 - w) := by
  have : (2049 : ℤ) * #{d ∈ rests F w | 2048 < squares d} ≤ ∑ d ∈ rests F w, squares d := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun d hd => (mem_filter.1 hd).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have h : 2 * 2049 * (#{d ∈ rests F w | 2048 < squares d} : ℤ) ≤ #(rests F w) * ((w : ℤ) ^ 2 - w) := by linarith [sum_squares (F := F) (w := w)]
  exact_mod_cast h
end RimeCapped.Levers.Share
