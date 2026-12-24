/- Rounding: rd_fibre, lf_bij, round_err as counting statements, q = 2^32, D = 2^(32-B), B ≤ 31. -/
import Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace DiversifiedKem

local macro "allB " B:ident : tactic =>
  `(tactic| (interval_cases $B:ident <;> simp only [Nat.reduceSub] <;> omega))

theorem Rd_range (B : ℕ) (hB : B ≤ 31) (y t : ℤ) : 0 ≤ Rd B y t ∧ Rd B y t < 2 ^ B := by
  unfold Rd; allB B

theorem rd_fibre_fwd (B : ℕ) (hB : B ≤ 31) (b w : ℤ) :
    w / 2 ^ (32 - B) = b ↔ 2 ^ (32 - B) * b ≤ w ∧ w < 2 ^ (32 - B) * b + 2 ^ (32 - B) := by
  allB B
theorem rd_fibre_bwd (B : ℕ) (hB : B ≤ 31) (b w : ℤ) : 0 ≤ b → b < 2 ^ B →
    2 ^ (32 - B) * b ≤ w → w < 2 ^ (32 - B) * b + 2 ^ (32 - B) → 0 ≤ w ∧ w < 2 ^ 32 := by
  allB B

/-- for every t, each value b has exactly D preimages y in [0, q) -/
theorem rd_fibre (B : ℕ) (hB : B ≤ 31) (t b : ℤ) (h0 : 0 ≤ b) (h1 : b < 2 ^ B) :
    ((Finset.Ico (0 : ℤ) (2 ^ 32)).filter (fun y => Rd B y t = b)).card = 2 ^ (32 - B) := by
  have hc : (Finset.Ico (2 ^ (32 - B) * b) (2 ^ (32 - B) * b + 2 ^ (32 - B))).card = 2 ^ (32 - B) := by
    rw [Int.card_Ico, add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (2 ^ (32 - B))
  rw [← hc]
  refine Finset.card_bij (fun y _ => (y + t) % 2 ^ 32) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_Ico.mpr ((rd_fibre_fwd B hB b _).mp hy.2)
  · intro y hy y' hy' e
    rw [Finset.mem_filter, Finset.mem_Ico] at hy hy'
    have a := hy.1
    have a' := hy'.1
    clear hy hy' hc h1
    omega
  · intro w hw
    rw [Finset.mem_Ico] at hw
    have hr := rd_fibre_bwd B hB b w h0 h1 hw.1 hw.2
    have e : ((w - t) % 2 ^ 32 + t) % 2 ^ 32 = w := by clear hw hc h1; omega
    refine ⟨(w - t) % 2 ^ 32, ?_, e⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨by clear hw hc h1; omega, ?_⟩
    unfold Rd; rw [e]; exact (rd_fibre_fwd B hB b w).mpr hw

theorem lf_inj (B : ℕ) (hB : B ≤ 31) (b t b' t' : ℤ) : 0 ≤ b → b < 2 ^ B → 0 ≤ t → t < 2 ^ (32 - B) →
    0 ≤ b' → b' < 2 ^ B → 0 ≤ t' → t' < 2 ^ (32 - B) → Lf B b t = Lf B b' t' → b = b' ∧ t = t' := by
  unfold Lf; allB B
theorem lf_surj (B : ℕ) (hB : B ≤ 31) (x w : ℤ) : 0 ≤ x → x < 2 ^ 32 →
    w = (x + 2 ^ (31 - B) - 1) % 2 ^ 32 →
    ((0 ≤ w / 2 ^ (32 - B) ∧ w / 2 ^ (32 - B) < 2 ^ B) ∧
      (0 ≤ 2 ^ (32 - B) - 1 - w % 2 ^ (32 - B) ∧ 2 ^ (32 - B) - 1 - w % 2 ^ (32 - B) < 2 ^ (32 - B))) ∧
      Lf B (w / 2 ^ (32 - B)) (2 ^ (32 - B) - 1 - w % 2 ^ (32 - B)) = x := by
  unfold Lf; allB B

/-- (b, t) ↦ Lf(b; t) is a bijection of [0, 2^B) × [0, D) onto [0, q) -/
theorem lf_bij (B : ℕ) (hB : B ≤ 31) : Set.BijOn (fun p : ℤ × ℤ => Lf B p.1 p.2)
    (Set.Ico 0 (2 ^ B) ×ˢ Set.Ico 0 (2 ^ (32 - B))) (Set.Ico 0 (2 ^ 32)) := by
  refine ⟨fun p _ => ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ?_, ?_⟩
  · intro p hp p' hp' e
    have := lf_inj B hB _ _ _ _ hp.1.1 hp.1.2 hp.2.1 hp.2.2 hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 e
    exact Prod.ext this.1 this.2
  · intro x hx
    have := lf_surj B hB x _ hx.1 hx.2 rfl
    exact ⟨(_, _), this.1, this.2⟩

/-- Lf(Rd(y; t); t) - y = D/2 - ((y + t) mod D) modulo q -/
theorem round_err (B : ℕ) (hB : B ≤ 31) (y t : ℤ) :
    (Lf B (Rd B y t) t - y - (2 ^ (31 - B) - (y + t) % 2 ^ (32 - B))) % 2 ^ 32 = 0 := by
  unfold Lf Rd; allB B

/-- for fixed y, t ↦ (y + t) mod D permutes [0, D): the error is uniform whatever y is -/
theorem round_err_unif (B : ℕ) (hB : B ≤ 31) (y : ℤ) : Set.BijOn (fun t : ℤ => (y + t) % 2 ^ (32 - B))
    (Set.Ico 0 (2 ^ (32 - B))) (Set.Ico 0 (2 ^ (32 - B))) := by
  have hp : (0 : ℤ) < 2 ^ (32 - B) := pow_pos (by norm_num) _
  refine ⟨fun t _ => ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩, ?_, ?_⟩
  · rintro t ⟨a, b⟩ t' ⟨c, d⟩ e
    simp only at e
    clear hp; revert b d e; allB B
  · rintro x ⟨a, b⟩
    refine ⟨(x - y) % 2 ^ (32 - B), ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩, ?_⟩
    simp only
    clear hp; revert b; allB B

theorem round_err_le (B : ℕ) (hB : B ≤ 31) (y t : ℤ) :
    -2 ^ (31 - B) < 2 ^ (31 - B) - (y + t) % 2 ^ (32 - B) ∧
      2 ^ (31 - B) - (y + t) % 2 ^ (32 - B) ≤ 2 ^ (31 - B) := by
  allB B

theorem sum_le_top (f : ℕ → ℤ) (S U : Finset ℕ) (hc : U.card = S.card)
    (h : ∀ i ∈ S, ∀ j ∈ U, j ∉ S → f j ≤ f i) : ∑ j ∈ U, f j ≤ ∑ i ∈ S, f i := by
  rw [← Finset.sum_inter_add_sum_sdiff U S, ← Finset.sum_inter_add_sum_sdiff S U, Finset.inter_comm U S]
  have hd : (U \ S).card = (S \ U).card := Finset.card_sdiff_comm hc
  refine Int.add_le_add_left ?_ _
  rcases (S \ U).eq_empty_or_nonempty with e | e
  · rw [e, Finset.card_empty, Finset.card_eq_zero] at hd
    rw [e, hd]
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ f e
    refine le_trans (Finset.sum_le_card_nsmul _ f (f m) fun j hj => ?_) ?_
    · exact h m (Finset.mem_sdiff.mp hm).1 j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
    · rw [hd]; exact Finset.card_nsmul_le_sum _ f _ hmin

/-- "the four largest sizes sum to at most B" gives Small4 -/
theorem top4 (n : ℕ) (B : ℤ) (N : ℕ → ℤ) (S : Finset ℕ) (hS : S.card = 4)
    (htop : ∀ i ∈ S, ∀ j, j < n → j ∉ S → |N j| ≤ |N i|) (hB : ∑ i ∈ S, |N i| ≤ B) :
    Small4 n B N := by
  intro i j k l hi hj hk hl h1 h2 h3 h4 h5 h6
  have a : i ∉ ({j, k, l} : Finset ℕ) := by simp [h1, h2, h3]
  have b : j ∉ ({k, l} : Finset ℕ) := by simp [h4, h5]
  have := sum_le_top (fun i => |N i|) S {i, j, k, l}
    (by rw [hS, Finset.card_insert_of_notMem a, Finset.card_insert_of_notMem b, Finset.card_pair h6])
    (fun x hx y hy hn => htop x hx y (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega) hn)
  rw [Finset.sum_insert a, Finset.sum_insert b, Finset.sum_pair h6] at this
  linarith

/-- such a set of four largest exists -/
theorem top4_exists (n : ℕ) (hn : 4 ≤ n) (N : ℕ → ℤ) : ∃ S : Finset ℕ, S ⊆ Finset.range n ∧
    S.card = 4 ∧ ∀ i ∈ S, ∀ j, j < n → j ∉ S → |N j| ≤ |N i| := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.powersetCard 4 (Finset.range n))
    (fun S => ∑ i ∈ S, |N i|) (Finset.powersetCard_nonempty.mpr (by simpa using hn))
  rw [Finset.mem_powersetCard] at hS
  refine ⟨S, hS.1, hS.2, fun i hi j hj hjS => ?_⟩
  have a : j ∉ S.erase i := fun c => hjS (Finset.mem_of_mem_erase c)
  have := hmax (insert j (S.erase i)) (Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset (Finset.mem_range.mpr hj) ((Finset.erase_subset _ _).trans hS.1), by
      rw [Finset.card_insert_of_notMem a, Finset.card_erase_of_mem hi, hS.2]⟩)
  rw [Finset.sum_insert a, ← Finset.add_sum_erase S (fun i => |N i|) hi] at this
  linarith

#print axioms Rd_range
#print axioms rd_fibre
#print axioms lf_bij
#print axioms round_err
#print axioms round_err_unif
#print axioms round_err_le
#print axioms top4
#print axioms top4_exists
end DiversifiedKem
