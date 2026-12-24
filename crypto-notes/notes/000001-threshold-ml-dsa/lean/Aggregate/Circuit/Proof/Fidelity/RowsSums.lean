import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Value

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Walk

section Pure
variable {E : Type} [Field E]

theorem sum_blocks (f : ℕ → E) (b : ℕ) : ∀ a : ℕ,
    ∑ j ∈ range (b * a), f j = ∑ i ∈ range a, ∑ k ∈ range b, f (b * i + k)
  | 0 => by simp
  | a + 1 => by rw [Nat.mul_succ, sum_range_add, sum_blocks f b a, sum_range_succ]

theorem overBits_split (g : ℕ → Bool → E) (a b k : ℕ) {x : ℕ} (hx : x < 2 ^ a) :
    overBits g (a + b) (2 ^ a * k + x) = overBits g a x * overBits (fun i => g (a + i)) b k := by
  unfold overBits
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by
      rw [Nat.testBit_two_pow_mul_add _ hx, if_pos (mem_range.1 hi)]
  · exact prod_congr rfl fun i _ => by
      rw [Nat.testBit_two_pow_mul_add _ hx, if_neg (show ¬ a + i < a by omega),
        Nat.add_sub_cancel_left]

theorem eqv_blocks (a b k : ℕ) (p : ℕ → E) {x : ℕ} (hx : x < 2 ^ a) :
    eqv (a + b) p (2 ^ a * k + x) = eqv a p x * eqv b (fun i => p (a + i)) k :=
  overBits_split (fun b t => if t then p b else 1 + p b) a b k hx

theorem overBits_power (q : ℕ → E) (c : E) : ∀ n x, x < 2 ^ n →
    overBits (fun k t => if t then q k * c ^ 2 ^ k else 1 + q k) n x = eqv n q x * c ^ x
  | 0, x, h => by
    obtain rfl : x = 0 := by simpa using h
    simp [overBits, eqv]
  | n + 1, x, h => by
    by_cases c' : x < 2 ^ n
    · rw [overBits_low _ c', eqv_low _ c', overBits_power q c n x c']; simp; ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c')
      have hj : j < 2 ^ n := by rw [pow_succ] at h; omega
      rw [overBits_high _ hj, eqv_high _ hj, overBits_power q c n j hj]; simp; ring

theorem sum_all (q : ℕ → E) (c : E) : ∀ n,
    ∑ x ∈ range (2 ^ n), eqv n q x * c ^ x = ∏ k ∈ range n, (1 + q k + q k * c ^ 2 ^ k)
  | 0 => by simp [eqv]
  | n + 1 => by
    rw [pow_succ, mul_two, sum_range_add, prod_range_succ, ← sum_all q c n, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [eqv_low _ (mem_range.1 hj), eqv_high _ (mem_range.1 hj)]
    ring

theorem sum_below (two : (2 : E) = 0) (q : ℕ → E) (c : E) (s : ℕ) : ∀ n,
    ∑ x ∈ range (s % 2 ^ n), eqv n q x * c ^ x = ∑ k ∈ range n, bitsOf s k *
      ((∏ i ∈ Ico (k + 1) n, (bitsOf s i * (1 + q i + q i * c ^ 2 ^ i) + (1 + q i))) * (1 + q k) *
        ∏ i ∈ range k, (1 + q i + q i * c ^ 2 ^ i))
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    have hr : s % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have e : ∑ k ∈ range n, bitsOf s k *
        ((∏ i ∈ Ico (k + 1) (n + 1), (bitsOf s i * (1 + q i + q i * c ^ 2 ^ i) + (1 + q i))) *
          (1 + q k) * ∏ i ∈ range k, (1 + q i + q i * c ^ 2 ^ i)) =
        (∑ x ∈ range (s % 2 ^ n), eqv n q x * c ^ x) *
          (bitsOf s n * (1 + q n + q n * c ^ 2 ^ n) + (1 + q n)) := by
      rw [sum_below two q c s n, sum_mul]
      exact sum_congr rfl fun k hk => by
        rw [prod_Ico_succ_top (by have := mem_range.1 hk; omega)]; ring
    rw [sum_range_succ (n := n), e, Ico_self, prod_empty, Nat.mod_pow_succ]
    by_cases b : s.testBit n
    · have h1 : s / 2 ^ n % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using b
      have h2 : (bitsOf s n : E) = 1 := by simp [bitsOf, b]
      rw [h1, h2, mul_one, add_comm (s % 2 ^ n), sum_range_add, ← sum_all q c n,
        sum_congr rfl fun x hx => by rw [eqv_low _ (mem_range.1 hx)],
        sum_congr (s₁ := range (s % 2 ^ n)) rfl fun x hx => by
          rw [eqv_high _ ((mem_range.1 hx).trans hr)]]
      have a1 : ∑ x ∈ range (2 ^ n), eqv n q x * (1 + q n) * c ^ x =
          (1 + q n) * ∑ x ∈ range (2 ^ n), eqv n q x * c ^ x := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have a2 : ∑ x ∈ range (s % 2 ^ n), eqv n q x * q n * c ^ (2 ^ n + x) =
          (∑ x ∈ range (s % 2 ^ n), eqv n q x * c ^ x) * (q n * c ^ 2 ^ n) := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [a1, a2]
      linear_combination (-(∑ x ∈ range (s % 2 ^ n), eqv n q x * c ^ x) * (1 + q n)) * two
    · have h1 : s / 2 ^ n % 2 = 0 := by
        have : ¬ s / 2 ^ n % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using b
        omega
      have h2 : (bitsOf s n : E) = 0 := by simp [bitsOf, b]
      rw [h1, h2, mul_zero, add_zero, zero_mul, zero_mul, zero_add, add_zero, sum_mul]
      exact sum_congr rfl fun x hx => by rw [eqv_low _ ((mem_range.1 hx).trans hr)]; ring

end Pure

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

def Fours (φ : R →ₐ[K] E) (σ : ℕ → K) (tabs : List (List (Lc R))) (n : ℕ) (g : ℕ → Bool → E) : Prop :=
  tabs.length = (n + 3) / 4 ∧ ∀ j < tabs.length, TabV φ σ (tabs.getD j []) (2 ^ min 4 (n - 4 * j))
    (overBits (fun k => g (4 * j + k)) (min 4 (n - 4 * j)))

theorem Fours.fold {tabs : List (List (Lc R))} : ∀ {n g}, Fours φ σ tabs n g → ∀ (u : ℕ → E) (i : ℕ),
    tabs.foldl (fun u t i => ∑ j ∈ range t.length, vals φ σ t j * u (i * t.length + j)) u i =
      ∑ x ∈ range (2 ^ n), overBits g n x * u (i * 2 ^ n + x) := by
  induction tabs with
  | nil =>
    intro n g h u i
    obtain rfl : n = 0 := by have := h.1; simp at this; omega
    simp [overBits]
  | cons t ts ih =>
    intro n g h u i
    have hl := h.1
    rw [List.length_cons] at hl
    have ht := h.2 0 (by simp)
    simp only [List.getD_cons_zero, mul_zero, Nat.sub_zero, zero_add] at ht
    have hs : Fours φ σ ts (n - 4) fun k => g (4 + k) := ⟨by omega, fun j hj => by
      have := h.2 (j + 1) (by simpa using hj)
      rw [List.getD_cons_succ, show n - 4 * (j + 1) = n - 4 - 4 * j by omega] at this
      simpa only [show ∀ k, 4 * (j + 1) + k = 4 + (4 * j + k) from fun k => by omega] using this⟩
    rw [List.foldl_cons, ih hs, ht.1]
    generalize hw : min 4 n = w at ht
    have hn : n = w + (n - 4) := by omega
    generalize hm : n - 4 = m at hn
    rw [hn, pow_add, sum_blocks]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [overBits_split _ _ _ _ (mem_range.1 hj), ht.2 j (mem_range.1 hj),
      overBits_congr (φ := fun k => g (4 + k)) (ψ := fun k => g (w + k))
        (fun b hb => by rw [show w = 4 by omega]),
      show (i * 2 ^ m + x) * 2 ^ w + j = i * (2 ^ w * 2 ^ m) + (2 ^ w * x + j) by ring]
    ring

theorem fold_fours (v : List (Lc R)) (tabs : List (List (Lc R))) :
    Spec X σ (fold16 X.O v tabs) fun c => ∀ n g, Fours φ σ tabs n g →
      val φ σ c = ∑ x ∈ range (2 ^ n), overBits g n x * vals φ σ v x := by
  by_cases ht : ∀ t ∈ tabs, t ≠ []
  · exact (V.fold16 φ v tabs ht).mono fun c _ h n g hF => by rw [h, hF.fold]; simp
  · refine (spec_turns _ (fun _ _ => True) tabs (fun d t rest b _ => (spec_each _ (fun _ _ => True) _
      fun x _ => (spec_dot _ x).mono fun _ _ _ => trivial).mono fun _ _ _ _ => trivial) tabs [] v rfl).bind
      fun w => (spec_need _).bind fun _ => .pure fun _ _ _ n g hF => absurd (fun t hm => ?_) ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := (hF.2 j hj).1
    rw [List.getD_eq_getElem _ _ hj] at this
    exact List.ne_nil_of_length_pos (by rw [this]; positivity)

theorem eqTabs_fours (p : List (Lc R)) : Spec X σ (eqTabs X.O p) fun ts =>
    Fours φ σ ts p.length fun k t => if t then vals φ σ p k else 1 + vals φ σ p k :=
  V.eqTabs φ p

theorem tensor_fours (f : List (Lc R × Lc R)) :
    Spec X σ (seq (tensor X.O) (chunks 4 f.length f)) fun ts => Fours φ σ ts f.length fun k t =>
      val φ σ (if t then (f.getD k ([], [])).2 else (f.getD k ([], [])).1) := by
  refine (V.seqAt _ _ _ fun q _ => V.tensor φ q).mono fun ts _ h => ?_
  have c := chunks_spec (by norm_num : 0 < 4) _ f le_rfl
  refine ⟨by rw [h.1, c.1]; rfl, fun j hj => ?_⟩
  have t := h.2 j (h.1 ▸ hj) hj
  rw [← List.getD_eq_getElem _ [], ← List.getD_eq_getElem _ [], c.2, List.length_take,
    List.length_drop] at t
  refine t.congr fun i _ => prod_congr rfl fun b hb => ?_
  have hb' : b < 4 := (mem_range.1 hb).trans_le (min_le_left _ _)
  simp [List.getD_eq_getElem?_getD, hb']

end Aggregate.Iop.Fidelity.Rows
