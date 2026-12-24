import Refine.MoulinMajority.Proof.Decode.Arith
/-! # Rows of a system -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

def Arith.get (l : List F) (k : ℕ) : K := (l.map A.val).getD k 0
def Arith.Has (l : List F) (n : ℕ) (g : ℕ → K) : Prop := A.Good l ∧ l.length = n ∧ ∀ k < n, A.get l k = g k
variable {A}
theorem Arith.get_of_lt {l : List F} {k : ℕ} (h : k < l.length) : A.get l k = A.val l[k] := by
  simp [Arith.get, List.getD_eq_getElem?_getD, h]
theorem Arith.get_of_le {l : List F} {k : ℕ} (h : l.length ≤ k) : A.get l k = 0 := by
  simp [Arith.get, List.getD_eq_getElem?_getD, h]
theorem Arith.Good.has {l : List F} (h : A.Good l) : A.Has l l.length (A.get l) := ⟨h, rfl, fun _ _ => rfl⟩
theorem Arith.Good.at {l : List F} (h : A.Good l) {k : ℕ} (hk : k < l.length) : A.good l[k] := h _ (List.getElem_mem hk)
theorem Arith.has_nil (g : ℕ → K) : A.Has [] 0 g := ⟨fun _ h => by simp at h, rfl, fun _ h => by omega⟩
theorem Arith.Has.congr {l : List F} {n : ℕ} {g g' : ℕ → K} (h : A.Has l n g) (e : ∀ k < n, g k = g' k) : A.Has l n g' :=
  ⟨h.1, h.2.1, fun k hk => (h.2.2 k hk).trans (e k hk)⟩
theorem Arith.Has.at {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) {k : ℕ} (hk : k < l.length) :
    A.good l[k] ∧ A.val l[k] = g k := ⟨h.1.at hk, by rw [← Arith.get_of_lt hk, h.2.2 k (h.2.1 ▸ hk)]⟩
theorem Arith.Has.append {l l' : List F} {n n' : ℕ} {g g' : ℕ → K} (h : A.Has l n g) (h' : A.Has l' n' g') :
    A.Has (l ++ l') (n + n') fun k => if k < n then g k else g' (k - n) := by
  obtain ⟨h1, rfl, h3⟩ := h
  obtain ⟨h1', rfl, h3'⟩ := h'
  refine ⟨fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), by simp, fun k hk => ?_⟩
  rw [Arith.get_of_lt (by simpa using hk)]; dsimp only
  split_ifs with c
  · rw [List.getElem_append_left c, ← h3 k c, Arith.get_of_lt c]
  · rw [List.getElem_append_right (by omega), ← h3' _ (by omega), Arith.get_of_lt (by omega)]
theorem Arith.Has.snoc {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) {a : F} (ha : A.good a) (e : A.val a = g n) :
    A.Has (l ++ [a]) (n + 1) g := by
  have h' : A.Has [a] 1 fun _ => g n := ⟨by simpa [Arith.Good] using ha, rfl, fun k hk => by
    obtain rfl : k = 0 := by omega
    simpa [Arith.get] using e⟩
  refine (h.append h').congr fun k hk => ?_
  split_ifs with c
  · rfl
  · rw [show k = n by omega]
theorem Arith.Has.set {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) (i : ℕ) {a : F} (ha : A.good a) :
    A.Has (l.set i a) n fun k => if k = i then A.val a else g k := by
  refine ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h.1 b) fun e => e ▸ ha, by simpa using h.2.1, fun k hk => ?_⟩
  have hk' : k < l.length := h.2.1 ▸ hk
  rw [Arith.get_of_lt (by simpa using hk'), List.getElem_set]; dsimp only
  by_cases c : i = k
  · simp [c]
  · rw [if_neg c, if_neg (Ne.symm c), (h.at hk').2]
theorem Arith.Has.take {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) {m : ℕ} (hm : m ≤ n) : A.Has (l.take m) m g := by
  have := h.2.1
  refine ⟨fun b hb => h.1 b (List.mem_of_mem_take hb), by simp; omega, fun k hk => ?_⟩
  rw [Arith.get_of_lt (by simp; omega), List.getElem_take, (h.at (by omega)).2]
theorem Arith.Has.drop {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) (m : ℕ) :
    A.Has (l.drop m) (n - m) fun k => g (m + k) := by
  have := h.2.1
  refine ⟨fun b hb => h.1 b (List.mem_of_mem_drop hb), by simp; omega, fun k hk => ?_⟩
  rw [Arith.get_of_lt (by simp; omega), List.getElem_drop, (h.at (by omega)).2]
theorem Arith.has_replicate (n : ℕ) {a : F} (ha : A.good a) : A.Has (List.replicate n a) n fun _ => A.val a :=
  ⟨fun b hb => List.eq_of_mem_replicate hb ▸ ha, by simp, fun k hk => by rw [Arith.get_of_lt (by simpa using hk)]; simp⟩
theorem Arith.Has.poly {l : List F} {n : ℕ} {g : ℕ → K} (h : A.Has l n g) : A.poly l = ∑ k ∈ range n, C (g k) * X ^ k := by
  rw [Arith.poly, h.2.1]; exact sum_congr rfl fun k hk => by rw [← h.2.2 k (mem_range.1 hk)]; rfl
theorem Arith.eq_spec {a b : F} (ha : A.good a) (hb : A.good b) :
    I.corecmpPartialEqInst.eq a b ⦃ r => r = true ↔ A.val a = A.val b ⦄ := by
  rw [A.eq]; simp only [spec_ok, decide_eq_true_eq]; exact ⟨congrArg _, A.inj ha hb⟩
theorem Arith.ne_spec {a b : F} (ha : A.good a) (hb : A.good b) :
    I.corecmpPartialEqInst.ne a b ⦃ r => r = true ↔ A.val a ≠ A.val b ⦄ := by
  rw [A.ne]; simp only [spec_ok, decide_eq_true_eq]; exact not_congr ⟨congrArg _, A.inj ha hb⟩

theorem scaled_spec (row : Slice F) (m : F) {n : ℕ} {g : ℕ → K} (h : A.Has row.val n g) (hm : A.good m) :
    decode.scaled I row m ⦃ r => A.Has r.val n fun k => g k * A.val m ⦄ := by
  unfold decode.scaled decode.scaled_loop
  have hn := h.2.1
  refine span_loop _ (fun i s => A.Has s.val i fun k => g k * A.val m) _ _ _ _ (by simp) (Arith.has_nil _) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.scaled_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < row.val.length := by simpa using hi
    have := hs.2.1
    step as ⟨t, ht⟩
    step with A.mul t m (ht ▸ (h.at hi').1) hm as ⟨u, hu, hu'⟩
    step as ⟨v, hv⟩
    rw [hv]; exact hs.snoc hu (by rw [hu', ht, (h.at hi').2])
  · intro it s e hs
    simp only [decode.scaled_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn] using hs
theorem less_spec (row pivot : Slice F) (m : F) {n : ℕ} {g p : ℕ → K} (h : A.Has row.val n g) (hp : A.Has pivot.val n p)
    (hm : A.good m) : decode.less I row m pivot ⦃ r => A.Has r.val n fun k => g k - A.val m * p k ⦄ := by
  unfold decode.less decode.less_loop
  have hn := h.2.1
  have hn' := hp.2.1
  refine span_loop _ (fun i s => A.Has s.val i fun k => g k - A.val m * p k) _ _ _ _ (by simp) (Arith.has_nil _) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.less_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < row.val.length := by simpa using hi
    have hi'' : i.val < pivot.val.length := by omega
    have := hs.2.1
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step with A.mul m t1 hm (ht1 ▸ (hp.at hi'').1) as ⟨u, hu, hu'⟩
    step with A.sub t u (ht ▸ (h.at hi').1) hu as ⟨w, hw, hw'⟩
    step as ⟨v, hv⟩
    rw [hv]; exact hs.snoc hw (by rw [hw', hu', ht, ht1, (h.at hi').2, (hp.at hi'').2])
  · intro it s e hs
    simp only [decode.less_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn] using hs
theorem zero_spec (a : Slice F) {n : ℕ} {g : ℕ → K} (h : A.Has a.val n g) :
    decode.zero I a ⦃ r => r = true ↔ ∀ k < n, g k = 0 ⦄ := by
  unfold decode.zero decode.zero_loop
  have hn := h.2.1
  refine scan_loop _ (fun i => ∀ k < i, g k = 0) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e hs
    simp only [decode.zero_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < a.val.length := by simpa using hi
    step as ⟨t, ht⟩
    step with Arith.zero A as ⟨z, hz, hz'⟩
    step with A.ne_spec (ht ▸ (h.at hi').1) hz as ⟨b, hb⟩
    rw [hz', ht, (h.at hi').2] at hb
    split_ifs with c
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun h0 => hb.1 c (h0 _ (by omega))
    · simp only [spec_ok, true_and]
      intro k hk
      by_cases e : k = i.val
      · rw [e]; by_contra h0; exact c (hb.2 h0)
      · exact hs k (by omega)
  · intro it e hs
    simp only [decode.zero_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn] using hs
theorem take_spec (rest m : Slice F) (i : Usize) (c : F) {n d : ℕ} {g p : ℕ → K} (h : A.Has rest.val n g)
    (hp : A.Has m.val d p) (hc : A.good c) (hi : i.val + d ≤ n) :
    decode.take I rest i c m ⦃ r => A.Has r.val n fun k => if i.val ≤ k ∧ k < i.val + d then g k - A.val c * p (k - i.val) else g k ⦄ := by
  unfold decode.take decode.take_loop
  have hn := h.2.1
  have hn' := hp.2.1
  refine span_loop _ (fun j s => A.Has s.val n fun k => if i.val ≤ k ∧ k < i.val + j then g k - A.val c * p (k - i.val) else g k)
    _ _ _ _ (by simp) (h.congr fun k _ => by rw [if_neg (by simp)]) ?_ ?_
  · intro j it it' s _ hj e hs
    simp only [decode.take_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hj' : j.val < m.val.length := by simpa using hj
    have := hs.2.1
    have := rest.property
    step as ⟨k, hk⟩
    have hk' : k.val < s.val.length := by omega
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step with A.mul c t1 hc (ht1 ▸ (hp.at hj').1) as ⟨u, hu, hu'⟩
    step with A.sub t u (ht ▸ (hs.at hk').1) hu as ⟨w, hw, hw'⟩
    step as ⟨k2, hk2⟩
    step as ⟨v, hv⟩
    rw [hv, Slice.set_val_eq]
    refine (hs.set k2.val hw).congr fun x _ => ?_
    by_cases e : x = k2.val
    · rw [if_pos e, if_pos (by omega), hw', hu', ht, ht1, (hs.at hk').2, (hp.at hj').2, if_neg (by omega), e, hk2, hk]; simp
    · rw [if_neg e]; exact if_congr (by omega) rfl rfl
  · intro it s e hs
    simp only [decode.take_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn'] using hs
theorem evaluate_spec (a : Slice F) (x : F) (h : A.Good a.val) (hx : A.good x) :
    decode.evaluate I a x ⦃ r => A.good r ∧ A.val r = (A.poly a.val).eval (A.val x) ⦄ := by
  unfold decode.evaluate decode.evaluate_loop
  step with Arith.zero A as ⟨z, hz, hz'⟩
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ a.val.length ∧ A.good s.1 ∧
    A.val s.1 = ∑ k ∈ range (a.val.length - s.2.val), A.get a.val (s.2.val + k) * A.val x ^ k) _ _ _ ?_ ⟨by simp, hz, by simp [hz']⟩
  rintro ⟨v, k⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [decode.evaluate_loop.body]
  split_ifs with c
  · have c' : 0 < k.val := by scalar_tac
    step as ⟨k1, hk1⟩
    step with A.mul v x h2 hx as ⟨u, hu, hu'⟩
    have hk' : k1.val < a.val.length := by omega
    step as ⟨t, ht⟩
    step with A.add u t hu (ht ▸ h.at hk') as ⟨w, hw, hw'⟩
    refine ⟨by omega, hw, ?_, by omega⟩
    rw [show a.val.length - k1.val = a.val.length - k.val + 1 by omega, sum_range_succ', hw', hu', h3, ht, ← Arith.get_of_lt hk', sum_mul]
    simp only [Nat.add_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show k1.val + (j + 1) = k.val + j by omega]; ring
  · have c' : k.val = 0 := by scalar_tac
    simp only [spec_ok]
    refine ⟨h2, ?_⟩
    rw [h3, c', h.has.poly, eval_finsetSum]; simp
end Refine.Moulin.Plan
