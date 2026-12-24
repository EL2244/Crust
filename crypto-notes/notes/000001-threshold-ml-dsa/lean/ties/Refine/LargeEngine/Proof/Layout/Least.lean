import Refine.LargeEngine.Proof.Program.Code
/-! # The fewest levels of blocks -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

/-- One count is lowered if the product still reaches n. -/
def turn (n : ℕ) (l : List ℕ) (i : ℕ) : List ℕ := if 2 < l[i]! ∧ n ≤ (l.modify i (· - 1)).prod then l.modify i (· - 1) else l
theorem sweep_eq (n : ℕ) (l : List ℕ) : sweep n l = (List.range l.length).foldl (turn n) l := rfl
/-- L counts from 2 to 8 whose product reaches n. -/
structure Even (n L : ℕ) (l : List ℕ) : Prop where
  length : l.length = L
  small : ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8
  reach : n ≤ l.prod
theorem lowered {l : List ℕ} {i : ℕ} (h : i < l.length) : l.modify i (· - 1) = l.set i (l[i] - 1) := by
  rw [List.modify_eq_set_get _ h]; rfl
theorem Even.turn {n L : ℕ} {l : List ℕ} (h : Even n L l) (i : ℕ) : Even n L (turn n l i) := by
  unfold Build.turn
  split
  · rename_i c
    have hi : i < l.length := by
      by_contra hi
      rw [getElem!_neg l i hi] at c; exact absurd c.1 (by decide)
    rw [getElem!_pos l i hi] at c
    refine ⟨by simpa using h.length, fun b hb => ?_, c.2⟩
    rw [lowered hi] at hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact h.small b hb
    · have := h.small _ (List.getElem_mem hi); omega
  · exact h
theorem Even.fold {n L : ℕ} (r : List ℕ) : ∀ {l : List ℕ}, Even n L l → Even n L (r.foldl (Build.turn n) l) := by
  induction r with
  | nil => exact id
  | cons i r ih => exact fun h => ih (h.turn i)
theorem Even.iterate {n L : ℕ} {l : List ℕ} (h : Even n L l) (k : ℕ) : Even n L ((sweep n)^[k] l) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', sweep_eq]; exact ih.fold _
theorem even_start (n : ℕ) : Even n (Nat.clog 8 n) (List.replicate (Nat.clog 8 n) 8) :=
  ⟨by simp, fun b hb => by rw [List.eq_of_mem_replicate hb]; omega, by rw [List.prod_replicate]; exact Nat.le_pow_clog (by norm_num) n⟩
theorem even_least (n : ℕ) : Even n (Nat.clog 8 n) (least n) := (even_start n).iterate _
theorem Even.prod_le {n L : ℕ} {l : List ℕ} (h : Even n L l) : l.prod ≤ 8 ^ L :=
  h.length ▸ List.prod_le_pow_card l 8 fun b hb => (h.small b hb).2
theorem Even.le_sum {n L : ℕ} {l : List ℕ} (h : Even n L l) : 2 * L ≤ l.sum := by
  have := List.card_nsmul_le_sum l 2 fun b hb => (h.small b hb).1
  rw [h.length, smul_eq_mul] at this; omega
theorem set_prod {l : List ℕ} {i : ℕ} (h : i < l.length) (h0 : 0 < l[i]) (x : ℕ) : l.prod / l[i] * x = (l.set i x).prod := by
  have e : l.prod = (l.set i l[i]).prod := by simp
  rw [e, List.prod_set, List.prod_set, if_pos h, if_pos h, Nat.mul_right_comm, Nat.mul_div_cancel _ h0, Nat.mul_right_comm]
theorem set_sum {l : List ℕ} {i : ℕ} (h : i < l.length) (h0 : 0 < l[i]) : (l.set i (l[i] - 1)).sum < l.sum := by
  have e : l.sum = (l.set i l[i]).sum := by simp
  rw [e, List.sum_set, List.sum_set, if_pos h, if_pos h]; omega
theorem clog_le {n : ℕ} (h : n < 2 ^ 48) : Nat.clog 8 n ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)

variable [W : Fact Words64]
theorem reach_spec (n : Usize) (h : n.val < 2 ^ 48) :
    check.layout.least_loop0 n 0#usize 1#usize ⦃ a b => a.val = Nat.clog 8 n.val ∧ b.val = 8 ^ a.val ⦄ := by
  have := umax
  have hc := clog_le h
  refine loop.spec_decr_nat (fun x : Usize × Usize => 16 - x.1.val) (fun x => x.1.val ≤ Nat.clog 8 n.val ∧ x.2.val = 8 ^ x.1.val)
    _ _ _ ?_ (by simp)
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold check.layout.least_loop0.body
  dsimp only
  split
  · rename_i c
    have lt : a.val < Nat.clog 8 n.val := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by rw [← h2]; exact c)
    have : b.val < 2 ^ 48 := lt_trans c h
    step as ⟨a', ha⟩
    step as ⟨b', hb⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hb, ha, h2, pow_succ, Nat.mul_comm]
  · rename_i c
    have : Nat.clog 8 n.val ≤ a.val := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [← h2]; exact not_lt.1 c)
    simp only [spec_ok]
    exact ⟨by omega, h2⟩

theorem sweep_spec (n L reach : Usize) (out : alloc.vec.Vec Usize) (hL : L.val ≤ 16) (h : Even n.val L.val (nats out.val))
    (hr : reach.val = (nats out.val).prod) : check.layout.least_loop1_loop0 ⟨0#usize, L⟩ n reach out false ⦃ a b c =>
      nats b.val = sweep n.val (nats out.val) ∧ a.val = (nats b.val).prod ∧
      if c = true then (nats b.val).sum < (nats out.val).sum else nats b.val = nats out.val ⦄ := by
  have := umax
  refine index_loop _ (fun k (x : Usize × alloc.vec.Vec Usize × Bool) => nats x.2.1.val = (List.range k).foldl (turn n.val) (nats out.val) ∧
    x.1.val = (nats x.2.1.val).prod ∧ if x.2.2 = true then (nats x.2.1.val).sum < (nats out.val).sum else nats x.2.1.val = nats out.val)
    _ _ _ _ (by simp) ⟨by simp, hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r, v, g⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hv : Even n.val L.val (nats v.val) := h1 ▸ h.fold _
    have hl : i.val < v.val.length := by have := hv.length; simp at this; omega
    have hl' : i.val < (nats v.val).length := by simpa using hl
    have hx : (nats v.val)[i.val] = v.val[i.val].val := by simp [nats]
    have hs := hv.small _ (List.getElem_mem hl')
    have hp : r.val ≤ 2 ^ 48 := h2 ▸ hv.prod_le.trans ((Nat.pow_le_pow_right (by norm_num) hL).trans (by norm_num))
    have hd : r.val / v.val[i.val].val * (v.val[i.val].val - 1) ≤ r.val :=
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (Nat.div_mul_le_self ..)
    have ht : turn n.val (nats v.val) i.val = if 2 < v.val[i.val].val ∧ n.val ≤ r.val / v.val[i.val].val * (v.val[i.val].val - 1)
        then (nats v.val).set i.val (v.val[i.val].val - 1) else nats v.val := by
      rw [turn, getElem!_pos (nats v.val) i.val hl', lowered hl', ← set_prod hl' (by omega), hx, h2]
    have hsum := set_sum hl' (by omega)
    have hprod := set_prod hl' (by omega) (v.val[i.val].val - 1)
    rw [hx] at hs hsum hprod
    rw [List.range_succ, List.foldl_concat, ← h1, ht]
    unfold check.layout.least_loop1_loop0.body
    simp only [step_next e, bind_tc_ok, idx _ _ hl, idxMut _ _ hl, unc]
    generalize v.val[i.val] = x at *
    have k2 : (2#usize : Usize).val = 2 := rfl
    have k1 : (1#usize : Usize).val = 1 := rfl
    have a1 : (word (r.val / x.val)).val = _ := word_val (lt_of_le_of_lt (Nat.div_le_self ..) (by omega))
    have a2 : (word (x.val - 1)).val = _ := word_val (by omega)
    have a3 : (word (r.val / x.val * (x.val - 1))).val = _ := word_val (by omega)
    simp only [div_eq r x (by omega), sub_eq x 1#usize (by omega), bind_tc_ok, k1, mul_eq _ _ (by rw [a1, a2]; omega :
      (word (r.val / x.val)).val * (word (x.val - 1)).val < 2 ^ 64), a1, a2, a3, nums.1, nums.2.1, k2]
    by_cases c : 2 < x.val ∧ n.val ≤ r.val / x.val * (x.val - 1)
    · have hn : nats (vec (v.val.set i.val (word (x.val - 1)))).val = (nats v.val).set i.val (x.val - 1) := by
        rw [vec_val (by have := v.property; simp; omega), nats, List.map_set, a2]; rfl
      simp only [c.1, c.2, and_self, if_true, spec_ok]
      refine ⟨_, rfl, hn, by rw [hn, a3, h2, hprod], ?_⟩
      rw [hn, if_pos rfl]
      split at h3
      · omega
      · rw [← h3]; exact hsum
    · rw [if_neg c]
      split_ifs with c1 c2
      · exact absurd ⟨c1, c2⟩ c
      all_goals exact (spec_ok _).2 ⟨_, rfl, rfl, h2, h3⟩
  · rintro it it' ⟨r, v, g⟩ e ⟨h1, h2, h3⟩
    unfold check.layout.least_loop1_loop0.body
    have hl := h.length
    simp only [step_next e, bind_tc_ok, spec_ok, unc]
    exact ⟨_, rfl, by rw [sweep_eq, hl]; exact h1, h2, h3⟩

theorem least_spec (n : Usize) (h : n.val < 2 ^ 48) : check.layout.least n ⦃ r => nats r.val = least n.val ⦄ := by
  have hc := clog_le h
  unfold check.layout.least
  step with reach_spec n h as ⟨L, reach, hL, hr⟩
  step with alloc.vec.from_elem_spec as ⟨out, ho, _⟩
  have h0 : nats out.val = List.replicate (Nat.clog 8 n.val) 8 := by rw [ho, hL]; simp [nats]
  refine loop.spec_decr_nat (fun x : Usize × alloc.vec.Vec Usize × Bool => (nats x.2.1.val).sum + x.2.2.toNat)
    (fun x => x.1.val = (nats x.2.1.val).prod ∧ ∃ k, nats x.2.1.val = (sweep n.val)^[k] (nats out.val) ∧
      (nats x.2.1.val).sum + k ≤ 8 * L.val ∧ (x.2.2 = false → sweep n.val (nats x.2.1.val) = nats x.2.1.val)) _ _ _ ?_
    ⟨by rw [h0, hr, hL]; simp, 0, rfl, by rw [h0, hL]; simp [Nat.mul_comm], by simp⟩
  rintro ⟨r, v, g⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have hv : Even n.val L.val (nats v.val) := by rw [h2, h0, hL]; exact (even_start _).iterate k
  unfold check.layout.least_loop1.body
  cases g
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    have := hv.le_sum
    rw [least, ← h0, show 6 * Nat.clog 8 n.val = (6 * Nat.clog 8 n.val - k) + k by omega, Function.iterate_add_apply, ← h2,
      Function.iterate_fixed (h4 rfl)]
  · simp only [if_true]
    step with sweep_spec n L r v (by omega) hv h1 as ⟨r', v', g', e1, e2, e3⟩
    cases g'
    · simp only [Bool.false_eq_true, if_false] at e3
      exact ⟨e2, ⟨k, e3 ▸ h2, e3 ▸ h3, fun _ => by rw [e3, ← e1, e3]⟩, by simp [e3]⟩
    · simp only [if_true] at e3
      exact ⟨e2, ⟨k + 1, by rw [Function.iterate_succ_apply', ← h2, e1], by omega, by simp⟩, by simpa using e3⟩

end Refine.LargeEngine.Build
