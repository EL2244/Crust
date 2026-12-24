import Refine.Rime87.Proof.Base
/-! # A challenge as the starts of its terms

A row is laid out as (-f, f, -f), so that the product of f with X^e is the slice of 256 places from startAt e on. -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime

/-- The place at which the slice for X^e starts. -/
def startAt (e : ℕ) : ℕ := if e < 256 then 256 - e else 768 - e
theorem startAt_le {e : ℕ} (h : e < 512) : startAt e ≤ 512 := by unfold startAt; split_ifs <;> omega
@[step] theorem start_spec (e : Usize) (h : e.val < 512) : arith.start e ⦃ r => r.val = startAt e.val ⦄ := by
  unfold arith.start startAt
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; scalar_tac
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac)]; scalar_tac
/-- The start of the term of c at place j. -/
def termAt (c : Fin 256 → ℤ) (j : Fin 256) : ℕ := startAt (if c j < 0 then j.val + 256 else j.val)
/-- t lists the starts of the terms of c. -/
structure IsTurns (t : arith.Turns) (c : Fin 256 → ℤ) : Prop where
  count : t.count.val = #{k | c k ≠ 0}
  le : ∀ m < t.count.val, (t.starts.val[m]!).val ≤ 512
  sum : ∀ T : ℕ → ℤ, ∑ m ∈ range t.count.val, T (t.starts.val[m]!).val = ∑ j, if c j = 0 then 0 else T (termAt c j)
theorem IsTurns.count_le {t : arith.Turns} {c : Fin 256 → ℤ} (h : IsTurns t c) : t.count.val ≤ 256 :=
  h.count ▸ (card_le_univ _).trans (by simp)
theorem sum_below_succ (f : Fin 256 → ℤ) (i : ℕ) (hi : i < 256) :
    ∑ e : Fin 256 with e.val < i + 1, f e = ∑ e : Fin 256 with e.val < i, f e + f ⟨i, hi⟩ := by
  rw [add_comm _ (f _), ← sum_insert (by simp)]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
theorem sum_below_zero (f : Fin 256 → ℤ) : ∑ e : Fin 256 with e.val < 0, f e = 0 :=
  sum_eq_zero fun _ he => absurd (mem_filter.1 he).2 (Nat.not_lt_zero _)
theorem sum_below_all (f : Fin 256 → ℤ) : ∑ e : Fin 256 with e.val < 256, f e = ∑ e, f e := by
  rw [filter_true_of_mem fun e _ => e.isLt]
@[step] theorem turns_spec (c : Poly) : arith.turns c ⦃ t => IsTurns t (pz c) ⦄ := by
  unfold arith.turns arith.turns_loop
  refine spec_bind (index_loop _ (fun i (x : Array U16 256#usize × Usize) => x.2.val ≤ i ∧
      (x.2.val : ℤ) = ∑ k : Fin 256 with k.val < i, (if pz c k ≠ 0 then 1 else 0) ∧ (∀ m < x.2.val, (x.1.val[m]!).val ≤ 512) ∧
      ∀ T : ℕ → ℤ, ∑ m ∈ range x.2.val, T (x.1.val[m]!).val =
        ∑ j : Fin 256 with j.val < i, if pz c j = 0 then 0 else T (termAt (pz c) j))
    (fun x => IsTurns ⟨x.1, x.2⟩ (pz c)) _ _ _ (by simp) ⟨le_rfl, (sum_below_zero _).symm, fun _ h => absurd h (Nat.not_lt_zero _), fun T => (sum_below_zero _).symm⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, n⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi' : i.val < 256 := hi
    unfold arith.turns_loop.body; unfold nextOf at e
    dsimp only at h1 h2 h3 h4 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index c i hi) fun x hx => ?_
    have hx' : x.val = pz c ⟨_, hi'⟩ := by rw [hx]; rfl
    refine spec_bind (Pₘ := fun (j : Usize) => j.val = if pz c ⟨_, hi'⟩ < 0 then i.val + 256 else i.val) ?_ fun j hj => ?_
    · split
      · step as ⟨j, hj⟩
        rw [if_pos (by rw [← hx']; scalar_tac)]; scalar_tac
      · exact (spec_ok _).2 (by rw [if_neg (by rw [← hx']; scalar_tac)])
    have hj' : j.val < 512 := by split_ifs at hj <;> omega
    refine spec_bind (start_spec j hj') fun s hs => ?_
    have hs' := startAt_le hj'
    refine spec_bind (UScalar.cast_inBounds_spec .U16 s (by scalar_tac)) fun u hu => ?_
    refine spec_bind (Array.update_spec a n u (by scalar_tac)) fun a1 ha => ?_
    refine spec_bind (array_index c i hi) fun y hy => ?_
    have hb : (core.convert.num.FromUsizeBool.from (y != 0#i32)).val = if pz c ⟨_, hi'⟩ ≠ 0 then 1 else 0 := by
      rw [← hx', hx, ← hy]
      by_cases z : y = 0#i32
      · subst z; rfl
      · rw [if_pos (by scalar_tac), show (y != 0#i32) = true by simpa using z]; rfl
    simp only [Std.lift, bind_tc_ok]
    have hb' : (core.convert.num.FromUsizeBool.from (y != 0#i32)).val ≤ 1 := by rw [hb]; split_ifs <;> omega
    step as ⟨n', hn⟩
    have old (m : ℕ) (hm : m < n.val) : a1.val[m]! = a.val[m]! := by
      rw [ha, Array.set_val_eq, get_set _ _ _ _ (by scalar_tac), if_neg (by omega)]
    have new : a1.val[n.val]! = u := by rw [ha, Array.set_val_eq, get_set _ _ _ _ (by scalar_tac), if_pos rfl]
    refine ⟨_, rfl, by dsimp only; omega, ?_, fun m hm => ?_, fun T => ?_⟩ <;> dsimp only at *
    · rw [sum_below_succ _ _ hi', ← h2, hn, hb]; push_cast; rfl
    · by_cases c' : m < n.val
      · rw [old m c']; exact h3 m c'
      · rw [show m = n.val by omega, new]; omega
    · rw [sum_below_succ _ _ hi', ← h4 T, hn, hb]
      by_cases z : pz c ⟨_, hi'⟩ = 0
      · rw [if_neg (not_not.2 z), if_pos z, add_zero, add_zero]
        exact sum_congr rfl fun m hm => by rw [old m (mem_range.1 hm)]
      · rw [if_pos z, if_neg z, sum_range_succ, new, hu, hs, hj]
        exact congrArg₂ (· + ·) (sum_congr rfl fun m hm => by rw [old m (mem_range.1 hm)]) rfl
  · rintro it it' ⟨a, n⟩ e ⟨-, h2, h3, h4⟩
    unfold arith.turns_loop.body; unfold nextOf at e
    dsimp only at h2 h3 h4 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h3, fun T => (h4 T).trans (sum_below_all _)⟩
    rw [show (256#usize).val = 256 from rfl, sum_below_all, sum_boole] at h2
    exact_mod_cast h2
  · rintro ⟨a, n⟩ h
    exact (spec_ok _).2 h
/-- A slice of a laid row is the row times X^e. -/
theorem laid_turn {S : Type} [Neg S] {x : ℕ → S} {f : Fin 256 → S}
    (h : ∀ k : Fin 256, ∀ j < 3, x (256 * j + k.val) = if j = 1 then f k else -f k) {e : ℕ} (he : e < 512) (k : Fin 256) :
    x (startAt e + k.val) = if (k.val < e % 256) != (256 ≤ e) then -f (k - .ofNat 256 e) else f (k - .ofNat 256 e) := by
  have hm := k.isLt
  have hv : (k - Fin.ofNat 256 e).val = (256 - e % 256 + k.val) % 256 := by rw [Fin.sub_def]; rfl
  have := h (k - .ofNat 256 e) ((startAt e + k.val) / 256) (by unfold startAt; split_ifs <;> omega)
  rw [hv, show 256 * ((startAt e + k.val) / 256) + (256 - e % 256 + k.val) % 256 = startAt e + k.val by
    unfold startAt; split_ifs <;> omega] at this
  rw [this]
  unfold startAt
  by_cases c1 : k.val < e % 256 <;> by_cases c2 : 256 ≤ e <;> simp only [c1, c2, decide_true, decide_false] <;>
    split_ifs <;> first | rfl | omega | contradiction
theorem times_comm (a b : Fin 256 → ℤ) (k : Fin 256) : times a b k = times b a k := by
  unfold times
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun e => ?_
  have hk := k.isLt
  have he := e.isLt
  have hv : (k - e).val = (256 - e.val + k.val) % 256 := rfl
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Fin.le_def, hv]
  split_ifs <;> first | omega | ring
/-- The sum of the slices that the terms of c start is c f. -/
theorem IsTurns.times {t : arith.Turns} {c : Fin 256 → ℤ} (ht : IsTurns t c) (hc : ∀ k, |c k| ≤ 1) {x : ℕ → ℤ} {f : Fin 256 → ℤ}
    (h : ∀ k : Fin 256, ∀ j < 3, x (256 * j + k.val) = if j = 1 then f k else -f k) (k : Fin 256) :
    ∑ m ∈ range t.count.val, x ((t.starts.val[m]!).val + k.val) = Rime.times c f k := by
  rw [ht.sum fun s => x (s + k.val), times_comm]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have h1 := abs_le.1 (hc j)
  by_cases z : c j = 0
  · rw [if_pos z, z, mul_zero]
  rw [if_neg z, termAt, laid_turn h (by split_ifs <;> omega)]
  by_cases n : c j < 0
  · have e1 : Fin.ofNat 256 (j.val + 256) = j := Fin.ext (by simp [Nat.mod_eq_of_lt hj])
    rw [if_pos n, e1, show c j = -1 by omega, show (j.val + 256) % 256 = j.val by omega]
    by_cases l : j ≤ k
    · have : ¬ k.val < j.val := not_lt.2 l
      simp [l, this]
    · have : k.val < j.val := not_le.1 l
      simp [l, this]
  · have e1 : Fin.ofNat 256 j.val = j := Fin.ext (by simp)
    rw [if_neg n, e1, show c j = 1 by omega, Nat.mod_eq_of_lt hj]
    by_cases l : j ≤ k
    · have : ¬ k.val < j.val := not_lt.2 l
      simp [l, this, hj]
    · have : k.val < j.val := not_le.1 l
      simp [l, this, hj]
end Rime.Mldsa87.MaskedForm.Tie
