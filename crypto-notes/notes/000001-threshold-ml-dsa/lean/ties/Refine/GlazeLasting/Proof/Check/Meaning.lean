import Refine.GlazeLasting.Proof.Check.Test
/-! # Facts on the text -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Classical Finset Polynomial

def poly (v : List ZQ) : ZQ[X] := ∑ i ∈ range v.length, C v[i]! * X ^ i
theorem poly_timesX (v : List ZQ) (h : 2 ≤ v.length) : poly (timesX v) = X * poly v - C v[v.length - 1]! * (X ^ v.length - X - 4) := by
  obtain ⟨n, hn⟩ : ∃ n, v.length = n + 2 := ⟨v.length - 2, by omega⟩
  have e (i) (hi : i < n + 2) : (timesX v)[i]! = (if i = 0 then 4 * v[n + 1]! else v[i - 1]!) + if i = 1 then v[n + 1]! else 0 := by
    rw [timesX, hn, range_at _ hi]; rfl
  have a : ∑ i ∈ range n, C (timesX v)[i + 1 + 1]! * X ^ (i + 1 + 1) = ∑ i ∈ range n, X * (C v[i + 1]! * X ^ (i + 1)) :=
    sum_congr rfl fun i hi => by rw [e _ (by have := mem_range.1 hi; omega), if_neg (by omega), if_neg (by omega), add_zero, Nat.add_sub_cancel]; ring
  rw [poly, poly, timesX_length, hn, sum_range_succ', sum_range_succ', a, sum_range_succ, sum_range_succ', e 0 (by omega), e (0 + 1) (by omega), ← mul_sum]
  simp only [if_true, Nat.zero_add, one_ne_zero, if_false, zero_ne_one, add_zero, map_add, map_mul, Nat.add_one_sub_one, map_ofNat]
  ring
theorem poly_powers (v : List ZQ) (h : 2 ≤ v.length) (m) : X ^ v.length - X - 4 ∣ poly (timesX^[m] v) - X ^ m * poly v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', poly_timesX _ (by simpa using h), powers_length]
    have := dvd_sub (ih.mul_left X) (dvd_mul_left (X ^ v.length - X - 4) (C (timesX^[m] v)[v.length - 1]!))
    convert this using 1; ring
theorem product : Product := by
  unfold Product
  intro P beta x x' two hx hx'
  have e : poly ((List.range beta.length).map (joined beta (x ++ x'))) = poly x + ∑ m ∈ range beta.length, C x'[m]! * poly (timesX^[m] beta) := by
    simp only [poly, List.length_map, List.length_range, powers_length, hx, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.1 hl
    have a : (x ++ x')[l]! = x[l]! := by simp [List.getElem?_append_left (show l < x.length by omega)]
    have b (m) : (x ++ x')[beta.length + m]! = x'[m]! := by simp [List.getElem?_append_right, hx]
    rw [range_at _ hl, joined, a, map_add, map_sum, add_mul, sum_mul]
    exact congrArg _ (sum_congr rfl fun m _ => by rw [b, map_mul]; ring)
  show _ ∣ poly _ - (poly x + poly beta * poly x')
  rw [e, add_sub_add_left_eq_sub, poly.eq_def x', hx', mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun m _ => ?_
  convert (poly_powers beta two m).mul_left (C x'[m]!) using 1; ring

theorem go_exc {α β} (t : Except glaze_lasting.error.Abort α) (g : α → Go β) {y} (h : (liftM t >>= g).run = some (.ok y)) : ∃ a, t = .ok a ∧ (g a).run = some (.ok y) := by
  cases t with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem go_some {α β} (t : Option α) (g : α → Go β) {y} (h : (liftM t >>= g).run = some (.ok y)) : ∃ a, t = some a ∧ (g a).run = some (.ok y) := by
  cases t with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩
theorem mapM_at {α} [Inhabited α] {f : ℕ → Option α} {n xs} (h : (List.range n).mapM f = some xs) : xs.length = n ∧ ∀ k < n, f k = some xs[k]! := by
  induction n generalizing xs with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hk⟩ := ih ha
    cases e : f n <;> simp [e] at h
    subst h
    refine ⟨by simp [l], fun k lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with c | rfl
    · simpa [List.getElem?_append_left (l ▸ c)] using hk k c
    · rw [e, ← l]; simp
theorem marks_set (l : List (ℕ × Bool)) (m j : ℕ) (h : m.testBit j ∨ (j, true) ∈ l) : (l.foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) m).testBit j := by
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih =>
    refine ih _ ?_
    rcases h with h | h
    · left; dsimp only; split
      · rw [Nat.testBit_or, h]; rfl
      · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · left; simp only [if_true]; rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      · exact .inr h
theorem passed_ok {σ L t} (h : accept σ L t = .ok ()) : σ.admitted L = .ok () ∧ ¬ t.failed := by
  unfold accept Sess.passed at h
  split at h
  · cases h
  · next c =>
    cases e : σ.admitted L with
    | error _ => rw [e] at h; cases h
    | ok _ => exact ⟨rfl, fun f => c ⟨f, .inl e⟩⟩
theorem once : Once := by
  refine ⟨fun R σ L g x vw y σ' h j => ?_, fun R σ L g x vw h => ?_, fun σ L c x y σ' h => ?_, fun R σ L h => ?_, fun L w => ?_, fun σ L t f h => (passed_ok h).2 f⟩
  · obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_some _ _ h
    obtain ⟨_, -, h⟩ := go_some _ _ h
    cases h
    show (σ.spent ||| 2 ^ g).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := g)]
  · unfold run; rw [need_neg fun c => c.2.2 h]; rfl
  · obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨m, hm, h⟩ := go_exc _ _ h
    obtain ⟨f, hf, h⟩ := go_some _ _ h
    cases h
    obtain ⟨lf, at'⟩ := mapM_at hf
    have lm := (read_ok hm).1
    refine ⟨rfl, rfl, rfl, m, hm, (decide_eq_true_iff).trans ⟨fun c => ?_, fun ⟨k, hk, c⟩ => ?_⟩, fun k hk c => ⟨?_, marks_set _ _ _ (.inr ?_)⟩⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem c
      exact ⟨k, by omega, (at' k (by omega)).trans (by rw [getElem!_pos f k hk, e])⟩
    · rw [← Option.some.inj ((at' k hk).symm.trans c), getElem!_pos f k (by omega)]; exact List.getElem_mem _
    · have lt := (others_mem.1 (List.getElem_mem (l := σ.others) (show k < _ by omega))).1
      rw [getElem!_pos σ.partners k (by simp [Sess.partners]; omega)]
      simp only [Sess.partners, List.getElem_map]
      rw [getElem!_pos σ.pairs.set _ lt]; exact List.getElem_mem _
    · have lp : k < σ.partners.length := by simp [Sess.partners]; omega
      rw [← Option.some.inj ((at' k hk).symm.trans c), getElem!_pos f k (by omega), getElem!_pos σ.partners k lp, ← List.getElem_zip (h := by simp; omega)]
      exact List.getElem_mem _
  · have no : σ.admitted L ≠ .ok () := fun e => by
      obtain ⟨-, a, b⟩ := Loaded.admits_ok.1 e
      rcases h with h | ⟨j, m, h⟩
      exacts [a h, (b j m).2 h]
    refine ⟨fun g x vw y h => ?_, fun c x y h => ?_, fun t h => no (passed_ok h).1⟩
    · obtain ⟨_, -, h⟩ := go_exc _ _ h
      obtain ⟨_, e, -⟩ := go_exc _ _ h
      exact no e
    · obtain ⟨_, e, -⟩ := go_exc _ _ h
      exact no e
  · unfold Loaded.written; split <;> rfl
end Refine.GlazeLasting.Check
