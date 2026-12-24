import Aggregate.Unregistered.Proof.Key.MoveCore

namespace Aggregate.Circuit.Unregistered.Move

open Aggregate.Circuit.Unregistered

def xs (v : Var → Bool) (l : List Var) : Bool := l.foldr (fun x b => v x ^^ b) false

theorem xs_nil (v : Var → Bool) : xs v [] = false := rfl
theorem xs_cons (v : Var → Bool) (x : Var) (l : List Var) : xs v (x :: l) = (v x ^^ xs v l) := rfl

theorem xs_append (v : Var → Bool) : ∀ l m : List Var, xs v (l ++ m) = (xs v l ^^ xs v m)
  | [], m => by simp [xs_nil]
  | x :: l, m => by rw [List.cons_append, xs_cons, xs_cons, xs_append v l m, Bool.xor_assoc]

theorem eval_eq (v : Var → Bool) (k : Bool) : ∀ l : List Var, Lin.eval v ⟨l, k⟩ = (xs v l ^^ k)
  | [] => by simp [Lin.eval, xs_nil]
  | x :: l => by
    have := eval_eq v k l
    unfold Lin.eval at this ⊢
    rw [List.foldr_cons, this, xs_cons, Bool.xor_assoc]

theorem eval_pos (v : Var → Bool) (x : Var) : (pos x).eval v = v x := by simp [pos, Lin.eval]
theorem eval_nil (v : Var → Bool) : nil.eval v = false := rfl

theorem places_le {s b : ℕ} (h : s ≤ b) : places b ≤ places s := by
  unfold places; split_ifs <;> omega

theorem places_280 (b : ℕ) : places b ≤ 280 := by unfold places; split_ifs <;> omega

variable {v : Var → Bool}

theorem flag_eq (hc : Counted v) {p : ℕ} (h1 : 1 ≤ p) (hp : p < 280) :
    v (.cnt 0 (p - 1)) = (v (.cnt 0 p) ^^ ref v p) := by
  rw [hc.1 0 (by omega) p hp, hc.1 0 (by omega) (p - 1) (by omega), Nat.sub_add_cancel h1, refs_succ]
  cases ref v p
  · simp
  · simp only [Bool.toNat_true, Nat.testBit_zero, Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one (refs (ref v) p) with h | h
    · have : (refs (ref v) p + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (refs (ref v) p + 1) % 2 = 0 := by omega
      simp [h, this]

theorem sum_moves {b p : ℕ} (hb : b < 5) (hp : p < places b) (h2 : 2 ^ b ≤ p)
    (ih : ∀ s < b, ∀ i < takers s, v (.tk s i) = mv (ref v) s i) : ∀ c ≤ b,
    xs v ((List.range c).flatMap fun s => (if p + 2 ^ s < places s then [Var.tk s p] else []) ++ [Var.tk s (p - 2 ^ s)]) =
      (occ (ref v) 0 p ^^ occ (ref v) c p)
  | 0, _ => by simp [xs_nil]
  | c + 1, hc => by
    have hcb : c < b := hc
    have hpow : 2 ^ c ≤ p := le_trans (Nat.pow_le_pow_right (by norm_num) hcb.le) h2
    have p1 := places_le (show c + 1 ≤ b from hc)
    have p0 := places_le hcb.le
    have p280 : places c = 280 := by unfold places; rw [if_pos (by omega)]
    have e1 : xs v (if p + 2 ^ c < places c then [Var.tk c p] else []) = mv (ref v) c p := by
      split_ifs with h
      · rw [xs_cons, xs_nil, Bool.xor_false, ih c hcb p (by unfold takers; omega)]
      · rw [xs_nil, mv_far _ (by omega)]
    have e2 : xs v [Var.tk c (p - 2 ^ c)] = mv (ref v) c (p - 2 ^ c) := by
      have key : ∀ m, m ≤ p → p - m < min (places (c + 1)) (places c - m) := fun m hm => by omega
      rw [xs_cons, xs_nil, Bool.xor_false, ih c hcb _ (key _ hpow)]
    rw [List.range_succ, List.flatMap_append, xs_append, sum_moves hb hp h2 ih c hcb.le, List.flatMap_singleton,
      xs_append, e1, e2, occ_succ _ c hpow, Bool.xor_assoc]

theorem tk_eq (hs : Sys v) (hc : Counted v) : ∀ b < 5, ∀ i < takers b, v (.tk b i) = mv (ref v) b i := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb i hi
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hp : i + 2 ^ b < places b := by unfold takers at hi; omega
    have h280 : i + 2 ^ b < 280 := lt_of_lt_of_le hp (places_280 b)
    have h := hs.tk b hb i hi
    have hsum := sum_moves hb hp (Nat.le_add_left _ _) (fun s hs' => ih s hs' (by omega)) b le_rfl
    have hf := flag_eq hc (show 1 ≤ i + 2 ^ b by omega) h280
    have hbit : v (.cnt b (i + 2 ^ b)) = (cnt (ref v) (i + 2 ^ b)).testBit b := hc.1 b hb _ h280
    unfold Con.Ok cTk at h
    simp only [eval_pos] at h
    rw [eval_eq, xs_append, xs_append, hsum, xs_cons, xs_nil, hf, occ_zero _ h280] at h
    rw [← h, mv_eq, ← hbit]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [occ_zero _ h280]
      simp only [lt_irrefl, if_false, xs_nil, decide_false]
      cases v (.cnt 0 (i + 2 ^ 0)) <;> cases ref v (i + 2 ^ 0) <;> rfl
    · simp only [hb0, if_true, xs_cons, xs_nil, decide_true]
      cases v (.cnt 0 (i + 2 ^ b)) <;> cases ref v (i + 2 ^ b) <;> cases occ (ref v) b (i + 2 ^ b) <;>
        cases v (.cnt b (i + 2 ^ b)) <;> rfl

theorem val_step (hs : Sys v) {b i e : ℕ} (hb : b < 5) (hi : i < places (b + 1)) (he : e < 23) :
    v (.val (b + 1) i e) =
      if i + 2 ^ b < places b ∧ v (.tk b i) = true then v (.val b (i + 2 ^ b) e) else v (.val b i e) := by
  have h := hs.val b hb i hi e he
  unfold Con.Ok cVal at h
  by_cases hp : i + 2 ^ b < places b
  · rw [if_pos hp] at h
    simp only [eval_pos, eval_eq, xs_cons, xs_nil] at h
    simp only [hp, true_and]
    revert h
    cases v (.tk b i) <;> cases v (.val b i e) <;> cases v (.val b (i + 2 ^ b) e) <;> cases v (.val (b + 1) i e) <;> simp
  · rw [if_neg hp] at h
    simp only [eval_nil, eval_eq, xs_cons, xs_nil] at h
    simp only [hp, false_and, if_false]
    revert h
    cases v (.val b i e) <;> cases v (.val (b + 1) i e) <;> simp

theorem val_eq (hs : Sys v) (hc : Counted v) {a e : ℕ} (ha : Kept (ref v) a) (he : e < 23) :
    ∀ b ≤ 5, pl (ref v) b a < places b → v (.val b (pl (ref v) b a) e) = v (.val 0 a e)
  | 0, _, _ => by rw [pl_zero]
  | b + 1, hb, hp => by
    have hb' : b < 5 := hb
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hle := places_le (show b ≤ b + 1 by omega)
    rw [val_step hs hb' hp he]
    cases hbit : (cnt (ref v) a).testBit b
    · have e1 := (pl_succ _ b ha).2 hbit
      rw [if_neg, e1, val_eq hs hc ha he b hb'.le (by omega)]
      rintro ⟨h1, h2⟩
      rw [tk_eq hs hc b hb' _ (by unfold takers; omega)] at h2
      obtain ⟨c, hc', ec, hcb⟩ := (mv_iff _ _ _).1 h2
      have e2 := (pl_succ _ b hc').1 hcb
      have : a = c := pl_inj _ (b + 1) ha hc' (by omega)
      subst this; omega
    · have e1 := (pl_succ _ b ha).1 hbit
      have hin : pl (ref v) (b + 1) a + 2 ^ b < places b := by
        have h1 := pl_le (ref v) b a
        have h2 := ha.1
        by_cases h3 : b ≤ 3
        · unfold places; rw [if_pos h3]; omega
        · obtain rfl : b = 4 := by omega
          have : places (4 + 1) = 256 := rfl
          have : places 4 = 272 := rfl
          omega
      rw [if_pos, e1, val_eq hs hc ha he b hb'.le (by omega)]
      refine ⟨hin, ?_⟩
      rw [tk_eq hs hc b hb' _ (by unfold takers; omega)]
      exact (mv_iff _ _ _).2 ⟨a, ha, e1.symm, hbit⟩

theorem take_eq (g : ℕ → Bool) (x y : ℕ → ℕ) (m n : ℕ) (hlen : m ≤ refs g n)
    (h : ∀ a < n, g a = true → refs g a < m → y (refs g a) = x a) :
    (List.range m).map y = (((List.range n).filter g).map x).take m := by
  have hlen' : m ≤ ((List.range n).filter g).length := hlen
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_take, List.length_map]; omega)
    fun i h1 _ => ?_
  have hi : i < m := by simpa using h1
  obtain ⟨a1, a2, a3⟩ := filter_rank g n i (by omega)
  have := h _ a1 a2 (by omega)
  rw [a3] at this
  simpa only [List.getElem_map, List.getElem_range, List.getElem_take] using this

end Aggregate.Circuit.Unregistered.Move

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Move

theorem move_sound : MoveSound := by
  intro v hs hc
  have h6 := hc.2
  refine take_eq (fun a => !ref v a) (num v 0) (num v 5) 256 280 ?_ fun a a1 a2 a3 => ?_
  · have h1 := refs_not (ref v) 280
    omega
  · have ha : Kept (ref v) a := ⟨a1, by simpa using a2⟩
    have hpl : pl (ref v) 5 a = refs (fun a => !ref v a) a := by
      have h3 := refs_not (ref v) a
      have h4 := cnt_kept _ ha
      have h5 := (refs_le (ref v) a1.le).1
      unfold pl
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    unfold num
    refine Finset.sum_congr rfl fun e he => ?_
    have := val_eq hs hc ha (Finset.mem_range.1 he) 5 le_rfl (by rw [hpl]; exact a3)
    rw [hpl] at this
    rw [this]

end Aggregate.Circuit.Unregistered
