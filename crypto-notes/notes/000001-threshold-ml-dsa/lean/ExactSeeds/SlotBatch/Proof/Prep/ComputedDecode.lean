import ExactSeeds.SlotBatch.Statement.Dealers
import ExactSeeds.SlotBatch.Proof.ValuesPlain
/-! # The openings of a run, read back from their bits -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open scoped BigOperators

variable {N : ℕ} {D : Design N}
theorem at_lt {α : Type} [Zero α] (x : Fin D.n → α) {l : ℕ} (h : l < D.n) : D.at' x l = x ⟨l, h⟩ := dif_pos h
theorem at_ge {α : Type} [Zero α] (x : Fin D.n → α) {l : ℕ} (h : ¬ l < D.n) : D.at' x l = 0 := dif_neg h
theorem bits_num {m w : ℕ} (h : w ≤ m) (x : Fin m → Bit) (z : ℕ → Bit) (e : ∀ i : Fin m, i.val < w → x i = z i) :
    bits w x = num w z := num_congr fun i hi => by rw [dif_pos (hi.trans_le h), e _ hi]
theorem decode_congr (r : BatchReq N) {e e' : D.setting.Replies} (h : ∀ x, e (.opens x) = e' (.opens x))
    (h' : ∀ l, e (.diff l) = e' (.diff l)) : D.decode r e = D.decode r e' := by
  simp only [decode, h, h']
theorem split (a : ℕ) (k : Fin (6 * 256)) :
    (1536 * a + k) / 1536 = a ∧ (⟨(1536 * a + k) % 1536, Nat.mod_lt _ (by decide)⟩ : Fin (6 * 256)) = k :=
  ⟨by omega, Fin.ext (by show _ % _ = _; omega)⟩
theorem split' (P : Part) (i : ℕ) {j : ℕ} (h : j < (D.lay P).slots) :
    ((D.lay P).slots * i + j) / (D.lay P).slots = i ∧ ((D.lay P).slots * i + j) % (D.lay P).slots = j :=
  ⟨by rw [Nat.mul_add_div (D.lay P).pos, Nat.div_eq_of_lt h, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem through_in (r o v ρ i) : D.through r o v ρ (.inl i) = v i := by cases ρ <;> rfl
theorem through_node (r o v) {ρ : ℕ} {n : D.Node} (h : D.round n ≤ ρ) :
    D.through r o v ρ (.inr n) = D.through r o v (D.round n) (.inr n) := by
  induction h with
  | refl => rfl
  | @step m b ih => exact (if_neg (by have : D.round n ≤ m := b; omega)).trans ih

variable (x : Run D.batch) (fits : ∀ s, D.count x.r s ≤ D.n) {ρ : ℕ}
include fits
theorem before_top (h : D.times.top + 2 < ρ) : (D.before x.r x.opened ρ).top = x.top := by
  funext l
  by_cases c : l < D.n
  · simp only [before, decode, at_lt _ c]
    refine (bits_num le_rfl _ (bit (x.top l)) fun (i : Fin 3) _ => ?_).trans ?_
    · exact if_pos (show D.times.top + i.val < ρ by have := i.2; omega)
    rw [num_bit, Nat.mod_eq_of_lt]
    unfold Run.top
    split_ifs
    · have (a b c : Bit) : a.val + 2 * b.val + 4 * c.val < 2 ^ 3 := by revert a b c; decide
      exact this ..
    · decide
  · simp only [before, decode, at_ge _ c]
    exact (if_neg fun c' : l < D.lines x.r => c (c'.trans_le (fits .nonce))).symm
omit fits in
theorem diff_far {a : ℕ} (k) (h : ¬ 1536 * a + k.val < D.count x.r .round) : x.diff a k = 0 := by
  rw [Run.diff, if_neg fun c => h (by show _ < 1536 * _; omega)]; rfl
theorem before_diff (h : D.times.diff < ρ) : (D.before x.r x.opened ρ).diff = x.diff := by
  funext a k
  by_cases c : 1536 * a + k < D.n
  · have : D.when x.r (.diff ⟨_, c⟩) < ρ := by simp only [when]; split_ifs <;> omega
    simp only [before, decode, at_lt _ c, if_pos this, RingEquiv.symm_apply_apply, (split a k).1, (split a k).2]; rfl
  · simp only [before, decode, at_ge _ c]
    exact (diff_far x k fun c' => c (c'.trans_le (fits .round))).symm
omit fits in
theorem hidden_ge {G : Batch.Program N} (r high z) : 4 ≤ hiddenBits G r high z := by
  unfold hiddenBits
  split_ifs with c
  · rcases c.choose.1 with ⟨_ | _ | _, _ | _⟩ <;> decide
  · decide
omit fits in
theorem hidden_congr {G : Batch.Program N} {r} {a b : Use → ℕ → Option ℕ} (h : digitAt G r a = digitAt G r b) :
    hiddenBits G r a = hiddenBits G r b := by
  funext z
  simp only [hiddenBits, h]
omit fits in
theorem shown_at {u l} (hl : l < D.digits x.r u) : x.shown u l = shown (hiddenBits D.batch x.r x.shown (u, l)) (x.ten u l) := by
  rw [show hiddenBits D.batch x.r x.shown = _ from hidden_congr (digitAt_tops x.r x.ten)]
  exact if_pos hl
/-- The top four digits read back. -/
theorem before_high (h : D.times.high < ρ) (u : Use) (l : ℕ) : D.at' (fun l => bits 4 fun i : Fin 4 =>
    if D.times.opens (.high u l i) < ρ then D.opened x.r x.opened (.high u l i) else 0) l =
      if l < D.digits x.r u then x.ten u l / 64 else 0 := by
  by_cases c : l < D.n
  · have hb := hiddenBits_le (G := D.batch) x.r x.shown (u, l)
    have e₁ : bits 4 (fun i : Fin 4 => if D.times.opens (.high u ⟨l, c⟩ i) < ρ then D.opened x.r x.opened (.high u ⟨l, c⟩ i) else 0) =
        (x.shown u l).getD 0 / 2 ^ (6 - hiddenBits D.batch x.r x.shown (u, l)) % 2 ^ 4 := by
      rw [← num_bit]
      exact bits_num le_rfl _ _ fun i _ => (if_pos h).trans (bit_div ..).symm
    rw [at_lt _ c, e₁]
    split_ifs with a
    · have lt : x.ten u l < 2 ^ 10 := Nat.mod_lt _ (by decide)
      rw [shown_at x a, shown]
      split_ifs with z
      · simp [z]
      · rw [Option.getD_some, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hb]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [show x.shown u l = none from if_neg a]; simp
  · rw [at_ge _ c, if_neg fun c' : l < D.digits x.r u => c (c'.trans_le (fits (.digit u)))]
omit fits in
theorem slot_lt {P : Part} {i j : ℕ} (hi : i < made x.r P) (hj : j < (D.lay P).slots) :
    (D.lay P).slots * i + j < D.count x.r (.mask P) :=
  (Nat.add_lt_add_left hj _).trans_le (Nat.mul_le_mul_left _ hi)
theorem before_digit (h : D.times.high + 1 < ρ) : (D.before x.r x.opened ρ).digit = x.shown := by
  funext u l
  have high := before_high x fits (ρ := ρ) (by omega)
  have same : digitAt D.batch x.r (fun u l => if (if l < D.digits x.r u then x.ten u l / 64 else 0) = 0 then none
      else some (if l < D.digits x.r u then x.ten u l / 64 else 0)) = digitAt D.batch x.r x.shown :=
    digitAt_congr fun u l a => by
      rw [if_pos (show l < D.digits x.r u from a), shown_at x a, shown_ne]
      split_ifs with z <;> simp [z]
  simp only [before, decode, high, taker, same]
  by_cases a : l < D.digits x.r u
  swap
  · rw [if_neg a, if_pos rfl]
    exact (if_neg a).symm
  rw [if_pos a, shown_at x a, shown, hiddenBits]
  split_ifs with z c
  · rfl
  · obtain ⟨hi, hj, -, -⟩ := digitAt_some c.choose_spec
    have spec := c.choose_spec
    generalize c.choose = y at hi hj spec ⊢
    have hb := bits_le y.1
    have form : x.shown u l = some (x.ten u l / 2 ^ y.1.bits) := (tops_at spec).trans (if_neg z)
    have d : x.ten u l / 2 ^ y.1.bits / 2 ^ (6 - y.1.bits) = x.ten u l / 64 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hb]; rfl
    have two : 6 - y.1.bits ≤ 2 := by rcases y.1 with ⟨_ | _ | _, _ | _⟩ <;> decide
    rw [Option.elim_some, at_lt _ ((slot_lt x hi hj).trans_le (fits _)),
      bits_num two _ (bit (x.ten u l / 2 ^ y.1.bits)) fun i lt => by
        simp only [if_pos (show D.times.opens (.mid y.1 _ i) < ρ from h), opened, (split' _ y.2.1 hj).1, (split' _ y.2.1 hj).2]
        rw [show digitAt D.batch x.r x.opened.digit _ _ _ = _ from spec, Option.elim_some, if_pos lt]
        exact congrArg (fun o : Option ℕ => bit (o.getD 0) i) form,
      num_bit, ← d, Nat.div_add_mod]
  · rfl
theorem before_theta (h : D.times.high + 1 < ρ) (h' : D.times.theta < ρ) : (D.before x.r x.opened ρ).theta = x.opened.theta := by
  funext u i j
  show (digitAt D.batch x.r (D.before x.r x.opened ρ).digit u i j).map _ = _
  rw [before_digit x fits h]
  have th : x.opened.theta u i j = (digitAt D.batch x.r x.shown u i j).map (x.link u i j) := rfl
  cases e : digitAt D.batch x.r x.shown u i j with
  | none => rw [th, e]; rfl
  | some l =>
    obtain ⟨hi, hj, -, -⟩ := digitAt_some e
    rw [e] at th
    rw [th, Option.map_some, Option.map_some, at_lt _ ((slot_lt x hi hj).trans_le (fits _)),
      bits_num (bits_le u) _ (bit (x.link u i j l)) fun k _ => by
        simp only [if_pos (show D.times.opens (.theta u _ k) < ρ from h'), opened, (split' _ i hj).1, (split' _ i hj).2, th]; rfl,
      num_bit, Nat.mod_eq_of_lt (show x.link u i j l < _ from num_lt ..)]
omit fits in
/-- An opening out of use is zero on each run. -/
theorem opened_idle {o : Opening D.n} (h : ¬ D.InUse x.r o) : D.opened x.r x.opened o = 0 := by
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  have seat {u : Use} {l : ℕ} {z} (e : digitAt D.batch x.r x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) = some z) :
      l < D.count x.r (.mask u.1) := Nat.div_add_mod l _ ▸ slot_lt x (digitAt_some e).1 (digitAt_some e).2.1
  cases o with
  | top l e => exact (congrArg (bit · e) (if_neg fun c => h (lt_max_of_lt_right c))).trans (zero _)
  | high u l e => exact (congrArg (fun o : Option ℕ => bit (o.getD 0) _) (if_neg h)).trans (zero _)
  | mid u l e =>
    change (digitAt D.batch x.r x.shown _ _ _).elim 0 _ = 0
    cases c : digitAt D.batch x.r x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) with
    | none => rfl
    | some z => exact if_neg fun lt => h ⟨seat c, lt⟩
  | theta u l e =>
    change bit (((digitAt D.batch x.r x.shown _ _ _).map (x.link u _ _)).getD 0) e = 0
    cases c : digitAt D.batch x.r x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) with
    | none => exact zero _
    | some z => exact (congrFun (bit_num ..) _).trans (if_neg fun lt => h ⟨seat c, lt⟩)
end ExactSeeds.SlotBatch.Prep.Proof
