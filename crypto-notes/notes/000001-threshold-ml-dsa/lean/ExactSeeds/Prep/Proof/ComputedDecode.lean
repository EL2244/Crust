import ExactSeeds.Prep.Statement.Dealers
import ExactSeeds.Proof.BatchPlain
/-! # The openings of a run, read back from their bits -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.Proof.Batch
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
theorem before_digit (h : D.times.high + 1 < ρ) : (D.before x.r x.opened ρ).digit = x.shown := by
  funext u l
  by_cases c : l < D.n
  · have hb := bits_le u
    have hb' : 4 ≤ u.bits := by rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
    have e₁ : bits 4 (fun i : Fin 4 => if D.times.opens (.high u ⟨l, c⟩ i) < ρ then D.opened x.opened (.high u ⟨l, c⟩ i) else 0) =
        (x.shown u l).getD 0 / 2 ^ (6 - u.bits) % 2 ^ 4 := by
      rw [← num_bit]
      exact bits_num le_rfl _ _ fun i _ => (if_pos (show D.times.high < ρ by omega)).trans (bit_div ..).symm
    have e₂ : bits (6 - u.bits) (fun i : Fin 2 => if D.times.opens (.mid u ⟨l, c⟩ i) < ρ then
        D.opened x.opened (.mid u ⟨l, c⟩ i) else 0) = (x.shown u l).getD 0 % 2 ^ (6 - u.bits) := by
      rw [← num_bit]
      exact bits_num (by omega) _ _ fun i hi => (if_pos h).trans (if_pos hi)
    simp only [before, decode, at_lt _ c, e₁, e₂]
    cases e : x.shown u l with
    | none => simp
    | some s =>
      have : x.ten u l / 64 ≠ 0 ∧ x.ten u l / 2 ^ u.bits = s := by
        unfold Run.shown Lines.shown at e
        split_ifs at e with a b
        exact ⟨b, Option.some.inj e⟩
      have lt : x.ten u l < 2 ^ 10 := Nat.mod_lt _ (by decide)
      have d : s / 2 ^ (6 - u.bits) = x.ten u l / 64 := by
        rw [← this.2, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hb]; rfl
      rw [Option.getD_some, d, Nat.mod_eq_of_lt (by omega), if_neg this.1, ← d, Nat.div_add_mod]
  · simp only [before, decode, at_ge _ c, if_true]
    exact (if_neg fun c' : l < D.digits x.r u => c (c'.trans_le (fits (.digit u)))).symm
omit fits in
theorem slot_lt {P : Part} {i j : ℕ} (hi : i < made x.r P) (hj : j < (D.lay P).slots) :
    (D.lay P).slots * i + j < D.count x.r (.mask P) :=
  (Nat.add_lt_add_left hj _).trans_le (Nat.mul_le_mul_left _ hi)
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
end ExactSeeds.Prep.Proof
