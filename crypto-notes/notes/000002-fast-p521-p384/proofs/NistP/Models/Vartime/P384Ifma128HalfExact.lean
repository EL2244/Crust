import NistP.Models.Vartime.P384Ifma128Half
import NistP.Models.Vartime.P384Ifma128Decides
import NistP.Models.Vartime.ColumnRels
import Batteries.Tactic.OpenPrivate
/-!
# P-384, IFMA on two lanes, four numbers of half the length: `Z = 0` only if a relation of the columns holds
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma128.Half
open NistP.Formulas NistP.Vartime
open private signed_ok co_ok five_lt index_spec upper_step step_at bits_spec oddPair_spec from NistP.Models.Vartime.P384Ifma128Half

/-- The digit of number `t` at place `c`, and the value of its digits from `c` up; `x t` holds the bits of the digits. -/
def col (x : ℕ → ℕ) (t c : ℕ) : ℤ := 2 * five (x t) c - 31

def up (x : ℕ → ℕ) (t c : ℕ) : ℤ := upper (x t) c

theorem columns {x : ℕ → ℕ} (h : ∀ t < 4, x t < 32 ^ 39) : Columns 39 5 31 (col x) (up x) where
  top t ht := by rw [up, upper, Nat.div_eq_of_lt (h t ht)]; rfl
  step t _ c hc := by rw [up, up, col, upper_step _ hc]; ring
  odd t _ c _ := by rw [col]; omega
  size t _ c _ := by have := five_lt (x t) c; rw [col, abs_le]; omega

private theorem factor_ne {p q : ℕ → P384.F × P384.F} {A B : ℕ → P384.Point} {f : P384.F} (hf : f ≠ 0)
    (h : ∀ j < 40, Rep.jacN (A j) (p j).1 (p j).2 f ∧ Rep.jacN (B j) (q j).1 (q j).2 f ∧ Apart (B j) (A j)) : f * factor p q ≠ 0 := by
  have : ∀ n ≤ 40, without (fun j => (q j).1 - (p j).1) 40 n ≠ 0 := fun n => by
    induction n with
    | zero => exact fun _ => one_ne_zero
    | succ n ih =>
      intro hn
      obtain ⟨a, b, k⟩ := h n (by omega)
      rw [without, ite_eq_right (by omega)]
      exact mul_ne_zero (ih (by omega)) ((Over.sub_ne_zero_iff hf b.over.1 a.over.1).2
        ⟨sub_ne_zero.2 k.1, fun e => k.2 (eq_neg_of_add_eq_zero_left e)⟩)
  exact mul_ne_zero hf (mul_ne_zero two_ne384 (this 40 le_rfl))

theorem sum_ne {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1) {P Q : P384.Point}
    {tP tQ g : ℕ → P384.F × P384.F} {f : P384.F}
    (hP : ∀ i : ℕ, i < 16 → Rep.jacN ((2 * (i : ℤ) + 1) • P) (tP i).1 (tP i).2 f)
    (hQ : ∀ i : ℕ, i < 16 → Rep.jacN ((2 * (i : ℤ) + 1) • Q) (tQ i).1 (tQ i).2 f) (hg : Constants g) {x : ℕ → ℕ}
    (hx : ∀ t < 4, x t < 32 ^ 39) (h : NoRel P Q 39 (col x) (up x)) :
    (sum tP tQ g (x 0) (x 1) (x 2) (x 3) third quarter f).2.2 ≠ 0 := by
  let σ := fun t j => decide (five (x t) j < 16)
  let Γ := fun j => (col x 2 j + col x 3 j * 2 ^ 192) • P384.G
  have rel : ∀ j < 40, Apart (col x 1 j • Q) (col x 0 j • P) ∧ Apart (col x 0 j • P + col x 1 j • Q) (Γ j) := fun j hj => by
    obtain ⟨k1, k2, k3, k4, -⟩ := h.at (c := min j 38) (by omega)
    have e : ∀ t, col x t (min j 38) = col x t j := fun t => by simp only [col, five, min_assoc, min_self]
    simp only [e] at k1 k2 k3 k4
    exact ⟨.of ⟨by rwa [add_comm], fun z => k2 (by rw [← neg_sub, z, neg_zero])⟩, .of ⟨k3, k4⟩⟩
  have first : ∀ j, Rep.jacN (sgn (σ 0 j) • col x 0 j • P) (ofP tP (x 0) j).1 (ofP tP (x 0) j).2 f ∧
      Rep.jacN (sgn (σ 0 j) • col x 1 j • Q) (ofQ tQ (x 0) (x 1) j).1 (ofQ tQ (x 0) (x 1) j).2 f := fun j => by
    obtain ⟨ia, ea⟩ := index_spec (five_lt (x 0) j)
    obtain ⟨ib, eb⟩ := index_spec (five_lt (x 1) j)
    have a := hP _ ia
    have b := signed_ok (hQ _ ib) (σ 0 j ^^ σ 1 j)
    rw [ea, mul_smul] at a
    rw [eb, sgn_xor] at b
    refine ⟨a, cast (congrArg (Rep.jacN · _ _ f) ?_) b⟩
    simp only [col, σ]
    cases decide (five (x 1) j < 16) <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> module
  have f₁ := factor_ne (hP 0 (by omega)).over.2 fun j hj => ⟨(first j).1, (first j).2, (rel j hj).1.signs _ _⟩
  generalize ef : f * factor (ofP tP (x 0)) (ofQ tQ (x 0) (x 1)) = f' at f₁
  have next : ∀ j < 40, Rep.jacN (sgn (σ 3 j) • Γ j) (ofG g (x 2) (x 3) f' j).1 (ofG g (x 2) (x 3) f' j).2 f' ∧
      Rep.jacN (sgn (σ 3 j) • (col x 0 j • P + col x 1 j • Q))
        (signed (σ 0 j ^^ σ 3 j) (level (ofP tP (x 0)) (ofQ tQ (x 0) (x 1)) j)).1
        (signed (σ 0 j ^^ σ 3 j) (level (ofP tP (x 0)) (ofQ tQ (x 0) (x 1)) j)).2 f' := fun j hj => by
    obtain ⟨ie, ee⟩ := index_spec (five_lt (x 3) j)
    have ld := five_lt (x 2) j
    have hG := hg (if five (x 3) j < 16 then 31 - five (x 2) j else five (x 2) j) (by split <;> omega) _ ie
    have l := signed_ok (level_ok hj (first j).1 (first j).2 (ef ▸ f₁)) (σ 0 j ^^ σ 3 j)
    rw [ef, sgn_xor] at l
    refine ⟨⟨_, _, hG.congr ?_, f₁, by simp only [ofG]; ring, by simp only [ofG]; ring⟩, ?_⟩
    · have ed : (((if five (x 3) j < 16 then 31 - five (x 2) j else five (x 2) j : ℕ) : ℤ)) * 2 - 31 =
          sgn (σ 3 j) * (2 * five (x 2) j - 31) := by
        unfold sgn
        split <;> simp only [σ, *, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega
      rw [mul_comm 2, ed, ee]
      simp only [Γ, col, σ]
      generalize (2 : ℤ) ^ 192 = w
      module
    · convert l using 1
      cases σ 0 j <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> module
  have f₂ := factor_ne f₁ fun j hj => ⟨(next j hj).1, (next j hj).2, (rel j hj).2.signs _ _⟩
  let C := fun j => col x 0 j • P + col x 1 j • Q + Γ j
  let U := fun c => up x 0 c • P + up x 1 c • Q + (up x 2 c + up x 3 c * 2 ^ 192) • P384.G
  have st : ∀ c < 39, U c = (2 : ℤ) ^ 5 • U (c + 1) + C c := fun c hc => by
    have := fun t ht => (columns hx).step t ht c hc
    simp only [U, C, Γ, this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]
    generalize (2 : ℤ) ^ 192 = w
    module
  have op : ∀ j < 39, ((steps (x 3)).getD j default).operand (fun j => sgn (σ 3 j) • C j) = C j := fun j hj => by
    rw [step_at _ hj, PosStep.operand, PosStep.digit, smul_smul]
    simp only [σ]
    cases decide (five (x 3) j < 16) <;> simp [sgn]
  have len : (steps (x 3)).length = 39 := by simp [steps]
  have up' : rising (steps (x 3)) := by simp [steps, List.range, List.range.loop, rising]
  have acc : ∀ m ≤ 38, accBefore (fun j => sgn (σ 3 j) • C j) (steps (x 3)) (38 - m) + C (38 - m) = U (38 - m) := fun m => by
    induction m with
    | zero =>
      intro
      have := accBefore_last (fun j => sgn (σ 3 j) • C j) (steps (x 3))
      rw [len] at this
      rw [this, st 38 (by omega)]
      simp [U, (columns hx).top]
    | succ m ih =>
      intro hm
      rw [accBefore_succ _ up' (by omega), op _ (by omega), stepGap, step_at _ (by omega), step_at _ (by omega), st _ (by omega),
        show 38 - (m + 1) + 1 = 38 - m by omega, ih (by omega), show 5 * (38 - m) - 5 * (38 - (m + 1)) = 5 by omega]
  rw [sum, ef, second]
  refine run_decides h3 h4 (T := fun j => sgn (σ 3 j) • C j) up' (fun h => by simp [h] at len) (fun j hj => ?_) f₂ ?_
  · rw [len] at hj
    obtain ⟨u, v, a, -, ex, ey⟩ := level_ok (i := j) (by omega) (next j (by omega)).1 (next j (by omega)).2 f₂
    refine ⟨u, v, ?_, mul_ne_zero (num_ne two_ne384 three_ne384 1 1 (by norm_num)) f₂, by simp only [σ] at ex; simp only [ex]; ring,
      by simp only [σ] at ey; simp only [ey]; ring⟩
    rw [op j hj, step_at _ hj]
    exact a.congr (by simp only [C, σ]; module)
  · rintro ⟨i, hi, e⟩
    rw [len] at hi
    have a := acc (38 - i) (by omega)
    rw [show 38 - (38 - i) = i by omega] at a
    obtain ⟨-, -, -, -, k5, k6⟩ := h.at (c := i) (by omega)
    rw [op i (by omega)] at e
    rcases e with e | e <;> rw [e] at a
    · exact k6 (show U i - (2 : ℤ) • C i = 0 by rw [← a]; module)
    · exact k5 (show U i = 0 by rw [← a, neg_add_cancel])

/-- The bits of the digits of the four numbers. -/
def numbers (a b d e : ℤ) (t : ℕ) : ℕ := bits ([a, b, (oddPair d e).1, (oddPair d e).2].getD t 0)

/-- The relations `α P + β Q + γ G = 0` at which the sum may be inconclusive. -/
def halfRels (a b d e : ℤ) : List (ℤ × ℤ × ℤ) := (columnRels 39 (col (numbers a b d e)) (up (numbers a b d e))).map Four.three

theorem numbers_spec {a b d e : ℤ} (h : Ok a b d e) : ∀ t < 4, numbers a b d e t < 32 ^ 39 ∧
    up (numbers a b d e) t 0 = [a, b, (oddPair d e).1, (oddPair d e).2].getD t 0 := fun t ht => by
  obtain ⟨oa, ob, la, lb, ld, le⟩ := h
  obtain ⟨od, oe, md, me, -⟩ := oddPair_spec ld le
  rw [up, numbers]
  generalize oddPair d e = y at *
  interval_cases t
  exacts [bits_spec (x := a) oa (by omega), bits_spec (x := b) ob (by omega), bits_spec od md, bits_spec oe me]

/-- STATUS: P-384, IFMA on two lanes, variable time: for numbers that pass the tests and a set mask, the model for half-size numbers
gives `Z = 0` only if one of the relations `halfRels a b d e` holds. -/
theorem coreHalf_exact {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1) {g : ℕ → P384.F × P384.F} (hg : Constants g)
    {P Q : P384.Point} {p q : P384.F × P384.F} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2) {a b d e : ℤ} (h : Ok a b d e)
    (z : (coreHalf g third quarter a b d e true p q).2.2 = 0) :
    ∃ r ∈ halfRels a b d e, r.1 • P + r.2.1 • Q + r.2.2 • P384.G = 0 := by
  by_contra n
  rw [coreHalf, ite_eq_left ⟨rfl, h⟩] at z
  exact sum_ne h3 h4 (multiple_ok hP (co_ok hQ 15 le_rfl).1) (mul_comm (co p 15).Z _ ▸ multiple_ok hQ (co_ok hP 15 le_rfl).1) hg
    (x := numbers a b d e) (fun t ht => (numbers_spec h t ht).1) (fun r hr e => n ⟨_, List.mem_map_of_mem hr, e⟩) z

theorem halfRels_length (a b d e) : (halfRels a b d e).length = 234 := by rw [halfRels, List.length_map, length_columnRels]

/-- STATUS: P-384, IFMA on two lanes: for numbers that pass the tests, no relation of `halfRels` has a coefficient of the first point that vanishes modulo `n`. -/
theorem halfRels_ne {a b d e : ℤ} (h : Ok a b d e) : ∀ r ∈ halfRels a b d e, ¬ (P384.n : ℤ) ∣ r.1 := fun _ hq => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (columns fun t ht => (numbers_spec h t ht).1).three_ne (by omega) (by norm_num) (by decide +kernel) hr

end NistP.Models.Vartime.P384Ifma128.Half
