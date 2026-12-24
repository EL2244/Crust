import Refine.Flat203.Proof.Registered
import Aggregate.Inner.Proof.Verifier.Twist
/-! # The closed forms of the tests on the tree of powers -/
noncomputable section
namespace Refine.Flat203.Reg
open Finset Aggregate.Iop Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.Sum (sum_eqv_add sum_eqv_one eqv_add sum_pow_add)
open Aggregate.Iop.Inner.XLink (sqrt rt rt_add_pow)
open Aggregate.Flat (cat)
open Aggregate.Registered (Rows base bits bitAt generator)
variable {E : Type} [Field E] [CharP E 2]

theorem two_zero : (2 : E) = 0 := CharTwo.two_eq_zero
theorem sum_eqv_eqv (n : ℕ) (p q : ℕ → E) : ∑ x ∈ range (2 ^ n), eqv n p x * eqv n q x = eqPt n q p := by
  induction n with
  | zero => simp [eqv, eqPt]
  | succ n ih =>
    rw [sum_pow_add n 1, eqPt, prod_range_succ, ← eqPt, ← ih, sum_mul, pow_one, sum_range_succ, sum_range_one, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [eqv_add (mem_range.1 hj), eqv_add (mem_range.1 hj), eqv_add (mem_range.1 hj), eqv_add (mem_range.1 hj)]
    simp only [eqv, prod_range_one, Nat.add_zero, Nat.zero_testBit, Nat.testBit_zero, Bool.false_eq_true, if_false]
    simp only [decide_true, if_true]
    linear_combination ((∏ b ∈ range n, if j.testBit b then p b else 1 + p b) *
      (∏ b ∈ range n, if j.testBit b then q b else 1 + q b) * (p n * q n)) * two_zero (E := E)
omit [CharP E 2] in
theorem sum_cut {n m : ℕ} (h : m ≤ n) (f : ℕ → E) (h0 : ∀ x, m ≤ x → f x = 0) : ∑ x ∈ range n, f x = ∑ x ∈ range m, f x :=
  (sum_subset (range_subset_range.2 h) fun x _ hx => h0 x (by simpa using hx)).symm
omit [CharP E 2] in
/-- A table that holds 2^(k+4) places and then 2^k more. -/
theorem sum_places (k : ℕ) (p f : ℕ → E) (h0 : ∀ x, 2 ^ (k + 4) + 2 ^ k ≤ x → f x = 0) :
    ∑ x ∈ range (2 ^ (k + 5)), eqv (k + 5) p x * f x = (1 + p (k + 4)) * ∑ x ∈ range (2 ^ (k + 4)), eqv (k + 4) p x * f x +
      p (k + 4) * eqv 4 (drop k p) 0 * ∑ x ∈ range (2 ^ k), eqv k p x * f (2 ^ (k + 4) + x) := by
  rw [show k + 5 = k + 4 + 1 from rfl, sum_eqv_add, pow_one, sum_range_succ, sum_range_one, mul_sum, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun x _ => by simp [eqv]; ring) ?_
  rw [sum_cut (m := 2 ^ k) (Nat.pow_le_pow_right two_pos (by omega)) _ fun x hx => by rw [h0 _ (by omega), mul_zero]]
  refine sum_congr rfl fun x hx => ?_
  have := eqv_add (mem_range.1 hx) 4 0 p
  rw [mul_zero, zero_add] at this
  rw [this, mul_one]
  simp only [eqv, prod_range_one, Nat.add_zero, Nat.testBit_zero, decide_true, if_true, drop]
  ring

/-! ## The twist -/

/-- The weight of the bits that take the power 2^a. -/
def atPower (bases weights : ℕ → E) (a : ℕ) : E := ∑ g ∈ range 24, if a < bits g then bases g * weights (bitAt g a) else 0
/-- The term of the power 2^a, for the point pt on leaves, and the points x on places and b on bases. -/
def twistTerm (hx : ℕ) (pt x b : ℕ → E) (a : ℕ) : E :=
  (1 + x (hx + 4)) * atPower (eqv 5 b) (eqv 9 (cat 6 pt (drop 10 pt))) a * eqPt (hx + 4) (cat 4 (drop 6 pt) (drop 14 pt)) x +
    x (hx + 4) * eqv 4 (drop hx x) 0 * (pt 10 * pt 11 * pt 12) * atPower (eqv 5 b) (eqv 10 pt) a * eqPt hx (drop 14 pt) x

omit [CharP E 2] in
theorem map_eqv (φ : E →+* E) (n : ℕ) (p : ℕ → E) (j : ℕ) : φ (eqv n p j) = eqv n (fun k => φ (p k)) j := by
  simp only [eqv, map_prod, apply_ite φ, map_add, map_one]
omit [CharP E 2] in
theorem map_twistTerm (φ : E →+* E) (hx : ℕ) (pt x b : ℕ → E) (a : ℕ) :
    φ (twistTerm hx pt x b a) = twistTerm hx (fun k => φ (pt k)) (fun k => φ (x k)) (fun k => φ (b k)) a := by
  have hc : ∀ (m : ℕ) (u v : ℕ → E) k, φ (cat m u v k) = cat m (fun k => φ (u k)) (fun k => φ (v k)) k := fun m u v k => by
    unfold cat; split <;> rfl
  simp only [twistTerm, atPower, eqPt, map_add, map_mul, map_one, map_sum, map_prod, apply_ite φ, map_zero, map_eqv, hc]
  rfl

theorem ext_twist [Fintype E] (o : Rows) (pt t : ℕ → E) (a : ℕ) : ext2 (o.hx + 5) 5 (o.twist pt a) t =
    twistTerm o.hx (fun k => sqrt^[a] (pt k)) t (drop (o.hx + 5) t) a := by
  set q : ℕ → E := fun k => sqrt^[a] (pt k)
  have inner : ∀ (w : ℕ → E) (c : E), ∑ g ∈ range (2 ^ 5), eqv 5 (drop (o.hx + 5) t) g *
      (if g < 24 ∧ a < bits g then w (bitAt g a) * c else 0) = atPower (eqv 5 (drop (o.hx + 5) t)) w a * c := fun w c => by
    rw [sum_cut (m := 24) (by norm_num) _ fun g hg => by rw [if_neg (by omega), mul_zero], atPower, sum_mul]
    refine sum_congr rfl fun g hg => ?_
    have := mem_range.1 hg
    by_cases h : a < bits g <;> simp [h, this, mul_assoc]
  have e : ext2 (o.hx + 5) 5 (o.twist pt a) t = ∑ x ∈ range (2 ^ (o.hx + 5)), eqv (o.hx + 5) t x *
      ∑ g ∈ range (2 ^ 5), eqv 5 (drop (o.hx + 5) t) g * o.twist pt a x g :=
    sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun g _ => mul_assoc ..
  rw [e, sum_places _ _ _ fun x hx => sum_eq_zero fun g _ => by
    have : ¬ x < 2 ^ (o.hx + 4) := ((Nat.le_add_right _ _).trans hx).not_gt
    simp [Rows.twist, this, hx.not_gt], twistTerm, ← sum_eqv_eqv, ← sum_eqv_eqv, mul_assoc (1 + _), mul_sum, mul_sum, mul_sum, mul_sum,
    mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
  · have := inner (eqv 9 (cat 6 q (drop 10 q))) (eqv (o.hx + 4) (cat 4 (drop 6 q) (drop 14 q)) x)
    simp only [Rows.twist, if_pos (mem_range.1 hx)]
    rw [this]; ring
  · have := inner (fun k => q 10 * q 11 * q 12 * eqv 10 q k) (eqv o.hx (drop 14 q) x)
    have h2 : atPower (eqv 5 (drop (o.hx + 5) t)) (fun k => q 10 * q 11 * q 12 * eqv 10 q k) a =
        q 10 * q 11 * q 12 * atPower (eqv 5 (drop (o.hx + 5) t)) (eqv 10 q) a := by
      rw [atPower, atPower, mul_sum]; exact sum_congr rfl fun g _ => by split <;> ring
    simp only [Rows.twist, if_neg (Nat.le_add_right _ x).not_gt, if_pos (Nat.add_lt_add_left (mem_range.1 hx) _),
      Nat.add_sub_cancel_left]
    rw [this, h2]; ring

theorem twist_pow [Fintype E] (o : Rows) (pt t : ℕ → E) (a : ℕ) : ext2 (o.hx + 5) 5 (o.twist pt a) t ^ 2 ^ a =
    twistTerm o.hx pt (fun k => t k ^ 2 ^ a) (fun k => drop (o.hx + 5) t k ^ 2 ^ a) a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := map_twistTerm (iterateFrobenius E 2 a) o.hx (fun k => sqrt^[a] (pt k)) t (drop (o.hx + 5) t) a
  simp only [iterateFrobenius_def] at this
  rw [ext_twist, this]
  congr 1
  funext k
  rw [Inner.XLink.rt_eq]
  simpa [rt] using rt_add_pow 0 (pt k) a
omit [CharP E 2] in
theorem ext_batch (nr np n : ℕ) (c : ℕ → E) (T : ℕ → ℕ → ℕ → E) (t : ℕ → E) :
    ext2 nr np (fun x g => ∑ a ∈ range n, c a * T a x g) t = ∑ a ∈ range n, c a * ext2 nr np (T a) t := by
  simp only [ext2, mul_sum]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := range n)]
  exact sum_congr rfl fun g _ => sum_congr rfl fun a _ => by ring
/-- One turn of the loop that squares the sum so far. -/
theorem horner_step (S m T lt : E) (k : ℕ) (h : T ^ 2 = S ^ 2 ^ k) :
    (T ^ 2 + (lt ^ 2 ^ k) ^ k * m ^ 2 ^ k) ^ 2 = (S + lt ^ k * m) ^ 2 ^ (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [h, pow_succ 2 k, pow_mul, add_pow_char_pow, mul_pow, ← pow_mul lt, ← pow_mul lt, mul_comm k]
theorem frobenius_step (y : ℕ → E) (n j : ℕ) (h : j < n) : (∑ i ∈ range j, y (n - j + i) ^ 2 ^ i) ^ 2 + y (n - 1 - j) =
    ∑ i ∈ range (j + 1), y (n - (j + 1) + i) ^ 2 ^ i := by
  rw [sum_range_succ', CharTwo.sum_sq]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (by simp [Nat.sub_sub, Nat.add_comm])
  rw [← pow_mul, ← pow_succ, show n - (j + 1) + (i + 1) = n - j + i by omega]

/-! ## The bits of the exponents -/

/-- The first d numbers c, side by side in fields of w bits. -/
def packed (w : ℕ) (c : ℕ → ℕ) (d : ℕ) : ℕ := ∑ u ∈ range d, c u * 2 ^ (w * u)
theorem packed_lt {w : ℕ} {c : ℕ → ℕ} : ∀ {d}, (∀ u < d, c u < 2 ^ w) → packed w c d < 2 ^ (w * d)
  | 0, _ => by simp [packed]
  | d + 1, h => by
    have h1 := packed_lt (d := d) fun u hu => h u (by omega)
    have := Nat.mul_le_mul_right (2 ^ (w * d)) (Nat.succ_le_of_lt (h d (by omega)))
    rw [packed, sum_range_succ, ← packed, mul_add, mul_one, pow_add]
    nlinarith
theorem packed_succ {w d : ℕ} {c : ℕ → ℕ} (h : ∀ u < d + 1, c u < 2 ^ w) (k : ℕ) : (packed w c (d + 1)).testBit k =
    ((packed w c d).testBit k || decide (w * d ≤ k ∧ k < w * d + w ∧ (c d).testBit (k - w * d))) ∧
    ((packed w c d).testBit k → k < w * d) := by
  have h1 := packed_lt (d := d) fun u hu => h u (by omega)
  have top : w * d ≤ k → (packed w c d).testBit k = false := fun hk =>
    Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right two_pos hk))
  refine ⟨?_, fun hb => by by_contra hk; simp [top (by omega)] at hb⟩
  rw [packed, sum_range_succ, ← packed, add_comm, mul_comm (c d), Nat.testBit_two_pow_mul_add _ h1]
  split
  · simp [show ¬ w * d ≤ k by omega]
  · rw [top (by omega)]
    by_cases hk : k < w * d + w
    · simp [hk, show w * d ≤ k by omega]
    · rw [Nat.testBit_lt_two_pow ((h d (by omega)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp
/-- The bits of block β at place x. -/
def blockAt (o : Rows) (x β : ℕ) : ℕ := if β = 0 then packed 23 (o.block x β) 9 else packed 41 (o.block x β) 5
/-- The weight of the bases in block β, and the weighted sums over the four blocks. -/
def blockWeight (bases : ℕ → E) (n β : ℕ) : E := ∑ g ∈ range n, if (base g).1 = β then bases g else 0
@[inherit_doc blockWeight]
def weighed (bases weights : ℕ → E) (sums : ℕ → ℕ → E) : E :=
  ∑ β ∈ range 4, (∑ k ∈ range 256, weights k * sums β k) * blockWeight bases 24 β
/-- The weights of the m places from first on, summed at the set bits. -/
def atBits (o : Rows) (row : ℕ → E) (m first β k : ℕ) : E :=
  ∑ x ∈ range (2 ^ m), if (blockAt o (first + x) β).testBit k then eqv m row x else 0

theorem base_lt (g : ℕ) : (base g).1 < 4 := by unfold base; split <;> simp; omega
omit [CharP E 2] in
theorem weighed_eq (o : Rows) (row bases weights : ℕ → E) (m first : ℕ) : weighed bases weights (atBits o row m first) =
    ∑ x ∈ range (2 ^ m), eqv m row x * ∑ g ∈ range 24, bases g * ∑ k ∈ range 256,
      if (blockAt o (first + x) (base g).1).testBit k then weights k else 0 := by
  simp only [weighed, blockWeight, atBits, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (base g).1 (fun β _ hb => by simp [Ne.symm hb]) fun h => absurd (mem_range.2 (base_lt g)) h, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by simp only [if_true]; split <;> ring
omit [CharP E 2] in
theorem bits_eq (o : Rows) (b : BotOut E) : b.BitHolds (o.hx + 5) 7 o.digit ↔
    let W := weighed (eqv 5 (drop 2 b.word)) (eqv 8 (cat 6 b.bit b.word))
    b.value = (1 + b.row (o.hx + 4)) * W (atBits o b.row (o.hx + 4) 0) +
      b.row (o.hx + 4) * eqv 4 (drop o.hx b.row) 0 * W (atBits o b.row o.hx (2 ^ (o.hx + 4))) := by
  let f : ℕ → E := fun x => ∑ j ∈ range (2 ^ 7), ∑ l ∈ range 64, eqv 7 b.word j * eqv 6 b.bit l * if o.digit j x l then 1 else 0
  have hf : ∀ x < 2 ^ (o.hx + 4) + 2 ^ o.hx, f x = ∑ g ∈ range 24, eqv 5 (drop 2 b.word) g * ∑ k ∈ range 256,
      if (blockAt o x (base g).1).testBit k then eqv 8 (cat 6 b.bit b.word) k else 0 := fun x hx => by
    simp only [f]
    rw [sum_pow_add 2 5, sum_cut (m := 24) (by norm_num) _ fun g hg => sum_eq_zero fun j _ => sum_eq_zero fun l _ => by
      simp [Rows.digit, show ¬ 4 * g + j < 96 by omega]]
    refine sum_congr rfl fun g hg => ?_
    rw [show (256 : ℕ) = 2 ^ (6 + 2) from rfl, sum_pow_add, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have h1 := mem_range.1 hg
    have h2 : j < 4 := mem_range.1 hj
    have e1 : eqv 6 (cat 6 b.bit b.word) l = eqv 6 b.bit l := prod_congr rfl fun k hk => by simp [cat, mem_range.1 hk]
    have e2 : (fun k => cat 6 b.bit b.word (6 + k)) = b.word := funext fun k => by simp [cat]
    have e3 : o.digit (2 ^ 2 * g + j) x l = (blockAt o x (base g).1).testBit (2 ^ 6 * j + l) := by
      have d1 : (2 ^ 2 * g + j) / 4 = g := by omega
      have d2 : (2 ^ 2 * g + j) % 4 = j := by omega
      simp only [Rows.digit, d1, d2, decide_eq_true hx, decide_eq_true (show 2 ^ 2 * g + j < 96 by omega), Bool.true_and]
      unfold blockAt base packed
      split <;> simp
    rw [show (7 : ℕ) = 2 + 5 from rfl, eqv_add (a := 2) (mem_range.1 hj), show (8 : ℕ) = 6 + 2 from rfl,
      eqv_add (a := 6) (mem_range.1 hl), e1, e2, e3]
    show _ = eqv 5 (fun k => b.word (2 + k)) g * _
    split <;> ring
  have e : ∑ i ∈ range (2 ^ (o.hx + 5)), ∑ j ∈ range (2 ^ 7), ∑ l ∈ range 64, eqv (o.hx + 5) b.row i * eqv 7 b.word j *
      eqv 6 b.bit l * (if o.digit j i l then 1 else 0) = ∑ i ∈ range (2 ^ (o.hx + 5)), eqv (o.hx + 5) b.row i * f i :=
    sum_congr rfl fun i _ => by simp only [f, mul_sum, mul_assoc]
  rw [BotOut.BitHolds, e, sum_places _ _ _ fun x hx => sum_eq_zero fun j _ => sum_eq_zero fun l _ => by
    simp [Rows.digit, hx.not_gt], eq_comm]
  refine Eq.congr_right (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) <;> rw [weighed_eq] <;>
    refine sum_congr rfl fun x hx => congrArg _ ?_
  · rw [zero_add]; exact hf x ((mem_range.1 hx).trans_le (Nat.le_add_right ..))
  · exact hf _ (Nat.add_lt_add_left (mem_range.1 hx) _)

/-! ## The leaves -/

/-- The leaves of base g less one, at the weights low. -/
def baseLeaves (η low : ℕ → E) (g d : ℕ) : E := ∑ u ∈ range d, ∑ a ∈ range (base g).2.2.2.2,
  low ((base g).2.2.2.2 * u + a) * (1 + η (generator g u).1 ^ 2 ^ ((generator g u).2 - 1 + a))
theorem leaves_eq [Fintype E] (η pt : ℕ → E) : Flat.ext 13 (Rows.square η) pt =
    1 + ∑ g ∈ range 24, eqv 5 (drop 8 pt) g * baseLeaves η (eqv 8 pt) g (base g).2.2.2.1 := by
  have e : Flat.ext 13 (Rows.square η) pt = 1 + ∑ l ∈ range (2 ^ (8 + 5)), eqv (8 + 5) pt l * (1 + Rows.square η l) := by
    conv_rhs => enter [1]; rw [← sum_eqv_one 13 pt]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by linear_combination -eqv 13 pt l * two_zero (E := E)
  have one : (1 + 1 : E) = 0 := by rw [one_add_one_eq_two, two_zero]
  rw [e, sum_eqv_add, sum_cut (m := 24) (by norm_num) _ fun g hg => sum_eq_zero fun l _ => by
    rw [Rows.square, if_neg (by omega), one, mul_zero]]
  refine congrArg _ (sum_congr rfl fun g hg => ?_)
  have h1 := mem_range.1 hg
  obtain ⟨w, hw⟩ : ∃ w, (base g).2.2.2.2 = w := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (base g).2.2.2.1 = d := ⟨_, rfl⟩
  have hs : 0 < w ∧ d * w ≤ 256 := by subst hw hd; unfold base; split <;> simp
  have sq : ∀ l < 256, Rows.square η (2 ^ 8 * g + l) = if l / w < d then
      (η (generator g (l / w)).1 ^ (generator g (l / w)).2) ^ 2 ^ (l % w) else 1 := fun l hl => by
    have d1 : (2 ^ 8 * g + l) / 256 = g := by omega
    have d2 : (2 ^ 8 * g + l) % 256 = l := by omega
    simp only [Rows.square, d1, d2, hw, hd, show 2 ^ 8 * g + l < 24 * 256 by omega, true_and]
  rw [sum_congr rfl fun l hl => by rw [sq l (mem_range.1 hl)], sum_cut (n := 2 ^ 8) (m := d * w) hs.2 _ fun l hl => by
    rw [if_neg (by rw [Nat.div_lt_iff_lt_mul hs.1]; omega), one, mul_zero], baseLeaves, hw, hd, mul_sum,
    mul_comm d, Aggregate.Iop.Front.sum_mul_range]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h2 := mem_range.1 ha
  rw [Nat.mul_add_div hs.1, Nat.div_eq_of_lt h2, add_zero, if_pos (mem_range.1 hu), Nat.mul_add_mod, Nat.mod_eq_of_lt h2,
    ← pow_mul, show (generator g u).2 * 2 ^ a = 2 ^ ((generator g u).2 - 1 + a) by
      unfold generator; dsimp only; split <;> simp [pow_add]]
  show _ = eqv 5 (fun k => pt (8 + k)) g * _
  ring

end Refine.Flat203.Reg
