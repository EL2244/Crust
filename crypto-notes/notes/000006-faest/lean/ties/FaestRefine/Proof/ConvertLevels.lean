import Faest.Proof.Bits
import Mathlib.Tactic.Ring
/-! The sums that convert_vector keeps, for one bit `f k` of each leaf `k`. -/
namespace FaestRefine
open Faest
variable {f S C S' C' : Nat → Bool} {j h b : Nat}

/-- The sum over the `2 ^ b` leaves from `a`. -/
def seg (f : Nat → Bool) (a b : Nat) : Bool := parity (2 ^ b) fun k => f (a + k)
/-- The sum over the leaves below `n` whose index has bit `b` set. -/
def col (f : Nat → Bool) (b n : Nat) : Bool := parity n fun k => k.testBit b && f k
/-- The number of leaves below `j` in complete subtrees of height `b + 1`. -/
def top (j b : Nat) : Nat := j / 2 ^ (b + 1) * 2 ^ (b + 1)

theorem seg_succ (a : Nat) : seg f a (b + 1) = (seg f (a + 2 ^ b) b ^^ seg f a b) := by
  simp only [seg, Nat.pow_succ, Nat.mul_two, parity_add, Nat.add_assoc, Bool.xor_comm]

theorem col_top : col f b (top j b + 2 ^ (b + 1)) = (col f b (top j b) ^^ seg f (top j b + 2 ^ b) b) := by
  have ht k (hk : k < 2 ^ (b + 1)) : (top j b + k).testBit b = k.testBit b := by
    rw [top, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hk, if_pos (by omega)]
  have hp : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by omega
  rw [col, parity_add, hp, parity_add, parity_false (n := 2 ^ b) fun k hk => by rw [ht k (by omega), Nat.testBit_lt_two_pow hk]; rfl,
    Bool.false_xor]
  refine congrArg _ (parity_congr fun k hk => ?_)
  rw [ht _ (by omega), Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk, ← Nat.add_assoc]; rfl

/-- The levels below the lowest set bit of `j + 1` are completed by leaf `j`. -/
theorem carry (hd : 2 ^ (b + 1) ∣ j + 1) :
    top j b + 2 ^ (b + 1) = j + 1 ∧ top (j + 1) b = j + 1 ∧ j.testBit b = true ∧ (j + 1).testBit b = false := by
  have h1 := Nat.succ_div_of_dvd hd
  have h2 := Nat.succ_div_of_dvd ((Nat.pow_dvd_pow 2 b.le_succ).trans hd)
  have h3 := Nat.div_mul_cancel hd
  have h4 : (j + 1) / 2 ^ b % 2 = 0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_div_iff_mul_dvd ((Nat.pow_dvd_pow 2 b.le_succ).trans hd)).2 hd)
  refine ⟨by rw [top, ← Nat.succ_mul, Nat.succ_eq_add_one, ← h1, h3], h3, ?_, ?_⟩ <;>
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem no_carry (hd : ¬ 2 ^ h ∣ j + 1) (hb : h ≤ b) : (j + 1) / 2 ^ b = j / 2 ^ b :=
  Nat.succ_div_of_not_dvd fun g => hd ((Nat.pow_dvd_pow 2 hb).trans g)

theorem top_add (h1 : 2 ^ h ∣ j) (h2 : ¬ 2 ^ (h + 1) ∣ j) : top j h + 2 ^ h = j := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨q, rfl | rfl⟩ : ∃ q, m = 2 * q ∨ m = 2 * q + 1 := ⟨m / 2, by omega⟩
  · exact absurd ⟨q, by ring⟩ h2
  · rw [top, Nat.pow_succ, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos h), show (2 * q + 1) / 2 = q by omega]; ring

/-- Before leaf `j`: the last complete subtree of each height that waits for its sibling, and the columns. -/
def Levels (f : Nat → Bool) (j : Nat) (S C : Nat → Bool) : Prop :=
  ∀ b < 12, (j.testBit b = true → S b = seg f (top j b) b) ∧ C b = col f b (top j b)

/-- Leaf `j` has been carried through the levels below `l`. -/
def Carried (f : Nat → Bool) (j l : Nat) (C : Nat → Bool) (x : Bool) : Prop :=
  x = seg f (j + 1 - 2 ^ l) l ∧ ∀ b < 12, C b = col f b (if b < l then j + 1 else top j b)

theorem Levels.start (H : Levels f j S C) : Carried f j 0 C (f j) := ⟨by simp [seg, parity], fun b hb => (H b hb).2⟩

theorem Carried.step {x : Bool} (H : Levels f j S C) (G : Carried f j b C' x) (hb : b < 12) (hd : 2 ^ (b + 1) ∣ j + 1) :
    Carried f j (b + 1) (fun c => if c = b then C' b ^^ x else C' c) (x ^^ S b) := by
  obtain ⟨h1, -, h2, -⟩ := carry hd
  have hx : x = seg f (top j b + 2 ^ b) b := by rw [G.1]; congr 1; omega
  refine ⟨by rw [seg_succ, (H b hb).1 h2, hx, show j + 1 - 2 ^ (b + 1) = top j b by omega], fun c hc => ?_⟩
  by_cases e : c = b
  · simp only [e, if_true, G.2 b hb, Nat.lt_irrefl, if_false, Nat.lt_succ_self, ← h1, col_top, hx]
  · simp only [e, if_false, G.2 c hc, show c < b + 1 ↔ c < b by omega]

theorem Carried.stop {x : Bool} (H : Levels f j S C) (G : Carried f j h C' x) (h1 : 2 ^ h ∣ j + 1) (h2 : ¬ 2 ^ (h + 1) ∣ j + 1) :
    Levels f (j + 1) (fun b => if b = h then x else S b) C' := fun b hb => by
  rw [G.2 b hb]
  by_cases hl : b < h
  · obtain ⟨-, h3, -, h4⟩ := carry ((Nat.pow_dvd_pow 2 hl).trans h1)
    simp [hl, h3, h4]
  have ht : top (j + 1) b = top j b := by rw [top, no_carry h2 (by omega), top]
  refine ⟨fun hj => ?_, by rw [if_neg hl, ht]⟩
  by_cases e : b = h
  · have := top_add h1 h2
    simp only [e, if_true, G.1]; congr 1; omega
  · rw [Nat.testBit_eq_decide_div_mod_eq, no_carry h2 (by omega), ← Nat.testBit_eq_decide_div_mod_eq] at hj
    simp only [e, if_false, ht, (H b hb).1 hj]

theorem Levels.all {d : Nat} (H : Levels f (2 ^ d) S C) (hd : d < 12) : S d = parity (2 ^ d) f ∧ ∀ b < d, C b = col f b (2 ^ d) := by
  refine ⟨?_, fun b hb => by rw [(H b (by omega)).2, top, Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hb)]⟩
  rw [(H d hd).1 Nat.testBit_two_pow_self, top, Nat.div_eq_of_lt (Nat.pow_lt_pow_succ (by omega))]; simp [seg]

/-- The lowest set bit. -/
theorem lowest {x n : Nat} (hx : x ≠ 0) (hn : x < 2 ^ n) :
    let h := (List.range n).findIdx x.testBit; 2 ^ h ∣ x ∧ ¬ 2 ^ (h + 1) ∣ x := by
  intro h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hx
  have hl : h < (List.range n).length := List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2
    ((Nat.pow_lt_pow_iff_right (by omega)).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt hn)), hi⟩
  refine ⟨Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun k => ?_), fun g => ?_⟩
  · by_cases hk : k < h
    · simpa [hk] using List.not_of_lt_findIdx hk
    · simp [hk]
  · have := congrArg (·.testBit h) (Nat.mod_eq_zero_of_dvd g)
    have := List.findIdx_getElem (w := hl)
    simp_all [h]

end FaestRefine
