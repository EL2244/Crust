import Sylvanite.Gen.Reduce.T.Trie
import Mathlib
/-! The trie as a finite map: pure functions and their laws. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Impl.Trie
open trie
variable {V : Type}

abbrev Key := List U8

/-- Bit `p` of a key: nine bits per byte, the first of which says that the byte exists. -/
def bitAt (k : Key) (p : ℕ) : Bool :=
  if h : p / 9 < k.length then p % 9 = 0 || k[p / 9].val.testBit (p % 9 - 1) else false

/-- The keys agree below bit `p`. -/
def Ag (p : ℕ) (x y : Key) : Prop := ∀ i < p, bitAt x i = bitAt y i

theorem Ag.eq {p x y} (h : Ag p x y) (hp : 9 * x.length < p) : x = y := by
  have hl : x.length = y.length := by
    rcases lt_trichotomy x.length y.length with e | e | e
    · have := h (9 * x.length) hp; simp [bitAt, e] at this
    · exact e
    · have := h (9 * y.length) (by omega); simp [bitAt, e] at this
  refine List.ext_getElem hl fun j h1 h2 => UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 8
  · have := h (9 * j + (i + 1)) (by omega)
    have e1 : (9 * j + (i + 1)) / 9 = j := by omega
    have e2 : (9 * j + (i + 1)) % 9 = i + 1 := by omega
    simpa [bitAt, e1, e2, h1, h2] using this
  · have l : ∀ a : U8, a.val.testBit i = false := fun a => Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by scalar_tac : a.val < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [l, l]

theorem Ag.succ {p x y} (h : Ag p x y) (e : bitAt x p = bitAt y p) : Ag (p + 1) x y := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  exacts [h i hi, e]
/-- The subtree at which the search for `k` from depth `p` ends. -/
def down : Trie V → Key → ℕ → Trie V
  | .Branch lo hi, k, p =>
    if p ≤ 9 * k.length then (if bitAt k p then down hi k (p + 1) else down lo k (p + 1))
    else .Branch lo hi
  | t, _, _ => t

def leafVal : Trie V → Key → Option V
  | .Leaf x v, k => if k = x.val then some v else none
  | _, _ => none

def find (t : Trie V) (k : Key) (p : ℕ) : Option V := leafVal (down t k p) k

def fork (b : Bool) (t other : Trie V) : Trie V := if b then .Branch other t else .Branch t other

/-- Two leaves under the bits that their keys share, looking at most `n` bits on from `p`. -/
def split (k x : Key) (new old : Trie V) : ℕ → ℕ → Trie V
  | 0, p => fork (bitAt k p) new old
  | n + 1, p => if bitAt k p = bitAt x p then fork (bitAt k p) (split k x new old n (p + 1)) .Empty
    else fork (bitAt k p) new old

def ins (k : alloc.vec.Vec U8) (v : V) : Trie V → ℕ → Trie V
  | .Branch lo hi, p =>
    if p ≤ 9 * k.val.length then
      (if bitAt k.val p then .Branch lo (ins k v hi (p + 1)) else .Branch (ins k v lo (p + 1)) hi)
    else .Leaf k v
  | .Leaf x w, p => if k.val = x.val then .Leaf k v
    else split k.val x.val (.Leaf k v) (.Leaf x w) (9 * k.val.length - p) p
  | .Empty, _ => .Leaf k v

/-- The subtree at depth `p` holds keys of the set `S` only, each on the path of its bits. -/
def Wf : Trie V → ℕ → (Key → Prop) → Prop
  | .Empty, _, _ => True
  | .Leaf x _, _, S => S x.val
  | .Branch lo hi, p, S => (∀ y, S y → p ≤ 9 * y.length) ∧
    Wf lo (p + 1) (fun y => S y ∧ bitAt y p = false) ∧ Wf hi (p + 1) fun y => S y ∧ bitAt y p = true

theorem find_branch {lo hi : Trie V} {y p} (h : p ≤ 9 * y.length) :
    find (.Branch lo hi) y p = if bitAt y p then find hi y (p + 1) else find lo y (p + 1) := by
  simp only [find, down, h, if_true]; split <;> rfl

theorem find_fork {b} {t o : Trie V} {y p} (h : p ≤ 9 * y.length) :
    find (fork b t o) y p = if bitAt y p = b then find t y (p + 1) else find o y (p + 1) := by
  cases b <;> simp only [fork, if_true, Bool.false_eq_true, if_false, find_branch h] <;>
    cases bitAt y p <;> simp

theorem wf_fork {b} {t o : Trie V} {p S} (h : ∀ y, S y → p ≤ 9 * y.length)
    (ht : Wf t (p + 1) fun y => S y ∧ bitAt y p = b)
    (ho : Wf o (p + 1) fun y => S y ∧ bitAt y p = !b) : Wf (fork b t o) p S := by
  cases b
  exacts [⟨h, ht, ho⟩, ⟨h, ho, ht⟩]

/-- `S` is a class of keys that agree below `p`. -/
def Cls (p : ℕ) (S : Key → Prop) : Prop := ∀ x y, S x → S y → Ag p x y

theorem Cls.step {p S} (h : Cls p S) (b : Bool) : Cls (p + 1) fun y => S y ∧ bitAt y p = b :=
  fun x y hx hy => (h x y hx.1 hy.1).succ (hx.2.trans hy.2.symm)

theorem Cls.le {p S} (h : Cls p S) {k x} (hk : S k) (hx : S x) (e : k ≠ x) (y) (hy : S y) :
    p ≤ 9 * y.length := by
  by_contra hp
  exact e (((h y k hy hk).eq (by omega)).symm.trans ((h y x hy hx).eq (by omega)))

theorem find_leaf (x : alloc.vec.Vec U8) (v : V) (y p) :
    find (.Leaf x v) y p = if y = x.val then some v else none := rfl

theorem split_spec {k x : alloc.vec.Vec U8} (v w : V) (e : k.val ≠ x.val) :
    ∀ n p S, Cls p S → S k.val → S x.val → n + p = 9 * k.val.length →
      Wf (split k.val x.val (.Leaf k v) (.Leaf x w) n p) p S ∧ ∀ y, S y →
        find (split k.val x.val (.Leaf k v) (.Leaf x w) n p) y p =
          if y = k.val then some v else if y = x.val then some w else none := by
  have last : ∀ p S, Cls p S → S k.val → S x.val → bitAt k.val p ≠ bitAt x.val p →
      Wf (fork (bitAt k.val p) (.Leaf k v) (.Leaf x w)) p S ∧ ∀ y, S y →
        find (fork (bitAt k.val p) (.Leaf k v) (.Leaf x w)) y p =
          if y = k.val then some v else if y = x.val then some w else none := fun p S c hk hx hb => by
    refine ⟨wf_fork (c.le hk hx e) ⟨hk, rfl⟩ ⟨hx, by revert hb; cases bitAt k.val p <;> simp⟩,
      fun y hy => ?_⟩
    rw [find_fork (c.le hk hx e y hy), find_leaf, find_leaf]
    by_cases h1 : y = k.val
    · simp [h1]
    · by_cases h2 : y = x.val
      · subst h2; simp [h1, hb.symm]
      · simp [h1, h2]
  intro n
  induction n with
  | zero =>
    intro p S c hk hx hn
    exact last p S c hk hx fun hb => e (((c _ _ hk hx).succ hb).eq (by omega))
  | succ n ih =>
    intro p S c hk hx hn
    rw [split]
    split_ifs with hb
    · obtain ⟨i1, i2⟩ := ih (p + 1) _ (c.step (bitAt k.val p)) ⟨hk, rfl⟩ ⟨hx, hb.symm⟩ (by omega)
      refine ⟨wf_fork (c.le hk hx e) i1 trivial, fun y hy => ?_⟩
      rw [find_fork (c.le hk hx e y hy)]
      split_ifs with h1 h2 h3 h2 h3
      · rw [i2 y ⟨hy, h1⟩, if_pos h2]
      · rw [i2 y ⟨hy, h1⟩, if_neg h2, if_pos h3]
      · rw [i2 y ⟨hy, h1⟩, if_neg h2, if_neg h3]
      · exact absurd (h2 ▸ rfl) h1
      · exact absurd (h3 ▸ hb.symm) h1
      · rfl
    · exact last p S c hk hx hb

theorem ins_spec (k : alloc.vec.Vec U8) (v : V) (t : Trie V) :
    ∀ p S, Cls p S → S k.val → Wf t p S → Wf (ins k v t p) p S ∧
      ∀ y, S y → find (ins k v t p) y p = if y = k.val then some v else find t y p := by
  induction t with
  | Empty => exact fun p S _ hk _ => ⟨hk, fun y _ => rfl⟩
  | Leaf x w =>
    intro p S c hk hw
    rw [ins]
    split_ifs with e
    · exact ⟨hk, fun y _ => by rw [find_leaf, find_leaf, ← e]; split_ifs <;> rfl⟩
    · exact split_spec v w e _ p S c hk hw (by have := c.le hk hw e _ hk; omega)
  | Branch lo hi il ih =>
    intro p S c hk ⟨h0, h1, h2⟩
    rw [ins, if_pos (h0 _ hk)]
    split_ifs with hb
    · obtain ⟨i1, i2⟩ := ih _ _ (c.step true) ⟨hk, hb⟩ h2
      refine ⟨⟨h0, h1, i1⟩, fun y hy => ?_⟩
      rw [find_branch (h0 y hy), find_branch (h0 y hy)]
      by_cases hy' : bitAt y p = true
      · simp only [hy', if_true, i2 y ⟨hy, hy'⟩]
      · rw [if_neg hy', if_neg hy', if_neg (by rintro rfl; exact hy' hb)]
    · obtain ⟨i1, i2⟩ := il _ _ (c.step false) ⟨hk, by simpa using hb⟩ h1
      refine ⟨⟨h0, i1, h2⟩, fun y hy => ?_⟩
      rw [find_branch (h0 y hy), find_branch (h0 y hy)]
      by_cases hy' : bitAt y p = true
      · rw [if_pos hy', if_pos hy', if_neg (by rintro rfl; exact hb hy')]
      · simp only [hy', if_false, i2 y ⟨hy, by simpa using hy'⟩, Bool.false_eq_true]

/-- A well-formed trie. -/
def Ok (t : Trie V) : Prop := Wf t 0 fun _ => True
/-- The map that a trie holds. -/
def look (t : Trie V) (k : Key) : Option V := find t k 0

theorem ok_empty : Ok (.Empty : Trie V) := trivial
@[simp] theorem look_empty (k : Key) : look (.Empty : Trie V) k = none := rfl

theorem ins_ok {t : Trie V} (h : Ok t) (k v) : Ok (ins k v t 0) ∧
    ∀ y, look (ins k v t 0) y = if y = k.val then some v else look t y :=
  (ins_spec k v t 0 _ (fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)) trivial h).imp id
    fun h y => h y trivial

def plug (t : Trie V) : Path V → Trie V
  | .Top => t
  | .Step b o up => plug (fork b t o) up

def depth : Path V → ℕ
  | .Top => 0
  | .Step _ _ up => depth up + 1

end Sylvanite.Impl.Trie
