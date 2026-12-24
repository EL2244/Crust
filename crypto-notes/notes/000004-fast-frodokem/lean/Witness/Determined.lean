import Proof.Frodo.Contracts
import Spec.Call
import Proof.Model.Memory

/-!
# The postconditions determine the output

A postcondition that left a word of the output free would let a wrong routine through. Two outputs
that both have a postcondition of `Spec/Frodo.lean` are the same in every word. `post_of` reads the
postcondition off a statement, and `fixes post rs` says that it fixes the bytes of the regions `rs`
and no other byte of memory.
-/

namespace FrodoAsm.Frodo

variable {n first count : Nat} {a : Nat → Nat → Int} {s b x y : List (BitVec 8)} {tiled : Bool}

theorem is_as_unique (hx : is_as n a first count s x) (hy : is_as n a first count s y)
    (i : Nat) (hi : i < 8 * count) : word x i = word y i := by
  have hr : i / 8 < count := by omega
  have := (hx _ _ hr (Nat.mod_lt i (by decide))).trans (hy _ _ hr (Nat.mod_lt i (by decide))).symm
  rwa [Nat.div_add_mod] at this

theorem is_sa_tile_unique (hx : is_sa_tile n a first s x) (hy : is_sa_tile n a first s y) (i : Nat)
    (hi : i < 64) : word x i = word y i := by
  have hr : i / 8 < 8 := by omega
  have := (hx _ _ hr (Nat.mod_lt i (by decide))).trans (hy _ _ hr (Nat.mod_lt i (by decide))).symm
  rwa [Nat.div_add_mod] at this

/-- Every word of a matrix of 8 rows is the place of an entry. -/
theorem place_onto (hn : valid_n n) (i : Nat) (hi : i < 8 * n) :
    ∃ k j, k < 8 ∧ j < n ∧ place tiled n k j = i := by
  cases tiled
  · refine ⟨i / n, i % n, ?_, ?_, ?_⟩ <;> rcases hn with rfl | rfl | rfl <;>
      (try simp only [place, Bool.false_eq_true, ite_false]) <;> omega
  · refine ⟨i / 8 % 8, 8 * (i / 64) + i % 8, ?_, ?_, ?_⟩ <;> rcases hn with rfl | rfl | rfl <;>
      (try simp only [place, ite_true]) <;> omega

theorem is_sa_unique (hn : valid_n n) (hx : is_sa tiled n a s x) (hy : is_sa tiled n a s y)
    (i : Nat) (hi : i < 8 * n) : word x i = word y i := by
  obtain ⟨k, j, hk, hj, rfl⟩ := place_onto (tiled := tiled) hn i hi
  exact (hx k j hk hj).trans (hy k j hk hj).symm

theorem adds_rows_unique (hn : valid_n n) (hx : adds_rows tiled n a first count s b x)
    (hy : adds_rows tiled n a first count s b y) (i : Nat) (hi : i < 8 * n) :
    word x i = word y i := by
  obtain ⟨k, j, hk, hj, rfl⟩ := place_onto (tiled := tiled) hn i hi
  exact (hx k j hk hj).trans (hy k j hk hj).symm

theorem samples_unique (hx : samples s b x) (hy : samples s b y) (i : Nat)
    (hi : i < b.length / 2) : x.length = y.length ∧ word x i = word y i :=
  ⟨hx.1.trans hy.1.symm, (hx.2 i hi).trans (hy.2 i hi).symm⟩

theorem permuted_unique {b x y : List (BitVec 64)} (hx : permuted b x) (hy : permuted b y)
    (h : b.length % 25 = 0) : x = y := by
  apply List.ext_getElem (hx.1.trans hy.1.symm)
  intro i h1 h2
  have hu : i / 25 < b.length / 25 := by have := hx.1; omega
  have h := congrArg (·[i % 25]?) ((hx.2 _ hu).trans (hy.2 _ hu).symm)
  simp only [group, subrange, List.getElem?_drop, Nat.div_add_mod] at h
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h
  simpa [h1, h2] using h

end FrodoAsm.Frodo

namespace FrodoAsm.Witness.Determined

open Keccak Frodo Isa.Core

/-- The postcondition of a call. -/
def post_of {c mc pc sp ra args ws pre post} (_ : call_correct c mc pc sp ra args ws pre post) := post

/-- The memories `m` and `m'` have the same bytes in the region `r`. -/
def same (m m' : Memory) (r : BitVec 64 × Nat) : Prop :=
  load_list r.1 r.2 m' = load_list r.1 r.2 m

/-- If `m` has `post`, then `m'` has it exactly when the two have the same bytes in `rs`. -/
def fixes (post : (Loc → BitVec 64) → Memory → Prop) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ z m m', post z m → (post z m' ↔ ∀ r ∈ rs, same m m' r)

variable {m m' : Memory} {len k n count : Nat} {out : BitVec 64} {S : List (BitVec 8)}

/-- A condition that fixes each 16-bit word of a region fixes the region. -/
theorem same_iff {a : BitVec 64} {P : List (BitVec 8) → Prop} (k : Nat) (hk : len = 2 * k)
    (hP : ∀ x y, P x → P y → x.length = len → ∀ i, i < k → word x i = word y i)
    (h : P (load_list a len m)) : P (load_list a len m') ↔ same m m' (a, len) := by
  refine ⟨fun h' => ext_nth (by simp only [length_load_list]) fun i hi => ?_, fun e => e ▸ h⟩
  rw [length_load_list] at hi
  have hw := hP _ _ h' h (length_load_list _ _ _) (i / 2) (by omega)
  have h0 := (nth (2 * (i / 2)) (load_list a len m)).isLt
  have h1 := (nth (2 * (i / 2)) (load_list a len m')).isLt
  apply BitVec.eq_of_toNat_eq
  unfold word at hw
  dsimp only
  rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with e | e <;> rw [e] <;> omega

/-- Words of eight bytes are the same where their bytes are. -/
theorem same_words {a : BitVec 64} :
    memory_words a k m' = memory_words a k m ↔ same m m' (a, 8 * k) := by
  constructor
  · refine fun h => ext_nth (by simp only [length_load_list]) fun i hi => ?_
    rw [length_load_list] at hi
    have hw := congrArg (nth (i / 8)) h
    rw [nth_memory_words _ _ (by omega), nth_memory_words _ _ (by omega),
      ← le64_at_load_list a m (len := 8 * k) (by omega),
      ← le64_at_load_list a m' (len := 8 * k) (by omega)] at hw
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := congrArg (·.getLsbD (8 * (i % 8) + b)) hw
    rwa [getLsbD_le64_at _ _ (by omega), getLsbD_le64_at _ _ (by omega),
      (by omega : 8 * (i / 8) + (8 * (i % 8) + b) / 8 = i),
      (by omega : (8 * (i % 8) + b) % 8 = b)] at this
  · intro h
    rw [memory_words_def, memory_words_def]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [← le64_at_load_list a m (len := 8 * k) (by omega),
      ← le64_at_load_list a m' (len := 8 * k) (by omega)]
    exact congrArg (le64_at · _) h

theorem eq_iff {α : Type} {x y v : α} (h : x = v) : y = v ↔ y = x := h ▸ .rfl

theorem is_as_same {a : Nat → Nat → Int}
    (h : is_as n a 0 count S (load_list out (16 * count) m)) :
    is_as n a 0 count S (load_list out (16 * count) m') ↔ same m m' (out, 16 * count) :=
  same_iff (8 * count) (by omega) (fun _ _ hx hy _ i hi => by
    have hr : i / 8 < count := by omega
    have := (hx _ _ hr (Nat.mod_lt i (by decide))).trans (hy _ _ hr (Nat.mod_lt i (by decide))).symm
    rwa [Nat.div_add_mod] at this) h

end FrodoAsm.Witness.Determined
