import Refine.Ogive.Proof.Agrees.Reads
import Refine.Ogive.Proof.Stage.Streams
/-! # The word of a stage shows the first pass -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)

/-- Bit e of a word, in the field of two elements. -/
def bitOf (e w : ℕ) : ZMod 2 := if w.testBit e then 1 else 0
theorem bitOf_xor (e a b : ℕ) : bitOf e (a ^^^ b) = bitOf e a + bitOf e b := by
  simp only [bitOf, Nat.testBit_xor]; cases a.testBit e <;> cases b.testBit e <;> decide
theorem bitOf_zero (e : ℕ) : bitOf e 0 = 0 := by simp [bitOf]
def bz (c : Bool) : ZMod 2 := cond c 1 0
theorem bz_xor (a b : Bool) : bz (a ^^ b) = bz a + bz b := by cases a <;> cases b <;> decide
theorem bitOf_if (e : ℕ) (c : Bool) (a : ℕ) : bitOf e (if c then a else 0) = bz c * bitOf e a := by
  cases c <;> simp [bitOf_zero, bz]
theorem sum_map_range (f : ℕ → ZMod 2) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem sum_flat (f : ℕ → List (ZMod 2)) (n : ℕ) : ((List.range n).flatMap f).sum = ∑ i ∈ range n, (f i).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih, sum_range_succ]; simp
theorem bitOf_fold (e : ℕ) (l : List ℕ) (z : ℕ) : bitOf e (l.foldl (· ^^^ ·) z) = bitOf e z + (l.map (bitOf e)).sum := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, bitOf_xor, List.map_cons, List.sum_cons, add_assoc]
theorem bitOf_cut (e k n w : ℕ) (hk : k < n) : bitOf e (((w >>> k) % 2 ^ (n - k)) <<< k) = if k ≤ e ∧ e < n then bitOf e w else 0 := by
  simp only [bitOf, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases c : k ≤ e
  · have : (e - k < n - k) = (e < n) := propext (by omega)
    by_cases d : e < n <;> simp [c, d, this, Nat.add_sub_cancel' c]
  · simp [c]
theorem bitOf_above (e k w : ℕ) : bitOf e (above k w) = if k < e then bitOf e w else 0 := by
  simp only [bitOf, above_bit]
  by_cases c : k < e <;> simp [c, Nat.succ_le_iff]
variable (φ : Fns) (G : Link) (d : Bytes)
theorem hidden_at (g k : ℕ) : bitOf k (hidden φ G d g k) = if g = 0 then 1 else 0 := by
  simp only [bitOf, hidden, Nat.testBit_or, above_bit]
  split <;> simp_all
/-- The masks chi of one group cancel over the places of a stage. -/
theorem cancels (e : ℕ) : ∑ k ∈ range (e + 1), bitOf e (cancelling φ G d k) = 0 := by
  have low (k) (hk : k < e) : bitOf e (cancelling φ G d k) = bitOf e (above k (G.word φ "cancel" d k)) := by
    simp only [bitOf, cancelling, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_of_ne hk.ne, Bool.and_false, Bool.or_false]
  have top : bitOf e (cancelling φ G d e) = ∑ k ∈ range e, bitOf e (above k (G.word φ "cancel" d k)) := by
    have := bitOf_fold e ((List.range e).map fun k => above k (G.word φ "cancel" d k)) 0
    rw [List.foldl_map, bitOf_zero, zero_add, List.map_map, sum_map_range] at this
    rw [← show _ = ∑ k ∈ range e, bitOf e (above k (G.word φ "cancel" d k)) from this]
    simp only [bitOf, cancelling, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, above_bit]
    simp
  rw [sum_range_succ, top, sum_congr rfl fun k hk => low k (mem_range.1 hk), CharTwo.add_self_eq_zero]

variable {φ} {ρ : Row} {a : ℕ → Pool} {l : ℕ → Listing} {kit : ℕ} (h : Scoring ρ a l)
include h
theorem values_read {g k : ℕ} (hg : g < 3) (hk : k < (l 0).stage.places.length) :
    Session.value (upTo 3 fun p => tables φ ρ (a p) (l p) kit) ρ (l 0).stage.places.length g k = ((l g).stage.o[k]!).1 := by
  have g1 : (g + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have e1 := (h.stage g hg).2
  have e2 := (h.stage _ g1).2
  rw [Session.value, upTo_get _ hg, upTo_get _ g1, read_opened _ _ _ _ _ (e1.1 ▸ hk), ← e2.1, read_veil _ _ _ _ _ (e2.1 ▸ hk), h.link _ g1,
    show ((g + 1) % 3 + 2) % 3 = g by omega]
  have : veilOf φ ρ (l ((g + 1) % 3)) kit (a g).links[0]! k = veilOf φ ρ (l g) kit (a g).links[0]! k := by
    simp only [veilOf, e1.1, e1.2, e2.1, e2.2]
  have o := (h.held g hg k hk).1
  have v : veilOf φ ρ (l g) kit (a g).links[0]! k < ρ.G := Nat.mod_lt _ (by omega)
  rw [this, subMod, Nat.add_sub_assoc v.le, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' v.le, Nat.add_mod_right, Nat.mod_eq_of_lt o]
/-- The xor of the three vectors e at place k. -/
def hiddenSum (φ : Fns) (a : ℕ → Pool) (d : Bytes) (e k : ℕ) : ZMod 2 :=
  bitOf e (hidden φ (a 0).links[0]! d 0 k) + bitOf e (hidden φ (a 1).links[0]! d 1 k) + bitOf e (hidden φ (a 2).links[0]! d 2 k)
/-- The entries of the three places at place k: pads and pieces of zero cancel. -/
theorem three_entries {k : ℕ} (hk : k < (l 0).stage.places.length) (e : ℕ) :
    ∑ p ∈ range 3, (bitOf e (rowOf φ ρ (a p) (l p) k ((l ((p + 1) % 3)).stage.o[k]!).1) + bitOf e (padOf φ ρ (a p) (l p) k)) =
      bz (verdict ρ l k) * hiddenSum φ a (l 0).stage.d e k +
        ∑ p ∈ range 3, bitOf e (cancelling φ (a p).links[0]! (l 0).stage.d k) := by
  obtain ⟨-, o0, b0⟩ := h.held 0 (by decide) k hk
  obtain ⟨-, o1, b1⟩ := h.held 1 (by decide) k hk
  obtain ⟨-, o2, b2⟩ := h.held 2 (by decide) k hk
  have s1 (x y z w : ℕ) : y + x + z + w = x + y + z + w := by omega
  have s0 (x y z w : ℕ) : x + z + y + w = x + y + z + w := by omega
  have s2 (x y z w : ℕ) : z + y + x + w = x + y + z + w := by omega
  simp only [sum_range_succ, sum_range_zero, rowOf, padOf, etaOf, bitOf_xor, bitOf_if, o0, o1, o2, b0, b1, b2, h.place 0 (by decide),
    h.place 1 (by decide), h.place 2 (by decide), h.link 0 (by decide), h.link 1 (by decide), h.link 2 (by decide),
    (h.stage 1 (by decide)).1, (h.stage 2 (by decide)).1, Nat.reduceAdd, Nat.reduceMod, verdict, hiddenSum, bz_xor]
  rw [s0 ((l 0).stage.o[k]!).1 ((l 1).stage.o[k]!).1, s1 ((l 0).stage.o[k]!).1 ((l 1).stage.o[k]!).1,
    s2 ((l 0).stage.o[k]!).1 ((l 1).stage.o[k]!).1]
  generalize (((l 0).stage.o[k]!).1 + ((l 1).stage.o[k]!).1 + ((l 2).stage.o[k]!).1 + ρ.lo) % ρ.G = v
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (bitOf e ((a 0).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + v)) +
    bitOf e ((a 1).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + v)) +
    bitOf e ((a 2).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + v)) +
    bitOf e ((a 0).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + ρ.G)) +
    bitOf e ((a 1).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + ρ.G)) +
    bitOf e ((a 2).links[0]!.word φ "zero" (l 0).stage.d ((ρ.G + 1) * k + ρ.G)) +
    bitOf e ((a 0).links[0]!.word φ "row" (l 0).stage.d (ρ.G * k + ((l 1).stage.o[k]!).1)) +
    bitOf e ((a 1).links[0]!.word φ "row" (l 0).stage.d (ρ.G * k + ((l 2).stage.o[k]!).1)) +
    bitOf e ((a 2).links[0]!.word φ "row" (l 0).stage.d (ρ.G * k + ((l 0).stage.o[k]!).1))) * two
theorem word_bit (e : ℕ) : bitOf e (Session.word (upTo 3 fun p => tables φ ρ (a p) (l p) kit) ρ (l 0).stage.places.length) =
    if e < (l 0).stage.places.length then ∑ k ∈ range (e + 1), bz (verdict ρ l k) * hiddenSum φ a (l 0).stage.d e k else 0 := by
  generalize hn : (l 0).stage.places.length = n
  have one (p k) (hp : p < 3) (hk : k < n) : bitOf e (Session.entryOf (upTo 3 fun p => tables φ ρ (a p) (l p) kit) ρ n p k
      (Session.value (upTo 3 fun p => tables φ ρ (a p) (l p) kit) ρ n ((p + 1) % 3) k) ^^^
      Session.entryOf (upTo 3 fun p => tables φ ρ (a p) (l p) kit) ρ n p k ρ.G) = if k ≤ e ∧ e < n then
        bitOf e (rowOf φ ρ (a p) (l p) k ((l ((p + 1) % 3)).stage.o[k]!).1) + bitOf e (padOf φ ρ (a p) (l p) k) else 0 := by
    have g1 : (p + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    have ep : (l p).stage.places.length = n := by rw [(h.stage p hp).2.1, hn]
    have o := (h.held _ g1 k (hn ▸ hk)).1
    rw [← hn, values_read h g1 (hn ▸ hk), hn, bitOf_xor, Session.entryOf, Session.entryOf, upTo_get _ hp, ← ep,
      read_entry _ _ _ _ _ (ep ▸ hk) o.le, read_entry _ _ _ _ _ (ep ▸ hk) le_rfl, ep, bitOf_cut _ _ _ _ hk, bitOf_cut _ _ _ _ hk, entryAt, entryAt,
      if_pos o, if_neg (lt_irrefl _)]
    split <;> simp
  generalize upTo 3 (fun p => tables φ ρ (a p) (l p) kit) = r at one ⊢
  rw [Session.word, bitOf_fold, bitOf_zero, zero_add, List.map_flatMap, sum_flat]
  simp only [upTo, List.map_map, sum_map_range, Function.comp]
  rw [sum_congr rfl fun p hp => sum_congr rfl fun k hk => one p k (mem_range.1 hp) (mem_range.1 hk), sum_comm]
  split
  · rename_i c
    simp only [c, and_true, sum_ite_irrel, sum_const_zero]
    rw [← sum_filter, show filter (· ≤ e) (range n) = range (e + 1) by ext; simp; omega,
      sum_congr rfl fun k hk => three_entries h (by rw [hn]; have := mem_range.1 hk; omega) e, sum_add_distrib, sum_comm]
    simp [cancels]
  · rename_i c
    simp [c]
omit h in
theorem opens : Opens := by
  intro φ ρ a l kit h n r
  have bit (e) : (Session.word r ρ n).testBit e = true ↔ bitOf e (Session.word r ρ n) = 1 := by
    unfold bitOf; split <;> simp [*]
  have zero (e) (he : ∀ j ≤ e, j < n → verdict ρ l j = false) : (Session.word r ρ n).testBit e = false := by
    rw [← Bool.not_eq_true, bit, word_bit h]
    split
    · rw [sum_eq_zero fun k hk => by rw [he k (by simpa [Nat.lt_succ_iff] using hk) (by have := mem_range.1 hk; omega)]; simp [bz]]; decide
    · decide
  refine ⟨fun g hg k hk => values_read h hg hk, fun hv => Nat.eq_of_testBit_eq fun e => by rw [zero e fun j _ hj => hv j hj]; simp,
    fun k hk hv hb => ?_⟩
  have top : (Session.word r ρ n).testBit k = true := by
    rw [bit, word_bit h, if_pos hk, sum_range_succ, sum_eq_zero fun j hj => by rw [hb j (mem_range.1 hj)]; simp [bz], hv]
    simp [hiddenSum, hidden_at, bz]
  refine ⟨fun z => by rw [z] at top; simp at top, le_antisymm (Nat.sInf_le top) ?_⟩
  by_contra c
  have m := Nat.sInf_mem (s := {e | (Session.word r ρ n).testBit e}) ⟨k, top⟩
  rw [Set.mem_setOf_eq, zero _ fun j hj _ => hb j (by omega)] at m
  cases m
end Refine.Ogive
