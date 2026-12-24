import Refine.PingoHelped.Proof.Plans.Small
import Refine.Pingo.Proof.Keys.Load
/-! # The text on heads reads just the heads of valid plans -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

/-- The numbers that name a row. -/
def Line.mark (l : Line) : List ℕ := l.kind :: l.stock.toNat :: l.cell :: l.numbers.take 9
theorem mark_inj : ∀ l ∈ allLines, ∀ l' ∈ allLines, l.mark = l'.mark → l = l' := by decide +kernel
theorem numbers_length (l : Line) : l.numbers.length = 43 := by simp [Line.numbers, List.range_succ]
theorem words_length (l : List ℕ) : (l.flatMap (le 8)).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, le_length, ih, List.length_cons]; omega
theorem flat_inj : ∀ (a b : List ℕ), (∀ v ∈ a, v < 2 ^ 64) → (∀ v ∈ b, v < 2 ^ 64) → a.flatMap (le 8) = b.flatMap (le 8) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simpa using congrArg List.length h
  | _ :: _, [], _, _, h => by simpa using congrArg List.length h
  | x :: a, y :: b, ha, hb, h => by
    obtain ⟨e1, e2⟩ := List.append_inj (show le 8 x ++ _ = le 8 y ++ _ from h) (by simp)
    have := congrArg number e1
    rw [number_le, number_le, show 256 ^ 8 = 2 ^ 64 by norm_num, Nat.mod_eq_of_lt (ha x (by simp)), Nat.mod_eq_of_lt (hb y (by simp))] at this
    rw [this, flat_inj a b (fun v m => ha v (by simp [m])) (fun v m => hb v (by simp [m])) e2]

namespace Plan
variable (x : Plan)
def version : ℕ := if x.forms = 0 then 4 else 5
def form : ℕ := if x.forms ≠ 0 then x.forms else if x.line.dealt then 2 else if x.closed then 129 else 1
theorem fixed_eq : x.fixed = le 1 x.version ++ (le 1 x.form ++ (le 1 x.line.kind ++ (le 1 x.line.stock.toNat ++ (le 2 x.approvers ++
    (le 2 x.receivers ++ (le 2 x.line.cell ++ x.line.numbers.flatMap (le 8))))))) := by
  simp only [fixed, version, form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem fixed_length : x.fixed.length = 354 := by simp only [fixed_eq, List.length_append, le_length, words_length, numbers_length]
theorem fields : number ((x.fixed.drop 0).take 1) = x.version % 256 ∧ number ((x.fixed.drop 1).take 1) = x.form % 256 ∧
    number ((x.fixed.drop 4).take 2) = x.approvers % 2 ^ 16 ∧ number ((x.fixed.drop 6).take 2) = x.receivers % 2 ^ 16 := by
  have d {a b : Bytes} {n k : ℕ} (h : a.length = n) : (a ++ b).drop (n + k) = b.drop k := by subst h; simp
  have t {a b : Bytes} {n : ℕ} (h : a.length = n) : ((a ++ b).drop 0).take n = a := List.take_left' h
  rw [fixed_eq]
  refine ⟨by rw [t (le_length ..), number_le, pow_one], ?_, ?_, ?_⟩
  · rw [d (k := 0) (le_length ..), t (le_length ..), number_le, pow_one]
  · rw [d (k := 3) (le_length ..), d (k := 2) (le_length ..), d (k := 1) (le_length ..), d (k := 0) (le_length ..), t (le_length ..), number_le]
    norm_num
  · rw [d (k := 5) (le_length ..), d (k := 4) (le_length ..), d (k := 3) (le_length ..), d (k := 2) (le_length ..), d (k := 0) (le_length ..),
      t (le_length ..), number_le]
    norm_num
variable {x}
theorem fixed_line {y : Plan} (hx : x.line ∈ allLines) (hy : y.line ∈ allLines) (h : x.fixed = y.fixed) : x.line = y.line := by
  have fx := fine_all _ hx; have fy := fine_all _ hy
  rw [fixed_eq, fixed_eq] at h
  have cut {n a b : ℕ} {u v : Bytes} (h : le n a ++ u = le n b ++ v) : a % 256 ^ n = b % 256 ^ n ∧ u = v :=
    have e := List.append_inj h (by simp)
    ⟨by simpa only [number_le] using congrArg number e.1, e.2⟩
  obtain ⟨k, h⟩ := cut (cut (cut h).2).2
  obtain ⟨s, h⟩ := cut h
  obtain ⟨c, h⟩ := cut (cut (cut h).2).2
  have := fx.2.1; have := fy.2.1; have := fx.2.2.2.2.1; have := fy.2.2.2.2.1
  have := Bool.toNat_le x.line.stock; have := Bool.toNat_le y.line.stock
  refine mark_inj _ hx _ hy ?_
  rw [Line.mark, Line.mark, flat_inj _ _ (fun v m => (fx.2.2.2.2.2.2.2.2.2 v m).trans (by norm_num))
    (fun v m => (fy.2.2.2.2.2.2.2.2.2 v m).trans (by norm_num)) h, show x.line.kind = y.line.kind by omega,
    show x.line.stock.toNat = y.line.stock.toNat by omega, show x.line.cell = y.line.cell by omega]
end Plan

/-- The plans with no lists that a head may name. -/
def choices (a : ℕ) (c : Bool) (f r : ℕ) : List Plan :=
  (if f = 0 then online.map (⟨·, a, c, [], 0, 0⟩) else aheadLines.map (⟨·, 0, false, [], 0, f⟩)) ++ dealtLines.map (⟨·, a, false, [], r, 0⟩)
theorem mem_choices {a c f r} {y : Plan} : y ∈ choices a c f r ↔ (f = 0 ∧ y.line ∈ online ∧ y = ⟨y.line, a, c, [], 0, 0⟩) ∨
    (f ≠ 0 ∧ y.line ∈ aheadLines ∧ y = ⟨y.line, 0, false, [], 0, f⟩) ∨ y.line ∈ dealtLines ∧ y = ⟨y.line, a, false, [], r, 0⟩ := by
  have one {L : List Line} {g : Line → Plan} (hg : ∀ l, (g l).line = l) : y ∈ L.map g ↔ y.line ∈ L ∧ y = g y.line :=
    List.mem_map.trans ⟨by rintro ⟨l, m, rfl⟩; rw [hg]; exact ⟨m, rfl⟩, fun h => ⟨_, h.1, h.2.symm⟩⟩
  rw [choices, List.mem_append, one fun _ => rfl]
  split
  · rw [one fun _ => rfl]; simp [*]
  · rw [one fun _ => rfl]; simp [*]
theorem choice_line {a c f r} {y : Plan} (h : y ∈ choices a c f r) : y.line ∈ allLines :=
  mem_all.2 ((mem_choices.1 h).imp (·.2.1) (Or.imp (·.2.1) (·.1)))
theorem choice_find {a c f r} {y : Plan} (h : y ∈ choices a c f r) : (choices a c f r).find? (·.fixed = y.fixed) = some y := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, h, by simp⟩ : ((choices a c f r).find? (·.fixed = y.fixed)).isSome)
  have m := List.mem_of_find?_eq_some e
  have l := Plan.fixed_line (choice_line m) (choice_line h) (by simpa using List.find?_some e)
  obtain ⟨d1, d2, d3⟩ := dealt_iff
  rw [e]; congr 1
  rcases mem_choices.1 m with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a2, a3⟩ <;> rcases mem_choices.1 h with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b2, b3⟩ <;>
    first
    | exact absurd b1 a1
    | exact absurd a1 b1
    | exact a3.trans (l ▸ b3.symm)
    | exact absurd ((d3 _ b2).symm.trans (l ▸ d1 _ a2)) (by simp)
    | exact absurd ((d3 _ b2).symm.trans (l ▸ d2 _ a2)) (by simp)
    | exact absurd ((d3 _ a2).symm.trans (l ▸ d1 _ b2)) (by simp)
    | exact absurd ((d3 _ a2).symm.trans (l ▸ d2 _ b2)) (by simp)
/-- The lists of a head. -/
def listsOf (n : ℕ) (b : Bytes) : List ℕ := (range n).map fun m => number ((b.drop (8 * m)).take 8)
theorem listsOf_flat (n : ℕ) (b : Bytes) (h : b.length = 8 * n) : (listsOf n b).flatMap (le 8) = b := by
  have e (i : ℕ) (hi : i ∈ range n) : le 8 (number ((b.drop (8 * i)).take 8)) = (b.drop (8 * i)).take 8 := by
    have := le_number ((b.drop (8 * i)).take 8)
    rwa [show ((b.drop (8 * i)).take 8).length = 8 by simp at hi ⊢; omega] at this
  rw [listsOf, List.flatMap_map, List.flatMap_congr e]
  have key (k : ℕ) : (range k).flatMap (fun i => (b.drop (8 * i)).take 8) = b.take (8 * k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp
  rw [key, List.take_of_length_le (by omega)]
theorem listsOf_lt (n : ℕ) (b : Bytes) : ∀ v ∈ listsOf n b, v < 2 ^ 64 := fun v m => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact (number_lt _).trans_le ((Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..)).trans (by norm_num))
/-- The choices for a head h. -/
def choicesOf (h : Bytes) : List Plan := choices (number ((h.drop 4).take 2)) (decide (128 ≤ number ((h.drop 1).take 1)))
  (if number ((h.drop 0).take 1) = 5 then number ((h.drop 1).take 1) else 0) (number ((h.drop 6).take 2))
theorem planned_run (b : Bytes) : (planned b).run = some (if 354 ≤ b.length then
    ((choicesOf (b.take 354)).find? (·.fixed = b.take 354)).elim (.error .Refused) fun y => let s := b.drop 354
      if 8 * y.line.count ≤ s.length then
        if Plan.Valid { y with lists := listsOf y.line.count (s.take (8 * y.line.count)) } then
          .ok ({ y with lists := listsOf y.line.count (s.take (8 * y.line.count)) }, s.drop (8 * y.line.count)) else .error .Refused
      else .error .Malformed else .error .Malformed) := by
  unfold planned
  rw [run_bind, run_take]
  split
  swap; · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse]
  show (some (((choicesOf (b.take 354)).find? (·.fixed = b.take 354)).elim _ _) >>= _) = _
  cases (choicesOf (b.take 354)).find? (·.fixed = b.take 354) with
  | none => rfl
  | some y =>
    simp only [Option.elim, Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_take]
    split
    swap; · rfl
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_need]
    unfold listsOf
    split <;> rfl
theorem Plan.Valid.choice {x : Plan} (h : x.Valid) : { x with lists := [] } ∈ choicesOf x.fixed := by
  obtain ⟨f0, f1, f4, f6⟩ := x.fields
  have r := h.rowed
  obtain ⟨d1, d2, d3⟩ := dealt_iff
  obtain ⟨l, a, c, v, n, f⟩ := x
  rw [choicesOf, f0, f1, f4, f6, mem_choices]
  simp only [Plan.version, Plan.form, Plan.row] at r ⊢
  rcases h with ⟨h1, rfl, rfl, -, h5, -⟩ | ⟨h1, h2, h3, rfl, rfl, -, rfl⟩ | ⟨h1, rfl, -, h4, -, h6, -, rfl⟩
  · refine .inl ⟨by simp, h1, ?_⟩
    simp only [Plan.row] at h5
    rw [Nat.mod_eq_of_lt (a := a) (by omega)]
    cases c <;> simp [d1 l h1]
  · dsimp only at h2 h3
    have e : f % 256 = f := Nat.mod_eq_of_lt (by omega)
    exact .inr (.inl ⟨by simp [show f ≠ 0 by omega, e], h1, by simp [show f ≠ 0 by omega, e]⟩)
  · simp only [Plan.row] at h4 h6
    exact .inr (.inr ⟨h1, by rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]⟩)

theorem one_head : OneHead := fun b x s => by
  rw [planned_run]
  constructor
  · intro h
    split at h
    swap; · cases h
    rcases e : (choicesOf (b.take 354)).find? (·.fixed = b.take 354) with _ | y <;> rw [e] at h
    · cases h
    simp only [Option.elim] at h
    split_ifs at h with h1 h2 <;> cases h
    refine ⟨h2, ?_⟩
    have : y.fixed = b.take 354 := by simpa using List.find?_some e
    show b = y.fixed ++ _ ++ _
    rw [this, listsOf_flat _ _ (by simp at h1 ⊢; omega), List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨h, rfl⟩
    have l := x.fixed_length
    have c := h.parted.1
    have lt : ∀ v ∈ x.lists, v < 2 ^ 64 := fun v m => h.lt64 (h.parted.lt m)
    have lf : (x.lists.flatMap (le 8)).length = 8 * x.line.count := by rw [words_length, c]
    rw [Plan.head, List.append_assoc, if_pos (by simp [l]), List.take_left' l, List.drop_left' l,
      show (choicesOf x.fixed).find? (·.fixed = x.fixed) = some { x with lists := [] } from choice_find h.choice]
    have e : listsOf x.line.count (x.lists.flatMap (le 8)) = x.lists :=
      flat_inj _ _ (listsOf_lt _ _) lt (listsOf_flat _ _ lf)
    simp only [Option.elim]
    rw [if_pos (by simp [lf]), List.take_left' lf, List.drop_left' lf, e, if_pos h]

end Refine.PingoHelped
