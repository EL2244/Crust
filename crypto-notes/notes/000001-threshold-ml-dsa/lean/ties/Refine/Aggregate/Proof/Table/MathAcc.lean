import Aggregate.Outer.Statement.KeyLists
import Refine.Aggregate.Proof.Table.MathPoints
open Aggregate.Iop.ClaimFold

open Finset

namespace Refine.Aggregate.Terms

open Aggregate.Iop Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries

def columns (ln : ℕ) : ℕ := if 10 < ln then ln + 9 else 19

theorem constAt_zOf (MU M cols : ℕ) (k : Fin (MU + M + 6)) :
    constAt MU M cols k = (zOf MU M cols k).map Bool.toNat := by
  have := k.2
  unfold constAt zOf
  split_ifs <;> first | rfl | omega

theorem card_above {MU M cols : ℕ} (hc : cols ≤ MU) (hm : 18 ≤ M) (a n : ℕ) (h : a ≤ n) :
    ∑ k ∈ range n, (if a ≤ k ∧ constAt MU M cols k = none then 1 else 0) =
      freeCount MU M cols n - freeCount MU M cols a := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    exact sum_eq_zero fun k hk => if_neg fun e => absurd (mem_range.1 hk) (by omega)
  | succ n h ih =>
    rw [sum_range_succ, ih]
    have e : constAt MU M cols n = none ↔ ¬ MU + M + 2 + 3 ≤ n ∧
        ¬ ((cols ≤ n ∧ n < MU) ∨ (MU + 18 ≤ n ∧ n < MU + M)) := by
      unfold constAt; split_ifs <;> simp only [false_iff, true_iff] <;> omega
    have mono : freeCount MU M cols a ≤ freeCount MU M cols n := by unfold freeCount; omega
    by_cases hn : constAt MU M cols n = none
    · have := e.1 hn
      have : freeCount MU M cols (n + 1) = freeCount MU M cols n + 1 := by unfold freeCount; omega
      rw [if_pos ⟨h, hn⟩]; omega
    · have := mt e.2 hn
      have : freeCount MU M cols (n + 1) = freeCount MU M cols n := by unfold freeCount; omega
      rw [if_neg fun q => hn q.2]; omega

theorem card_zOf {MU M cols : ℕ} (hc : cols ≤ MU) (hm : 18 ≤ M) (k : Fin (MU + M + 6))
    [DecidablePred fun k' => k < k' ∧ zOf MU M cols k' = none] :
    #{k' | k < k' ∧ zOf MU M cols k' = none} = cols + 23 - freeCount MU M cols (k + 1) := by
  rw [← freeCount_all hc hm, ← card_above hc hm _ _ k.2, card_filter,
    ← Fin.sum_univ_eq_sum_range fun j => if k + 1 ≤ j ∧ constAt MU M cols j = none then 1 else 0]
  refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [constAt_zOf, Option.map_eq_none_iff]; rfl

def nextFour (c : List Word) : List Word := if 4 ≤ c.length then c.take 4 else [0, 0, 0, 0]

def expandFrom (MU M cols : ℕ) : ℕ → List Word → List Word
  | 0, c => nextFour c
  | n + 1, c => match constAt MU M cols n with
    | some x => [wd x, 0, 0, 0] ++ expandFrom MU M cols n c
    | none => nextFour c ++ expandFrom MU M cols n (c.drop 4)

def expandList (MU M lty cols : ℕ) (c : List Word) : List Word :=
  expandFrom MU M cols (MU + M + 2 + lty) c

theorem nextFour_length (c : List Word) : (nextFour c).length = 4 := by
  unfold nextFour; split_ifs <;> simp [*]

theorem nextFour_drop {c : List Word} {free : ℕ → Word} {j : ℕ} (h : j + 4 ≤ c.length)
    (e : ∀ i < j + 4, free i = pt c i) :
    nextFour (c.drop j) = (List.range 4).map fun l => free (j + l) := by
  rw [nextFour, if_pos (by rw [List.length_drop]; omega)]
  refine List.ext_getElem (by simp; omega) fun l h1 h2 => ?_
  have hl : l < 4 := by simpa using h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [e _ (by omega), pt, List.getD_eq_getElem _ _ (by omega)]

theorem expandFrom_eq {MU M cols : ℕ} (hc : cols ≤ MU) (hm : 18 ≤ M) {c : List Word}
    {free : ℕ → Word} (h : 4 * (cols + 24) ≤ c.length) (e : ∀ i < 4 * (cols + 24), free i = pt c i)
    (n : ℕ) : expandFrom MU M cols n (c.drop (4 * (cols + 23 - freeCount MU M cols n))) =
      ((List.range n).reverse.flatMap fun k => match constAt MU M cols k with
        | some x => [wd x, 0, 0, 0]
        | none => (List.range 4).map fun l =>
            free (4 * (cols + 23 - freeCount MU M cols (k + 1)) + l)) ++
      (List.range 4).map fun l => free (4 * (cols + 23) + l) := by
  induction n with
  | zero =>
    simp only [expandFrom, freeCount, List.range_zero, List.reverse_nil, List.flatMap_nil,
      List.nil_append, Nat.zero_min, Nat.zero_sub, Nat.sub_zero, Nat.add_zero]
    exact nextFour_drop (by omega) fun i hi => e i (by omega)
  | succ n ih =>
    rw [List.range_succ (n := n), List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.append_assoc, ← ih, expandFrom]
    cases hk : constAt MU M cols n with
    | some x =>
      have : freeCount MU M cols (n + 1) = freeCount MU M cols n := by
        unfold constAt at hk; unfold freeCount; split_ifs at hk <;> omega
      simp only [this]
    | none =>
      have : freeCount MU M cols (n + 1) = freeCount MU M cols n + 1 ∧
          freeCount MU M cols n < cols + 23 := by
        unfold constAt at hk; unfold freeCount; split_ifs at hk; omega
      simp only [List.drop_drop]
      rw [nextFour_drop (by omega) fun i hi => e i (by omega)]
      congr 3; omega

def chunk (MU M cols : ℕ) (free : ℕ → Word) (k : Fin (MU + M + 6)) : List Word :=
  match zOf MU M cols k with
  | some c => [wd c.toNat, 0, 0, 0]
  | none => (List.range 4).map fun l => free (4 * #{k' | k < k' ∧ zOf MU M cols k' = none} + l)

theorem chunk_length (MU M cols : ℕ) (free : ℕ → Word) (k : Fin (MU + M + 6)) :
    (chunk MU M cols free k).length = 4 := by unfold chunk; split <;> simp

def pad16 (s : List Word) : List Word := s ++ List.replicate ((16 - s.length % 16) % 16) 0

theorem pad16_of_dvd {s : List Word} (h : s.length % 16 = 0) : pad16 s = s := by
  simp [pad16, h]

theorem pad16_length (s : List Word) : (pad16 s).length % 16 = 0 := by
  simp only [pad16, List.length_append, List.length_replicate]; omega

theorem pad16_step {s : List Word} (h : s.length % 16 ≠ 0) : pad16 (s ++ [0]) = pad16 s := by
  simp only [pad16, List.length_append, List.length_singleton, List.append_assoc]
  rw [show (16 - s.length % 16) % 16 = (16 - (s.length + 1) % 16) % 16 + 1 by omega,
    List.replicate_succ]
  rfl

def statementList (level : Word) (key root msg acc payload : List Word) : List Word :=
  pad16 ([1, level] ++ key ++ root ++ msg) ++ acc ++ payload

def ParseOk (sl n : ℕ) (st : List Word) : Prop :=
  sl ≤ 30 ∧ st.length ≤ 2 ^ sl ∧ st.getD 0 0 = 1 ∧ 36 + 4 * n ≤ st.length ∧
    ∀ i, 23 ≤ i → i < 32 → st.getD i 0 = 0

def elWords (st : List Word) (i : ℕ) : Fin 4 → Word := fun l => st.getD (32 + 4 * i + l) 0

def accPoint {E : Type} (e : (Fin 4 → Word) → E) (st : List Word) (n : ℕ) : List E :=
  ((List.range n).map fun i => e (elWords st i)).reverse
def accValue {E : Type} (e : (Fin 4 → Word) → E) (st : List Word) (n : ℕ) : E := e (elWords st n)
def payloadOf (st : List Word) (n : ℕ) : List Word := st.drop (36 + 4 * n)

@[simp] theorem accPoint_length {E : Type} (e : (Fin 4 → Word) → E) (st : List Word) (n : ℕ) :
    (accPoint e st n).length = n := by simp [accPoint]

theorem pt_accPoint {E : Type} [Zero E] (e : (Fin 4 → Word) → E) (st : List Word) {n k : ℕ}
    (h : k < n) : pt (accPoint e st n) k = e (elWords st (n - 1 - k)) := by
  rw [pt, List.getD_eq_getElem _ _ (by simpa using h)]
  simp [accPoint, List.getElem_reverse]

theorem get_four {α β : Type} (f : α → List β) (h : ∀ x, (f x).length = 4) (l : List α) (i : ℕ)
    (hi : i < l.length) (j : ℕ) (hj : j < 4) : (l.flatMap f)[4 * i + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [List.getElem?_append_left (show j < (f a).length by rw [h]; exact hj)]
    | succ i =>
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [h]; omega), h,
        show 4 * (i + 1) + j - 4 = 4 * i + j by omega, ih i (by simpa using hi)]
      rfl

theorem length_four {α β : Type} (f : α → List β) (h : ∀ x, (f x).length = 4) (l : List α) :
    (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, h]; omega

end Refine.Aggregate.Terms
