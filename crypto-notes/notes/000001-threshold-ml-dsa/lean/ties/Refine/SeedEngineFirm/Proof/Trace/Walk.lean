import Refine.SeedEngineFirm.Proof.Trace.Numbers
import Refine.SeedEngine.Proof.Tree.Follow
import Refine.SeedEngine.Proof.Tree.SumsMath
/-! # The runs of leaves, one after another -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Trace
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Finset Classical
open Rust hiding parts
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Link
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Proof.Follow Refine.SeedEngineFirm.Trace
open Refine.SeedEngine.Batch.Check (upto)
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (Stage parts)
open Common (Bytes)

section
variable {α β : Type}
/-- The lists f r a for the items r, where a grows by the size of each item. -/
def walk (f : α → ℕ → List β) (size : α → ℕ) : ℕ → List α → List β
  | _, [] => []
  | a, r :: l => f r a ++ walk f size (a + size r) l
theorem walk_append (f : α → ℕ → List β) (size : α → ℕ) (a : ℕ) (l l' : List α) :
    walk f size a (l ++ l') = walk f size a l ++ walk f size (a + (l.map size).sum) l' := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons r l ih => simp [walk, ih, Nat.add_assoc]
theorem walk_nil {f : α → ℕ → List β} (size : α → ℕ) (a : ℕ) {l : List α} (h : ∀ r ∈ l, ∀ a, f r a = []) : walk f size a l = [] := by
  induction l generalizing a with
  | nil => rfl
  | cons r l ih => rw [walk, h r (by simp), ih _ fun s hs => h s (by simp [hs])]; rfl
theorem walk_range (f : α → ℕ → List β) (size : α → ℕ) (a c n : ℕ) (t : ℕ → α) (h : ∀ i < n, size (t i) = c) :
    walk f size a ((List.range n).map t) = (List.range n).flatMap fun i => f (t i) (a + i * c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, walk_append, ih fun i hi => h i (by omega), List.flatMap_append, List.map_map,
      sum_const (List.range n) (size ∘ t) c fun i hi => h i (by have := List.mem_range.1 hi; omega)]
    simp [walk]
theorem flat_if (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → β) :
    (l.flatMap fun i => if p i then [g i] else []) = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem walk_eq (T : List (α × ℕ)) (p : α → Prop) [DecidablePred p] (g : α → ℕ → β) (size : α → ℕ) (q : α × ℕ → Bool) (st : ℕ → ℕ)
    (hq : ∀ a, ∀ i < T.length, (q (a, i) = true ↔ p a ∧ (T.map (·.2))[i]! ≠ 0))
    (hs : ∀ i < T.length, st i = (((T.map (·.1)).take i).map size).sum) :
    ((T.map (·.1)).zipIdx.filter q).map (fun r => g r.1 (st r.2)) =
      walk (fun t a => if p t.1 ∧ t.2 ≠ 0 then [g t.1 a] else []) (size ·.1) 0 T := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T t ih =>
    have q1 := hq t.1 T.length (by simp)
    have s1 := hs T.length (by simp)
    rw [List.map_append, List.getElem!_append_right _ _ _ (by simp)] at q1
    rw [List.map_append, List.take_left' (by simp), List.map_map] at s1
    rw [List.map_append, List.zipIdx_append, List.filter_append, List.map_append, walk_append, ih (fun a i hi => by
      rw [hq a i (by simp; omega), List.map_append, List.getElem!_append_left _ _ _ (by simpa using hi)]) fun i hi => by
      rw [hs i (by simp; omega), List.map_append, List.take_append_of_le_length (by simpa using hi.le)]]
    congr 1
    simp only [List.map_cons, List.map_nil, List.zipIdx_singleton, List.length_map, Nat.zero_add, List.filter_singleton, walk, List.append_nil]
    split_ifs with c
    · rw [q1.2 (by simpa using c)]; simp [s1, Function.comp_def]
    · rw [(Bool.eq_false_iff (b := q _)).2 fun d => c (by simpa using q1.1 d)]; rfl
end

variable (P : Plan) (y : Linked) (χ : ℕ → Expo) (d : Dealer)
/-- The runs of vector n and those of the sums, each with its weight. -/
def numTags (n : ℕ) : List ((ℕ × (ℕ → Expo)) × ℕ) :=
  (List.range (bitsN P n)).map fun i => ((wireN P n i, fun a => weightN P n i * etaBase P y χ n a), weightN P n i)
def moreTag (j : ℕ) : (ℕ × (ℕ → Expo)) × ℕ := ((moreWire d j, moreEta χ d j), 1)
/-- What a run gives in slot s from leaf a on, and its leaves. -/
def gives (u : List K) (s : ℕ) (t : (ℕ × (ℕ → Expo)) × ℕ) (a : ℕ) : List (ℕ × List K) :=
  if (node P t.1.1).slot.val = s ∧ t.2 ≠ 0 then
    [(t.1.1, (List.range (node P t.1.1).count.val).map fun i => eqAt u (a + i) * (gen ^ (t.1.2 i).val + 1))] else []
def sizeOf (t : (ℕ × (ℕ → Expo)) × ℕ) : ℕ := 64 * upto (node P t.1.1).count.val 64
variable {P y χ d}

theorem map_range {α β : Type} [Inhabited α] (l : List α) (f : α → β) : l.map f = (List.range l.length).map fun i => f l[i]! :=
  List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]
theorem last_eq (g : Bytes) (x : Mem) (s : ℕ) : last P y g χ x d s =
    let leaves := walk (gives P (stageOn P g χ x d [] (parts d.depth.val)).u s) (sizeOf P) 0
      ((nats d.numbers.val).flatMap (numTags P y χ) ++ (List.range (2 * d.sums.val.length)).map (moreTag χ d))
    let c := claimAt P g χ x d (parts d.depth.val)
    if s = 0 then (leaves ++ [(listWire P d, c.1)], c.2 + 1) else (leaves, 0) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (nats d.numbers.val).flatMap (numTags P y χ) ++ (List.range (2 * d.sums.val.length)).map (moreTag χ d) := ⟨_, rfl⟩
  have e1 : runs P y χ d = T.map (·.1) := by
    rw [hT, runs, pairs_eq, List.map_append, List.map_flatMap, List.map_map]
    congr 1
    · exact List.flatMap_congr fun n _ => by rw [map_range, numTags, List.map_map]; rfl
    · exact List.map_congr_left fun j _ => by simp only [Function.comp, moreTag, moreWire, moreEta]; split <;> rfl
  have e2 : weights P d = T.map (·.2) := by
    rw [hT, weights, pairs_eq (f := fun _ => 1) (g := fun _ => 1), List.map_append, List.map_flatMap, List.map_map]
    congr 1
    · exact List.flatMap_congr fun n _ => by rw [map_range, numTags, List.map_map]; rfl
    · exact List.map_congr_left fun j _ => by simp [moreTag]
  rw [← hT, last, e1, e2]
  dsimp only
  rw [walk_eq T (fun a => (node P a.1).slot.val = s) (fun r a => (r.1, (List.range (node P r.1).count.val).map fun i =>
    eqAt (stageOn P g χ x d [] (parts d.depth.val)).u (a + i) * (gen ^ (r.2 i).val + 1))) (fun a => 64 * upto (node P a.1).count.val 64) _ _
    (fun _ _ _ => decide_eq_true_iff) fun _ _ => rfl]
  rfl

theorem eq_word (u : List K) (a t : ℕ) (z : K) : z * eqAt (u.take 6) (t % 64) * eqAt (u.drop 6) (a + t / 64) = eqAt u (64 * a + t) * z := by
  rw [show 64 * a + t = 2 ^ 6 * (a + t / 64) + t % 64 by omega, Groups.eqAt_split u 6 (t % 64) _ (by omega)]; ring
theorem num_size (h : LinkOk P) {n i : ℕ} (hn : n < P.numbers.val.length) (hi : i < bitsN P n) (η w) :
    sizeOf P ((wireN P n i, η), w) = 64 * wordsN P n := by rw [sizeOf, (wireN_is h hn hi).2.2]; rfl
theorem nums_size (h : LinkOk P) (hd : DealerOk P d) (l : ℕ) :
    ((((nats d.numbers.val).take l).flatMap (numTags P y χ)).map (sizeOf P)).sum = 64 * startAt P d l := by
  rw [startAt, ← List.sum_map_mul_left, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun n hn => ?_)
  have hn := nats_lt hd (List.mem_of_mem_take hn)
  simp only [Function.comp_def, numTags, List.map_map]
  rw [sum_const _ _ (64 * wordsN P n) fun i hi => num_size h hn (List.mem_range.1 hi) _ _, List.length_range]; ring
theorem num_walk (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) (u : List K) (s a : ℕ) :
    walk (gives P u s) (sizeOf P) (64 * a) (numTags P y χ n) = (hereIn P n s).map fun i => (wireN P n i,
      (List.range (numbersAt P n).count.val).map fun t => (gen ^ ((weightN P n i : Expo) * etaBase P y χ n t).val + 1) *
        eqAt (u.take 6) (t % 64) * eqAt (u.drop 6) (a + (i * wordsN P n + t / 64))) := by
  rw [numTags, walk_range _ _ _ (64 * wordsN P n) _ _ fun i hi => num_size h hn hi _ _, hereIn, ← flat_if]
  refine List.flatMap_congr fun i hi => ?_
  unfold gives
  refine if_congr Iff.rfl ?_ rfl
  dsimp only
  rw [(wireN_is h hn (List.mem_range.1 hi)).2.2]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [← Nat.add_assoc, eq_word]
  congr 2
  ring
theorem more_size (hd : DealerOk P d) {j : ℕ} (hj : j ≤ 2 * d.sums.val.length) :
    64 * endN P d + (((List.range j).map (moreTag χ d)).map (sizeOf P)).sum = 64 * moreAt P d j := by
  rw [moreAt, Nat.mul_add, ← List.sum_map_mul_left, List.map_map]
  refine congrArg _ (congrArg _ (List.map_congr_left fun i hi => ?_))
  simp only [Function.comp, sizeOf, moreTag, (more_is hd ((List.mem_range.1 hi).trans_le hj)).1.2.2]
  rfl

end Refine.SeedEngineFirm.Proof.Trace
