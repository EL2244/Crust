import Nunatak.Engine.Proof.Delivers.Values
/-! # The schedule by counts

The parts of a signer's next body depend on the counts of bodies, halves, coins, levels and ends that each signer has sent.
This file follows these counts through the exchange of two signers that take each body, for 15 and for 31 openings. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol

/-- The counts of bodies, halves, coins, levels and ends that a signer has sent. -/
structure Cnt where (n h c l f : ℕ) deriving DecidableEq

namespace Cnt
variable (T : ℕ) (x y : Cnt)
/-- The count of halves in the next body of a signer that sent `x` and received `y`, with `T` openings. -/
def halves : ℕ := min T (y.h + 1) - x.h
/-- The next body holds a coin. -/
def Coin : Prop := y.h = T ∧ x.h + halves T x y = T ∧ x.c < 5 ∧ (x.c = 0 ∨ x.c ≤ y.l)
/-- The next body holds a level. -/
def Level : Prop := x.l < 5 ∧ x.l + 1 ≤ y.c
instance : Decidable (Coin T x y) := by unfold Coin; infer_instance
instance : Decidable (Level x y) := by unfold Level; infer_instance
/-- The next body holds the end. -/
def End : Prop := x.f = 0 ∧ y.l = 5 ∧ y.n ≠ 0 ∧ x.l + (if Level x y then 1 else 0) = 5
instance : Decidable (End x y) := by unfold End; infer_instance
/-- The counts once the next body is sent. -/
def next : Cnt := ⟨x.n + 1, x.h + halves T x y, x.c + (if Coin T x y then 1 else 0), x.l + (if Level x y then 1 else 0),
  x.f + (if End x y then 1 else 0)⟩
end Cnt

/-- The counts before body `k` of the exchange: those of its sender, and those of its receiver. -/
def turn (T : ℕ) : ℕ → Cnt × Cnt
  | 0 => (⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩)
  | k + 1 => ((turn T k).2, Cnt.next T (turn T k).1 (turn T k).2)

/-- What the counts meet at body `k`, for `k` up to `T + 11`: the body is not empty; a level comes once all halves are out,
and the fifth once they were out before; no end comes before body `T + 10`, and the last two bodies hold one each. -/
def Turn (T k : ℕ) : Prop :=
  let x := (turn T k).1
  let y := (turn T k).2
  (x.n = 0 ∨ Cnt.halves T x y ≠ 0 ∨ Cnt.Coin T x y ∨ Cnt.Level x y ∨ Cnt.End x y) ∧ x.h + Cnt.halves T x y ≤ T ∧
  (Cnt.Level x y → x.h + Cnt.halves T x y = T ∧ y.h = T) ∧ (x.l = 4 → x.h = T ∧ y.h = T) ∧ x.f = 0 ∧
  (y.f = 0 ↔ k ≤ T + 10) ∧ (Cnt.End x y ↔ T + 10 ≤ k) ∧ (T + 10 ≤ k → x.h = T ∧ y.h = T ∧ Cnt.halves T x y = 0) ∧
  x.n = k / 2 ∧ y.n = (k + 1) / 2
instance (T k : ℕ) : Decidable (Turn T k) := by unfold Turn; infer_instance
theorem turn_short : ∀ k < 27, Turn 15 k := by decide +kernel
theorem turn_long : ∀ k < 43, Turn 31 k := by decide +kernel

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)
theorem total_cases (I : Inputs F M) : I.total = if 0 < I.rq.plan.fresh then 31 else 15 := by
  unfold Inputs.total Inputs.nonceOpenings; split <;> rfl
theorem turn_ok (I : Inputs F M) {k : ℕ} (hk : k ≤ I.total + 11) : Turn I.total k := by
  rw [total_cases] at hk ⊢
  split at hk
  · next h => rw [if_pos h]; exact turn_long k (by omega)
  · next h => rw [if_neg h]; exact turn_short k (by omega)

/-- The counts of a list of bodies. -/
def cnt (bs : List (Body F)) : Cnt := ⟨bs.length, (bs.flatMap (·.halves)).length, (bs.filterMap (·.coin)).length,
  (bs.filterMap (·.level)).length, (bs.filterMap (·.fin)).length⟩

variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
theorem filter_between (T m t : ℕ) :
    (List.range T).filter (fun x => m ≤ x ∧ x ≤ t) = List.range' m (min T (t + 1) - m) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : m ≤ T ∧ T ≤ t
    · rw [show min (T + 1) (t + 1) - m = min T (t + 1) - m + 1 by omega, List.range'_concat]
      simp [h]; omega
    · rw [show min (T + 1) (t + 1) - m = min T (t + 1) - m by omega]
      simp [h]
theorem opens_eq : opens I st = List.range' (cnt st.mine).h (Cnt.halves I.total (cnt st.mine) (cnt st.theirs)) :=
  filter_between _ _ _
theorem length_foldl_concat {α β : Type} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun acc x => acc ++ [f acc x]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp; omega
theorem length_newHalves : (newHalves I P st).length = Cnt.halves I.total (cnt st.mine) (cnt st.theirs) := by
  unfold newHalves
  rw [length_foldl_concat (fun acc x => I.myHalf P (withHalves st acc) x), opens_eq]
  simp
theorem sendsCoin_iff : SendsCoin I st ↔ Cnt.Coin I.total (cnt st.mine) (cnt st.theirs) := by
  unfold SendsCoin
  rw [opens_eq, List.length_range']
  rfl
theorem sendsLevel_iff : SendsLevel st ↔ Cnt.Level (cnt st.mine) (cnt st.theirs) := Iff.rfl
theorem sendsEnd_iff : SendsEnd st ↔ Cnt.End (cnt st.mine) (cnt st.theirs) := by
  unfold SendsEnd Cnt.End
  simp only [sendsLevel_iff]
  refine and_congr (by simp only [cnt]; omega) (and_congr Iff.rfl (and_congr (by simp [cnt]) ?_))
  rw [show Inputs.levelsOut st = (cnt st.mine).l from rfl]

theorem next_first : (next o I P st).first = if st.mine = [] then some (ev o (I.firstPart P st)) else none := rfl
theorem next_halves : (next o I P st).halves = newHalves I P st := rfl
theorem next_coin : (next o I P st).coin = if SendsCoin I st then some (shown ((I.seedD I.sid).coins I.other)
    (five (Inputs.coinsOut st)), (Inputs.otherFromPart P).2 (five (Inputs.coinsOut st))) else none := rfl
theorem next_level : (next o I P st).level = if SendsLevel st then
    some (ev o (I.myLevel P (withHalves st (newHalves I P st)) (five (Inputs.levelsOut st)))) else none := rfl
theorem next_fin : (next o I P st).fin = if SendsEnd st then
    some (endOf o I I.me (I.transcript (ev o (I.digests P)) st.mine st.theirs) (plain o I P st)) else none := rfl

theorem length_filterMap_ite {α β : Type} (f : α → Option β) (l : List α) (a : α) (c : Prop) [Decidable c] (v : β)
    (h : f a = if c then some v else none) :
    ((l ++ [a]).filterMap f).length = (l.filterMap f).length + if c then 1 else 0 := by
  rw [List.filterMap_append]
  split <;> simp_all

/-- The counts after the next body. -/
theorem cnt_next : cnt (st.mine ++ [next o I P st]) = Cnt.next I.total (cnt st.mine) (cnt st.theirs) := by
  unfold Cnt.next
  rw [cnt, length_filterMap_ite _ _ _ _ _ (next_coin o I P st), length_filterMap_ite _ _ _ _ _ (next_level o I P st),
    length_filterMap_ite _ _ _ _ _ (next_fin o I P st)]
  simp only [sendsCoin_iff, sendsLevel_iff, sendsEnd_iff, List.length_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, next_halves, length_newHalves, List.length_singleton]
  congr
/-- A body whose counts are not all zero is not empty. -/
theorem next_ne_empty (h : (cnt st.mine).n = 0 ∨ Cnt.halves I.total (cnt st.mine) (cnt st.theirs) ≠ 0 ∨
    Cnt.Coin I.total (cnt st.mine) (cnt st.theirs) ∨ Cnt.Level (cnt st.mine) (cnt st.theirs) ∨
    Cnt.End (cnt st.mine) (cnt st.theirs)) :
    (next o I P st).first.isSome ∨ (next o I P st).halves ≠ [] ∨ (next o I P st).coin.isSome ∨
      (next o I P st).level.isSome ∨ (next o I P st).fin.isSome := by
  rw [next_first, next_halves, next_coin, next_level, next_fin]
  rcases h with h | h | h | h | h
  · left; rw [if_pos (List.length_eq_zero_iff.1 h)]; rfl
  · right; left; intro e; apply h; rw [← length_newHalves I P, e]; rfl
  · right; right; left; rw [if_pos ((sendsCoin_iff I st).2 h)]; rfl
  · right; right; right; left; rw [if_pos ((sendsLevel_iff st).2 h)]; rfl
  · right; right; right; right; rw [if_pos ((sendsEnd_iff st).2 h)]; rfl
end Nunatak.Engine.Delivery
