import ExactSeeds.Robust.Proof.Base
import ExactSeeds.Shares.Proof.CheckBatch
import ExactSeeds.SlotRuns.Proof.CheckBatch
/-! The error of the first claim of a test is the weighted sum of its rows, and uniform weights rarely hide a false row. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Checks
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (mixed)
open Shares.Proof.Checks (sum_bitPlace sum_shortPlace sum_joined)
open SlotRuns.Proof.Checks (inner_lay)
open SeedEngine (Triple)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} (A : Mat) {x : G.Test} (h : G.Store)
/-- Only an audit covers rows of several attempts, and a test covers all rows of Fetch on a part or none. -/
structure Shaped (x : G.Test) : Prop where
  one : ∀ i c y, x.covers i c y → x.mode ≠ .audit → i = 0
  even : ∀ i P j n j' n', x.covers i .short (.fetch ⟨P, j⟩ n) → x.covers i .short (.fetch ⟨P, j'⟩ n')
/-- The products of a row in a slot. -/
def crossAt (s : G.Seen) (c : Rg) (y : Place Γ.σ c) (t : G.Sl) : G.P c := if s.home c y = t then s.cross (h.hand s t) c y else 0
/-- In each slot the products of the test on one attempt sum to the weighted products of its covered rows. -/
theorem factors_sum (V : G.Valid) (S : Shaped x) (c : Rg) (t : G.Sl) (i : Fin 5) :
    (∑ p, if x.Has i c p t then (x.factors h t i c p).1 * (x.factors h t i c p).2 else 0) =
      ∑ y, if x.covers i c y then G.weight c ((x.seen 0).wt c) i y * G.emb c (crossAt h (x.seen i) c y t) else 0 := by
  cases c
  · rw [sum_bitPlace, Fintype.sum_prod_type]
    simp only [crossAt, Seen.cross, Seen.count, range_zero, sum_empty, ite_self, map_zero, mul_zero, sum_const_zero, zero_add]
    refine sum_congr rfl fun y _ => ?_
    by_cases o : x.covers i .two (.mark y)
    · by_cases e : (x.seen i).lay.1.table y.1 y.2 = t
      · simp only [Test.Has, Seen.home, e, o, and_self, if_true, Test.factors, Engine.emb, map_sum, map_mul, mul_sum, mul_assoc, sum_range,
          Seen.pair]
      · simp only [Test.Has, Seen.home, e, and_false, if_false, sum_const_zero, map_zero, mul_zero, ite_self]
    · simp only [Test.Has, o, false_and, if_false, sum_const_zero]
  · rw [sum_shortPlace, Fintype.sum_sum_type]
    congr 1
    · simp only [Fintype.sum_sigma]
      refine sum_congr rfl fun P _ => ?_
      by_cases o : ∃ j n, x.covers i .short (.fetch ⟨P, j⟩ n)
      swap
      · refine (sum_eq_zero fun n _ => if_neg fun ⟨j, n, r, _⟩ => o ⟨j, n, r⟩).trans
          (sum_eq_zero fun j _ => sum_eq_zero fun n _ => if_neg fun r => o ⟨j, n, r⟩).symm
      obtain ⟨j₀, n₀, o⟩ := o
      have := sum_joined (fun j : Fin (Γ.σ.count P) => if (x.seen i).lay.1.short P j = t then G.left ((x.seen 0).wt .short) i ⟨P, j⟩ else 0)
        (G.right ((x.seen 0).wt .short) i P)
        (fun j (n : Fin P.width) => G.embP ((h.hand (x.seen i) t).wire .short (.b ((x.seen i).owner P) P j n)))
        fun m (n : Fin P.width) => G.embP ((x.seen i).shifts (h.hand (x.seen i) t) P m n)
      refine Eq.trans (sum_congr rfl fun n _ => ?_) (this.trans (sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_))
      · split_ifs with e
        · simp only [Test.factors, sum_filter, ite_mul, zero_mul]
        · rw [sum_eq_zero fun j _ => by rw [if_neg fun r => e ⟨j, n₀, S.even i P j₀ n₀ j n₀ o, r⟩, zero_mul], zero_mul]
      · rw [if_pos (S.even i P j₀ n₀ j m o)]
        by_cases e : (x.seen i).lay.1.short P j = t
        · simp only [crossAt, Seen.home, e, if_true, Seen.cross, Seen.count, Seen.pair, Engine.emb, V.joined, map_sum, map_mul, sum_range]
        · simp only [crossAt, Seen.home, e, if_false, map_zero, mul_zero, zero_mul]
    · rw [Fintype.sum_sigma]
      refine sum_congr rfl fun y _ => ?_
      by_cases o : x.covers i .short (.shift y)
      · by_cases e : (x.seen i).lay.1.short y.1 y.2 = t
        · simp only [Test.Has, crossAt, Seen.home, e, o, and_self, if_true, Test.factors, Seen.cross, Seen.count, Seen.pair, Engine.emb,
            map_sum, map_mul, mul_sum, mul_assoc, sum_range, Fin.is_lt, dite_true, Fin.eta]
        · simp only [Test.Has, crossAt, Seen.home, e, and_false, if_false, sum_const_zero, map_zero, mul_zero, ite_self]
      · simp only [Test.Has, o, false_and, if_false, sum_const_zero]
  · simp [crossAt, Seen.cross, Seen.count]
/-- The entries of a test are among those that the engine lays out. -/
theorem stands_entry (S : Shaped x) {c : Rg} {t : G.Sl} : ∀ p, x.Stands c t p → G.Entry x.mode (fun i => (x.seen i).lay) c t p
  | none, _ => trivial
  | some (i, p), w => by
    cases c
    · exact ⟨S.one _ _ _ w.1, w.2⟩
    · rcases p with ⟨P, n⟩ | ⟨y, n⟩
      · obtain ⟨j, m, o, e⟩ := w
        exact ⟨S.one _ _ _ o, j, e⟩
      · exact ⟨S.one _ _ _ w.1, w.2⟩
    · exact p.elim
/-- The error of the first claim is the weighted sum of all covered rows, each summed over the slots. -/
theorem batch_error (V : G.Valid) (S : Shaped x) {c : Rg} (n : c ≠ .long) : (x.batch A h c).error (x.blocks c).prod =
    ∑ i, ∑ y with x.covers i c y, G.weight c ((x.seen 0).wt c) i y * G.emb c (∑ t, (x.seen i).row A h c y t) := by
  obtain ⟨-, -, -, -, l⟩ := V.folds x.T x.mode c n
  have r : ∀ i, ∑ y with x.covers i c y, G.weight c ((x.seen 0).wt c) i y * G.emb c (∑ t, (x.seen i).row A h c y t) =
      ∑ t, ∑ y with x.covers i c y, G.weight c ((x.seen 0).wt c) i y * G.emb c ((x.seen i).row A h c y t) := fun i => by
    simp only [map_sum, mul_sum]; exact sum_comm
  simp only [r, Triple.error, Test.batch]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have := inner_lay (K := G.K c) (S := x.Stands c t) (lay := G.lay x.T x.mode (fun i => (x.seen i).lay) c t) (N := (x.blocks c).prod)
    ((l (fun i => (x.seen i).lay) t).1.mono fun p w => stands_entry S p w) (fun p w => (l _ t).2 p (stands_entry S p w))
  rw [this, sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Option.elim, mul_zero, ite_self, zero_add, Test.Stands, Seen.row, map_add, mul_add, sum_add_distrib, sub_neg_eq_add]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [sum_filter]
  exact factors_sum h V S c t i
/-- With no fold the summed wire is the weighted sum of the covered rows. -/
theorem tested_plain {c : Rg} (f : ¬ x.Folds c) (w) : ∑ t, x.tested A h w c none t =
    ∑ i, ∑ y with x.covers i c y, G.weight c (w c) i y * G.emb c (∑ t, (x.seen i).row A h c y t) := by
  simp only [Test.tested, if_neg f, if_true, map_sum, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm)

section Values
variable {X : Setup} (V : X.Vals) (s : X.G.Seen) {x : X.G.Test}
/-- Rows on values are values. -/
theorem row_value (c : Rg) (y : Place X.Γ.σ c) : ∃ d, X.G.up c d = ∑ t, s.row X.A V.store c y t := by
  cases c
  · refine RingHom.mem_range.1 (sum_mem fun t _ => ?_)
    have w (z : Wire .two) : (V.store.hand s t).wire .two z ∈ (X.G.up .two).range := ⟨_, rfl⟩
    have o (z : Wire .two) : (s.only V.store .two y t).wire .two z ∈ (X.G.up .two).range := by
      simp only [Seen.only]
      split_ifs
      exacts [⟨_, rfl⟩, zero_mem _]
    refine add_mem ?_ (add_mem ?_ ?_)
    · split_ifs
      · refine sum_mem fun n _ => ?_
        cases y with
        | top => exact mul_mem (zero_mem _) (zero_mem _)
        | mark y =>
          simp only [Seen.pair, Seen.markPair]
          cases (mixed (s.got (.plain .short (.shift y))))[n]? with
          | none => exact mul_mem (zero_mem _) (zero_mem _)
          | some h => rw [Option.map_some, Option.getD_some]; dsimp only; exact mul_mem (w _) (sum_mem fun l _ => w _)
      · exact zero_mem _
    · cases y with
      | top => exact o _
      | mark y => exact add_mem (o _) (sum_mem fun l _ => o _)
    · split_ifs
      · exact sub_mem (sub_mem (zero_mem _) (zero_mem _)) ⟨_, rfl⟩
      · exact zero_mem _
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- Uniform weights hide a false row with chance at most 2 over the size of the check field. -/
theorem weights_rare {c : Rg} (n : ¬ V.Rows x c) :
    mean (unif (X.G.Wt c)) (fun w => ind (∑ i, ∑ y with x.covers i c y,
      X.G.weight c w i y * X.G.emb c (∑ t, (x.seen i).row X.A V.store c y t) = 0)) ≤ 2 / Fintype.card (X.G.K c) := by
  choose d hd using fun i => row_value V (x.seen i) c
  have := X.fits.engine.weights c (fun i y => if x.covers i c y then d i y else 0) fun e => n fun i y hy => by
    have := congrFun (congrFun e i) y
    rw [if_pos hy] at this
    rw [← hd, this]; exact map_zero _
  refine le_of_eq_of_le (congrArg _ (funext fun w => congrArg (fun t => ind (t = 0)) (sum_congr rfl fun i _ => ?_))) this
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [hd]
  · simp
theorem error_zero (S : Shaped x) {c : Rg} (n : c ≠ .long) : V.error x c 0 =
    ∑ i, ∑ y with x.covers i c y, X.G.weight c ((x.seen 0).wt c) i y * X.G.emb c (∑ t, (x.seen i).row X.A V.store c y t) :=
  batch_error X.A _ X.fits.engine S n
end Values
end ExactSeeds.Robust.Proof.Checks
