import ExactSeeds.Robust.Witness.PointsWeightsAudit
import ExactSeeds.Robust.Proof.CheckLevels
/-! # Controls: the weights of a joined audit that folds

Among `3f` or fewer online parties an audit folds. The error of its first claim is the weighted sum of all covered rows. If false replies cancel
under the weights, this error is zero. True replies at the levels keep it zero, so after true replies to Open all tested wires are zero. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Triple Nodes)
open SeedEngine.Proof.Check (error_next_true tested_eq_zero_iff)
open Shares (Rg Seat Place Product Wire)
open Shares.Proof.Checks (sum_bitPlace sum_shortPlace sum_joined)
open SlotRuns.Proof.Checks (inner_lay)
open Proof.Checks (stands_entry crossAt)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

variable (G) in
/-- The rules on nodes, on joined rows of Fetch and on levels. They leave out the rule on the chance that weights hide a row. -/
structure Folding : Prop where
  nodes : ∀ c, Nodes (G.node c)
  joined : ∀ w i s h, G.weight .short w i (.fetch s h) = G.left w i s * G.right w i s.1 h
  folds : ∀ T mode c, c ≠ .long → (∀ b ∈ G.blocks T mode c, 1 ≤ b ∧ b ≤ 8) ∧ (G.blocks T mode c).length ≤ G.deep ∧
    ∀ (L : Fin 5 → G.Lay) t, Set.InjOn (G.lay T mode (L ·) c t) {p | G.Entry mode (L ·) c t p} ∧
      ∀ p, G.Entry mode (L ·) c t p → G.lay T mode (L ·) c t p < (G.blocks T mode c).prod
theorem folding (V : G.Valid) : Folding G := ⟨V.nodes, V.joined, fun T mode c n => have h := V.folds T mode c n; ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩⟩
theorem oneWeight_folding (V : G.Valid) : Folding (oneWeight G) :=
  ⟨V.nodes, fun w _ => V.joined w 0, fun T mode c n => by cases c <;> exact (folding V).folds T mode _ n⟩

section Error
variable (F : Folding G) (A : Mat) {x : G.Test} (S : Checks.Shaped x) (h : G.Store)
include F S
/-- In each slot the products of the test on one attempt sum to the weighted products of its covered rows. -/
theorem factors_sum (c : Rg) (t : G.Sl) (i : Fin 5) :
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
        · simp only [crossAt, Seen.home, e, if_true, Seen.cross, Seen.count, Seen.pair, Engine.emb, F.joined, map_sum, map_mul, sum_range]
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
/-- The error of the first claim is the weighted sum of all covered rows, each summed over the slots. -/
theorem batch_error (n : c ≠ .long) : (x.batch A h c).error (x.blocks c).prod =
    ∑ i, ∑ y with x.covers i c y, G.weight c ((x.seen 0).wt c) i y * G.emb c (∑ t, (x.seen i).row A h c y t) := by
  obtain ⟨-, -, l⟩ := F.folds x.T x.mode c n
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
  exact factors_sum F S h c t i
end Error

variable {A : Mat} {d : Dealt G} {t : G.Streams} {u : G.Sight} {x : G.Test} {e : Errors Γ c}
variable (A d t x c) in
/-- The true reply at a place of a level. -/
def levelValue (i : Fin G.deep) (m : Fin 14) : G.K c :=
  ∑ s, (x.folded A (d.flat t) c i).part (G.node c) ((x.blocks c).getD i 0) ((x.blocks c).drop (i + 1)).prod (G.node c (m + 1)) s -
    (d.flat t).mask (x.seen 0).tag (.level x.au c i m) 0
/-- It is the sum of the messages of more than `2f` online parties in the round of this level. -/
theorem heard_level {t₀ : Vec 6 Fq} {i m} (q : u.Sends t₀ (.level i m : G.Elem c)) (l : 2 * Γ.f < #u.O) :
    heard A t₀ d t u (.level i m : G.Elem c) = levelValue c A d t (u.folding t₀) i m := by
  simp only [heard, speech_eq q, sum_add_distrib]
  rw [sum_cover fun _ h => (by cases h), add_zero]
  refine (sum_sub_distrib ..).trans (congrArg₂ (· - ·) (sum_comm.trans (sum_congr rfl fun s _ => ?_)) ?_)
  · exact (SeedEngine.Points.Shares.sum _ fun k _ => ((d.spread t).atNode A (u.folding t₀) c i m s k).1.mul_two
      ((d.spread t).atNode A (u.folding t₀) c i m s k).2).interpolate (Set.subset_univ _) l
  · exact ((d.spread t).mask _ (.level _ c i m) 0).interpolate (Set.subset_univ _) (lt_of_le_of_lt (by omega) l)
variable (A d t x c) in
/-- The replies at the levels and at Open are the true ones on the view. -/
structure Answers : Prop where
  level : ∀ i m, (x.seen 0).got (.level x.au c i m) = levelValue c A d t x i m
  opened : ∀ n, (x.seen 0).got (.opened x.au c n) = (x.folded A (d.flat t) c (x.blocks c).length).X n 0
/-- True replies at the levels keep an error of zero. -/
theorem folded_error (F : Folding G) (n : c ≠ .long) (h : Answers c A d t x) (z : (x.batch A (d.flat t) c).error (x.blocks c).prod = 0)
    (m : ℕ) (hm : m ≤ (x.blocks c).length) : (x.folded A (d.flat t) c m).error ((x.blocks c).drop m).prod = 0 := by
  induction m with
  | zero => exact z
  | succ m ih =>
    have b := (F.folds x.T x.mode c n).1 _ (List.getElem_mem (show m < (x.blocks c).length from hm))
    have deep : m < G.deep := lt_of_lt_of_le hm (F.folds x.T x.mode c n).2.1
    rw [← List.getD_eq_getElem _ 0] at b
    have ih := ih (by omega)
    rw [List.drop_eq_getElem_cons (show m < _ from hm), List.prod_cons, ← List.getD_eq_getElem _ 0] at ih
    rw [Test.folded, error_next_true (F.nodes c) b.1 b.2 _ _ _ fun i hi => ?_, ih, mul_zero]
    have hi := mem_Ico.1 hi
    rw [Test.levelWire, dif_pos ⟨deep, by omega⟩, h.level ⟨m, deep⟩ ⟨i - 1, by omega⟩]
    simp only [levelValue, add_sub_cancel, Nat.sub_add_cancel hi.1]
/-- If the errors cancel under the weights and the replies at the levels and at Open are true, a test that folds passes among more than `2f`. -/
theorem cancel_folds (F : Folding G) (S : Checks.Shaped x) (f : x.Folds c) (l : 2 * Γ.f < #u.O) (h : Rows A d t x c e)
    (z : weighed c ((x.seen 0).wt c) e = 0) (a : Answers c A d t x) : Passes A d t u x c := by
  refine passes_of_zero (k := Γ.f) (by omega) (fun i s => (d.spread t).tested_low A x _ (.inl f) i s) ?_
  have r := folded_error F f.2.1 a (((batch_error F A S _ f.2.1).trans (h.sum _)).trans z) _ le_rfl
  rw [List.drop_length] at r
  simp only [Test.tested, if_pos f]
  exact (tested_eq_zero_iff _ _).2 ⟨r, a.opened⟩
/-- **Control: one weight for two attempts, with folds.** Let the rules on nodes, joined rows and levels hold, and let a test of a view fold in a
ring, among more than `2f` online parties. Let one place have one weight on two attempts, let its rows there have the values `δ` and `-δ`, let all
other rows of the ring under the test be zero, and let the replies at its levels and at Open be true. Then the tested wires of the ring are
zero and its entries add up to zero. -/
theorem one_weight_folds (F : Folding G) {k a} (f : (u.test k a).Folds c) (l : 2 * Γ.f < #u.O) {i i' : Fin 5} {y : Place Γ.σ c} {δ : c.V}
    (same : G.weight c (((u.test k a).seen 0).wt c) i y = G.weight c (((u.test k a).seen 0).wt c) i' y)
    (h : Rows A d t (u.test k a) c (twin i i' y δ)) (r : Answers c A d t (u.test k a)) : Passes A d t u (u.test k a) c :=
  cancel_folds F (shaped_test ..) f l h (twin_cancels same δ) r
/-- **Control: weights known before the replies, with folds.** Let the engine meet all rules, and let errors on a set `D` of rows take more values
than the check field has elements. For all weights `w` there are errors on `D`, not all zero, with this effect on each test that folds under `w`
among more than `2f` online parties. If the rows have these values and the replies at the levels and at Open are true, the tested wires of the
ring are zero and its entries add up to zero. -/
theorem known_weights_fold (V : G.Valid) (w : G.Wt c) (D : Finset (Fin 5 × Place Γ.σ c)) (many : Fintype.card (G.K c) < c.size ^ #D) :
    ∃ e : Errors Γ c, e ≠ 0 ∧ (∀ i y, (i, y) ∉ D → e i y = 0) ∧ ∀ A (d : Dealt G) t (u : G.Sight) k a, (u.test k a).Folds c →
      2 * Γ.f < #u.O → ((u.test k a).seen 0).wt c = w → Rows A d t (u.test k a) c e → Answers c A d t (u.test k a) →
        Passes A d t u (u.test k a) c :=
  let ⟨e, ne, off, z⟩ := cancels_exist w D many
  ⟨e, ne, off, fun _ _ _ _ _ _ f l k h r => cancel_folds (folding V) (shaped_test ..) f l h (k ▸ z) r⟩
/-- The test with the weights `w` in one ring. -/
def reweighed (x : G.Test) (w : G.Wt c) : G.Test := { x with seen := fun i => { x.seen i with wt := update (x.seen i).wt c w } }
/-- **Contrast.** Under the rules, rows on bits or modulo `p` that are fixed first and are not all zero leave the first claim of a test of a view
with an error of zero with chance at most `2/k` over the weights. -/
theorem own_weights_fold (V : G.Valid) (n : c ≠ .long) {k a} (h : Rows A d t (u.test k a) c e) (ne : e ≠ 0) :
    mean (unif (G.Wt c)) (fun w => ind (((reweighed (u.test k a) w).batch A (d.flat t) c).error ((u.test k a).blocks c).prod = 0)) ≤
      2 / Fintype.card (G.K c) := by
  have S := shaped_test u k a
  have r (w : G.Wt c) : Rows A d t (reweighed (u.test k a) w) c e :=
    ⟨fun i y q => (sum_congr rfl fun _ _ => row_weights ..).trans (h.under i y q), h.off⟩
  have z (w : G.Wt c) := (batch_error (x := reweighed (u.test k a) w) (folding V) A ⟨S.one, S.even⟩ (d.flat t) n).trans ((r w).sum _)
  simp only [reweighed, update_self] at z
  exact le_of_eq_of_le (congrArg _ (funext fun w => congrArg (fun v => ind (v = 0)) (z w))) (V.weights c e ne)
end ExactSeeds.Robust.Witness.Controls
