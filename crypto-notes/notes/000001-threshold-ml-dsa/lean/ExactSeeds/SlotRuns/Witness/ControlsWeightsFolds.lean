import ExactSeeds.SlotRuns.Witness.ControlsWeights
/-! # Control: weights that do not differ by slot, where the check folds

The first claim of a check that folds has a part in each slot, and its error is the weighted sum of all rows. If two errors cancel
under one weight, this error is zero. True replies at the levels keep it zero, so after true replies to Open all tested wires are zero. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Triple Nodes)
open SeedEngine.Points (Shares)
open SeedEngine.Proof.Check (error_next_true tested_eq_zero_iff)
open Proof.Checks (sum_bitPlace sum_shortPlace sum_joined inner_lay)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

variable (G) in
/-- The rules on nodes, on joined rows of Fetch and on levels. They leave out the rule on the chance that weights hide a row. -/
structure Folding : Prop where
  nodes : ∀ c, Nodes (G.node c)
  joined : ∀ w s h, G.weight .short w (.fetch s h) = G.left w s * G.right w s.1 h
  folds : ∀ one c, c ≠ .long → (∀ b ∈ G.blocks one c, 1 ≤ b ∧ b ≤ 8) ∧ (G.blocks one c).length ≤ G.deep ∧
    ∀ (L : G.Lay) t, Set.InjOn (G.lay one L c t) {p | L.1.Stands c t p} ∧ ∀ p, L.1.Stands c t p → G.lay one L c t p < (G.blocks one c).prod
theorem folding (V : G.Valid) (slow : Γ.fast = false) : Folding G :=
  ⟨V.nodes, V.joined slow, fun one c n => have h := V.folds slow one c n; ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩⟩

section Error
variable (F : Folding G) (A : Mat) (s : G.Seen) (u : G.Hands)
include F
/-- In each slot the products of the check sum to the weighted products of the rows. -/
theorem factors_sum (c : Rg) (t : G.Sl) : ∑ p with s.lay.1.Has c p t, (s.factors u t c p).1 * (s.factors u t c p).2 =
    ∑ x, G.weight c (s.wt c) x * G.emb c (s.crossAt u false c x t) := by
  rw [sum_filter]
  cases c
  · rw [sum_bitPlace, Fintype.sum_prod_type]
    simp only [Seen.crossAt, Seen.cross, ite_self, map_zero, mul_zero, sum_const_zero, zero_add]
    refine sum_congr rfl fun x _ => ?_
    by_cases e : s.lay.1.table x.1 x.2 = t
    · simp only [Layout.Has, Seen.home, e, if_true, Seen.factors, Engine.emb, map_sum, map_mul, mul_sum, mul_assoc]
    · simp only [Layout.Has, Seen.home, e, if_false, sum_const_zero, map_zero, mul_zero]
  · rw [sum_shortPlace, Fintype.sum_sum_type]
    congr 1
    · simp only [Fintype.sum_sigma]
      refine sum_congr rfl fun P _ => ?_
      have := sum_joined (fun j : Fin (Γ.σ.count P) => if s.lay.1.short P j = t then G.left (s.wt .short) ⟨P, j⟩ else 0)
        (G.right (s.wt .short) P) (fun j (i : Fin P.width) => G.embP ((u t).wire .short (.b (s.owner P) P j i)))
        fun h (i : Fin P.width) => G.embP (s.shifts (u t) P h i)
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (this.trans (sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_))
      · split_ifs with e
        · simp only [Seen.factors, sum_filter, ite_mul, zero_mul]
        · rw [sum_eq_zero fun j _ => by rw [if_neg fun r => e ⟨j, r⟩, zero_mul], zero_mul]
      · by_cases e : s.lay.1.short P j = t
        · simp only [Seen.crossAt, Seen.home, e, if_true, Seen.cross, Seen.inner, Engine.emb, F.joined, map_sum, map_mul, sum_range]
        · simp only [Seen.crossAt, Seen.home, e, if_false, map_zero, mul_zero, zero_mul]
    · rw [Fintype.sum_sigma]
      refine sum_congr rfl fun x _ => ?_
      by_cases e : s.lay.1.short x.1 x.2 = t
      · simp only [Layout.Has, Seen.crossAt, Seen.home, e, if_true, Seen.factors, Seen.cross, Engine.emb, map_sum, map_mul, mul_sum,
          mul_assoc, Bool.false_eq_true, if_false]
      · simp only [Layout.Has, Seen.crossAt, Seen.home, e, if_false, sum_const_zero, map_zero, mul_zero]
  · simp [Seen.crossAt, Seen.cross]
/-- The error of the first claim is the weighted sum of all rows, each summed over the slots. -/
theorem batch_error (one : Bool) (n : c ≠ .long) :
    (s.batch A u one c).error (G.blocks one c).prod = ∑ x, G.weight c (s.wt c) x * G.emb c (∑ t, s.row A u c x t) := by
  obtain ⟨-, -, l⟩ := F.folds one c n
  simp only [Triple.error, Seen.batch, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have := factors_sum F s u c t
  rw [sum_filter] at this
  rw [inner_lay (l s.lay t).1 (l s.lay t).2, sum_filter, Fintype.sum_option]
  simp only [Option.elim, mul_zero, ite_self, zero_add, Layout.Stands, Seen.row, map_add, mul_add, sum_add_distrib, sub_neg_eq_add]
  exact congrArg (· + _) this
end Error

/-! ## Degrees -/

section Degrees
variable {y : Option G.H → G.Hands} (l : ∀ n, Laid n fun o => y o n) (A : Mat) (s : G.Seen)
include l
theorem lies_factors (n : G.Sl) : ∀ c p, (LiesK c n Γ.f fun o => (s.factors (y o) n c p).1) ∧ LiesK c n Γ.f fun o => (s.factors (y o) n c p).2
  | .two, (x, i) => ⟨(lies_emb ((l n).markPair s x i).1).const_mul _, lies_emb ((l n).markPair s x i).2⟩
  | .short, .inl ⟨Q, i⟩ => by
    simp only [LiesK, Lies, Seen.factors]
    exact ⟨Shares.sum _ fun j _ => (lies_emb ((l n).wire .short (.b (s.owner Q) Q j.val i))).const_mul _,
      Shares.sum _ fun h _ => (lies_emb ((l n).shifts s Q h i)).const_mul _⟩
  | .short, .inr ⟨x, h⟩ => ⟨(lies_emb ((l n).wire .short _)).const_mul _, lies_emb ((l n).fetched s x h)⟩
/-- All entries of the claim have degree `f` in their slot, after each level. -/
theorem lies_folded (one : Bool) (c : Rg) (m : ℕ) (n : G.Sl) : (∀ i, LiesK c n Γ.f fun o => (s.folded A (y o) one c m).X n i) ∧
    (∀ i, LiesK c n Γ.f fun o => (s.folded A (y o) one c m).Y n i) ∧ LiesK c n Γ.f fun o => (s.folded A (y o) one c m).Z n := by
  induction m with
  | zero =>
    refine ⟨fun i => Shares.sum _ fun p _ => ?_, fun i => Shares.sum _ fun p _ => ?_,
      (Shares.sum _ fun x _ => (lies_emb (lies_less (l n) A s c x _)).const_mul _).neg⟩ <;> cases p
    exacts [(l n).mask (.opened c n), (lies_factors l s n c _).1, .zero .., (lies_factors l s n c _).2]
  | succ m ih =>
    simp only [LiesK, Lies, Seen.folded, Triple.next, SeedEngine.fold]
    refine ⟨fun i => Shares.sum _ fun _ _ => (ih.1 _).const_mul _, fun i => Shares.sum _ fun _ _ => (ih.2.1 _).const_mul _,
      (ih.2.2.const_mul _).add ?_⟩
    have w (i) : LiesK c G.base Γ.f fun o => s.levelWire (y o) c m i := by
      simp only [LiesK, Lies, Seen.levelWire]
      split_ifs
      exacts [((l _).mask (.level c _ _)).add_const _, .zero ..]
    by_cases e : n = G.base
    · simp only [if_pos e]
      subst e
      exact (Shares.sum _ fun i _ => (w i).const_mul _).sub ((Shares.sum _ fun i _ => w i).const_mul _)
    · simp only [if_neg e]; exact .zero ..
end Degrees

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {a : ℕ} {s : G.Seen} {one : Bool}
/-- The tested wires of a check that folds have degree `f`. -/
theorem lies_tested_folds {k} (h : Folds Γ k c) (i n) : LiesK c n Γ.f (testedAt A d t u k a c i n) := by
  have l := lies_folded (laid d t (u.seen a).tag) A (u.seen a) u.one c (G.blocks u.one c).length n
  simp only [LiesK, Lies, testedAt, Seen.tested, if_pos h]
  cases i
  exacts [((l.2.1 0).const_mul _).sub l.2.2, ((l.1 0).sub_const _).ite _ (.zero ..)]
variable (A d t s one c) in
/-- The replies at the levels and at Open are the true ones on the view. -/
structure Answers : Prop where
  level : ∀ (i : Fin G.deep) (m : Fin 14), m.val + 2 < 2 * (G.blocks one c).getD i 0 →
    s.got (.level c i m) = ∑ n, s.term A (d.hand t s.tag none) one (.level c i m) n
  opened : ∀ n, s.got (.opened c n) = ∑ n', s.term A (d.hand t s.tag none) one (.opened c n) n'
/-- True replies at the levels keep an error of zero. -/
theorem folded_error (F : Folding G) (n : c ≠ .long) (h : Answers c A d t s one)
    (z : (s.batch A (d.hand t s.tag none) one c).error (G.blocks one c).prod = 0) (m : ℕ) (hm : m ≤ (G.blocks one c).length) :
    (s.folded A (d.hand t s.tag none) one c m).error ((G.blocks one c).drop m).prod = 0 := by
  induction m with
  | zero => exact z
  | succ m ih =>
    have b := (F.folds one c n).1 _ (List.getElem_mem (show m < _ from hm))
    have deep : m < G.deep := lt_of_lt_of_le hm (F.folds one c n).2.1
    rw [← List.getD_eq_getElem _ 0] at b
    have ih := ih (by omega)
    rw [List.drop_eq_getElem_cons (show m < _ from hm), List.prod_cons, ← List.getD_eq_getElem _ 0] at ih
    rw [Seen.folded, error_next_true (F.nodes c) b.1 b.2 _ _ _ fun i hi => ?_, ih, mul_zero]
    have hi := mem_Ico.1 hi
    rw [Seen.levelWire, dif_pos ⟨deep, by omega⟩, h.level ⟨m, deep⟩ ⟨i - 1, by omega⟩ (by dsimp only; omega)]
    simp only [Seen.term, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, Dealt.hand_none, add_sub_cancel, Nat.sub_add_cancel hi.1]
/-- Check 1 covers all rows on bits and modulo `p`. -/
theorem covers_all (n : c ≠ .long) (short : Bool) (x : Place Γ.σ c) : Covers short .first c x := by
  cases c
  exacts [trivial, trivial, absurd rfl n]
/-- The error of the first claim is the weighted sum of the errors of the rows. -/
theorem Rows.error (F : Folding G) (n : c ≠ .long) {short e} (h : Rows A d t s short .first c e) :
    (s.batch A (d.hand t s.tag none) one c).error (G.blocks one c).prod = weighed c (s.wt c) e :=
  (batch_error F A s _ one n).trans (sum_congr rfl fun x _ => congrArg (_ * G.emb c ·) (h.under x (covers_all n short x)))
/-- **Control.** Let check 1 fold, with more than `2f` parties online. Let two rows have the values `δ` and `-δ` and one weight, in any slots,
let all other rows be zero, and let the replies at the levels and at Open be true. Then all tested wires are zero, and the honest sums pass at
each online party. -/
theorem one_weight_folds (F : Folding G) (slow : Γ.fast = false) (q : u.check t₀ = some (.first, a)) (l : 2 * Γ.f < #u.req.O)
    {x x' : Place Γ.σ c} {δ : c.V} (same : G.weight c ((u.seen a).wt c) x = G.weight c ((u.seen a).wt c) x')
    (h : ∀ c' ≠ .long, Rows A d t (u.seen a) false .first c' (twinAt x x' δ c') ∧ Answers c' A d t (u.seen a) u.one) {v} (hv : v ∈ u.req.O) :
    (∀ c' ≠ .long, ∀ i, ∑ n, testedAt A d t u .first a c' i n none = 0) ∧ Passes A t₀ d t u v (heardBy A t₀ d t u v) := by
  have z (c') (n : c' ≠ .long) : ∀ i, ∑ n, testedAt A d t u .first a c' i n none = 0 := by
    have e := folded_error F n (h c' n).2 (((h c' n).1.error F n).trans (twinAt_cancels same δ c')) _ le_rfl
    rw [List.drop_length] at e
    simp only [testedAt, Seen.tested, if_pos (show Folds Γ .first c' from ⟨slow, rfl, n⟩)]
    refine (tested_eq_zero_iff _ _).2 ⟨e, fun m => ((h c' n).2.opened m).trans ?_⟩
    simp only [Seen.term, sum_ite_eq', mem_univ, if_true]
  refine ⟨z, passes_of_zero q (fun _ => Γ.f) (fun c' w => ?_) hv⟩
  have n : c' ≠ .long := by
    rintro rfl
    obtain ⟨k, a', e, x, hx⟩ := w
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans e))
    cases x <;> exact hx
  exact ⟨by omega, lies_tested_folds ⟨slow, rfl, n⟩, z c' n⟩
/-- **Contrast.** Under the rule, rows that are not all zero leave the first claim with an error of zero with chance at most `2/k`. -/
theorem own_weights_folds (V : G.Valid) (slow : Γ.fast = false) (n : c ≠ .long) {e} (h : Rows A d t s false .first c e) (ne : e ≠ 0) :
    mean (unif (G.Wt c)) (fun z => ind ((Seen.batch A { s with wt := update s.wt c z } (d.hand t s.tag none) one c).error
      (G.blocks one c).prod = 0)) ≤ 2 / Fintype.card (G.K c) := by
  have e' (z) := Rows.error (s := { s with wt := update s.wt c z }) (one := one) (folding V slow) n ⟨h.under, h.off⟩
  simp only [update_self] at e'
  simp only [e']
  exact V.weights _ _ c e ne h.off

/-! ## Such views exist -/

section Exists
variable (s) (l l' : (c : Rg) → Fin G.deep → Fin 14 → G.K c) (o o' : (c : Rg) → G.Sl → G.K c) (A) (y : G.Hands) (one)
/-- The view with the replies `l` at the levels and `o` at Open. -/
def refolded : G.Seen := { s with got := fun | .plain c x => s.got (.plain c x) | .level c i m => l c i m | .opened c n => o c n }
theorem refolded_factors (n : G.Sl) : ∀ c p, (refolded s l o).factors y n c p = s.factors y n c p
  | .two, _ | .short, .inl _ | .short, .inr _ => rfl
theorem refolded_less (n : G.Sl) (c x e) : (refolded s l o).less A y c x e n = s.less A y c x e n := by
  cases c <;> cases x <;> rfl
theorem refolded_row (n : G.Sl) (c x) : (refolded s l o).row A y c x n = s.row A y c x n := by
  rw [Seen.row, Seen.rest, refolded_less]
  cases c <;> cases x <;> rfl
/-- The claim after `m` levels reads the replies at these levels only. -/
theorem refolded_folded (m : ℕ) (h : ∀ i : Fin G.deep, i.val < m → l c i = l' c i) :
    (refolded s l o).folded A y one c m = (refolded s l' o').folded A y one c m := by
  induction m with
  | zero => simp only [Seen.folded, Seen.batch, Seen.rest, refolded_factors, refolded_less]; rfl
  | succ m ih =>
    rw [Seen.folded, Seen.folded, ih fun i hi => h i (by omega)]
    congr 1
    funext i
    simp only [Seen.levelWire]
    split_ifs with k
    exacts [congrArg _ (congrFun (h ⟨m, k.1⟩ (by simp)) _), rfl]
/-- **True replies at the levels and at Open occur** on each view, with the same rows. -/
theorem answers_exist (d : Dealt G) (t : G.Streams) : ∃ l o, ∀ c, Answers c A d t (refolded s l o) one := by
  let F (l : (c : Rg) → Fin G.deep → Fin 14 → G.K c) (c i m) : G.K c :=
    ∑ n, (refolded s l 0).term A (d.hand t s.tag none) one (.level c i m) n
  have step (l l' o c) (i : Fin G.deep) (h : ∀ j : Fin G.deep, j.val < i → l c j = l' c j) (m) :
      F l c i m = ∑ n, (refolded s l' o).term A (d.hand t s.tag none) one (.level c i m) n := by
    simp only [F, Seen.term, refolded_folded A s one l l' 0 o _ i h]
  have fix (k : ℕ) (c) (i : Fin G.deep) (h : i.val < k) : F^[k] 0 c i = F^[k + 1] 0 c i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply' F (k + 1)]
      exact funext (step _ _ 0 c i fun j hj => ih j (by omega))
  refine ⟨F^[G.deep] 0, fun c n => ∑ n', (refolded s (F^[G.deep] 0) 0).term A (d.hand t s.tag none) one (.opened c n) n', fun c =>
    ⟨fun i m _ => ?_, fun n => ?_⟩⟩
  · refine (congrFun (fix _ c i i.2) m).trans ?_
    rw [iterate_succ_apply']
    exact step _ _ _ c i (fun _ _ => rfl) m
  · refine sum_congr rfl fun n' _ => ?_
    simp only [Seen.term]
    rw [refolded_folded A s one _ _ 0 _ _ _ fun _ _ => rfl]
    rfl
end Exists
/-- A run with folds in which no test slot is marked sends the Verdict of check 1 after Open. -/
theorem first_exists (slow : Γ.fast = false) (t₀ : Vec 6 Fq) (u : G.Sight) (one : u.req.attempts.length = 1) (gate : u.req.gates ≠ []) (w s s') :
    Sight.check t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick] } = some (.first, 0) := by
  have m : unmarked u.req [0, 0] = [0] := by simp [unmarked, one]
  have e : Sight.step t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick] } = .verdict .first 0 0 := by
    simp only [Sight.step, step, m, Profile.short, slow, Bool.false_and]
    exact (if_neg (by simpa using gate)).trans rfl
  simp only [Sight.check, e]
end ExactSeeds.SlotRuns.Witness
