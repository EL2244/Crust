import ExactSeeds.Robust.Witness.PointsOpen
/-! # Two openings under one mask tell values apart

The relation that two openings under one `x₀` give reads the left factors of both tests. If two lists of values agree on the factors of the
first test and differ in one of the second, the relation differs too, but for a small chance over the coins of the levels. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof Open
open SeedEngine (Meets)
open Shares (Rg Seat Place Product Wire)
open Shares.Witness.Open (coins folds_rare)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {t₀ : Vec 6 Fq} {u u' : G.Sight} {c : Rg} {n : G.Sl} {d d' : Dealt G} {p : Fin 5 × Product Γ.σ c}

/-- The view with the coins `z` at the levels of one ring. -/
def withCoins (u : G.Sight) (c : Rg) (z : ℕ → G.K c) : G.Sight :=
  { u with seen := fun a => { u.seen a with z := update (u.seen a).z c z } }
theorem folding_coins (z : ℕ → G.K c) : (withCoins u c z).folding t₀ =
    { u.folding t₀ with seen := fun i => { (u.folding t₀).seen i with z := update ((u.folding t₀).seen i).z c z } } := by
  obtain ⟨_ | _, _⟩ := u <;> rfl
theorem sends_coins (q : u.Sends t₀ (.opened n : G.Elem c)) (z : ℕ → G.K c) : (withCoins u c z).Sends t₀ (.opened n : G.Elem c) := by
  obtain ⟨a, h⟩ := q
  refine ⟨a, rfl, h.2.1, ?_⟩
  rw [folding_coins]
  refine ⟨h.2.2.1, ?_⟩
  obtain ⟨i, y, k⟩ := h.2.2.2
  exact ⟨i, y, k⟩
theorem label_coins (z : ℕ → G.K c) : maskLabel t₀ (withCoins u c z) n = maskLabel t₀ u n := by
  rw [maskLabel, folding_coins]; rfl
theorem leftSum_coins (d : Dealt G) (z : ℕ → G.K c) : leftSum t₀ d (withCoins u c z) c n = lefts (u.folding t₀) c n d.values z := by
  rw [leftSum, folding_coins]
  simp only [update_self]
  refine sum_congr rfl fun p _ => congrArg _ ?_
  obtain ⟨i, p⟩ := p
  cases c
  · rfl
  · rcases p with p | p <;> rfl
  · exact p.elim

variable (t₀ u u' c n d d' p) in
/-- Two views of more than `f` online parties open one slot. No coin of the first meets a node. Two lists of values have the same left factors
in the first test, and differ in the left factor of the product `p` of the second. -/
structure TwoOpenings : Prop where
  sends : u.Sends t₀ (.opened n : G.Elem c) ∧ u'.Sends t₀ (.opened n : G.Elem c)
  online : Γ.f < #u.O ∧ Γ.f < #u'.O
  clear : Clear t₀ u c
  same : ∀ y : Fin 5 × Product Γ.σ c, (u.folding t₀).Has y.1 c y.2 n → left (u.folding t₀) c n d.values y = left (u.folding t₀) c n d'.values y
  has : (u'.folding t₀).Has p.1 c p.2 n
  ne : left (u'.folding t₀) c n d.values p ≠ left (u'.folding t₀) c n d'.values p
variable (t₀ u' c) in
/-- The number of levels of the second test. -/
abbrev rounds : ℕ := ((u'.folding t₀).blocks c).length

variable (V : G.Valid) (h : TwoOpenings t₀ u u' c n d d' p)
include V h
/-- The relation is the same on both lists of values with chance at most `7/k` for each level. -/
theorem relation_apart : mean (unif (Fin (rounds t₀ u' c) → G.K c)) (fun z => ind (relation t₀ d u (withCoins u' c (coins z)) c n =
    relation t₀ d' u (withCoins u' c (coins z)) c n)) ≤ rounds t₀ u' c * (7 / Fintype.card (G.K c)) := by
  let x := u'.folding t₀
  let g : Option (Fin 5 × Product Γ.σ c) → G.K c := fun p => p.elim 0 fun p => left x c n d.values p - left x c n d'.values p
  obtain ⟨hc, b⟩ := opens h.sends.2
  have S : Checks.Shaped x := shaped_test ..
  refine le_trans (mean_mono _ fun z _ => ind_mono fun e => ?_) (folds_rare (V.nodes c) _
    (fun b k => ((V.folds x.T x.mode c hc).2.1 b k).2) (spread x c n g) (spot_lt V S hc (p := some p) h.has)
    (by rw [spread_spot V S hc g (p := some p) h.has]; exact sub_ne_zero.2 h.ne))
  have s : leftSum t₀ d u c n = leftSum t₀ d' u c n := sum_congr rfl fun y k => by rw [h.same y (mem_filter.1 k).2]
  rw [relation, relation, s, sub_right_inj, mul_right_inj' (maskWeight_ne V h.sends.1 h.clear), leftSum_coins, leftSum_coins, ← sub_eq_zero,
    lefts, lefts, ← sum_sub_distrib] at e
  refine (folds_spread V S hc b _ _).trans (Eq.trans ?_ e)
  simp only [g, Option.elim, mul_zero, zero_add, mul_sub]
  rfl
/-- **Control: a second audit shows values.** Let the two views open under one label of `x₀`. Over uniform coins at the levels of the second, the
sums of the messages give the same combination on both lists of values with chance at most `7/k` for each level, whatever the streams are
under each list. -/
theorem audited_twice_shows (A : Mat) (t t' : G.Streams) (e : maskLabel t₀ u n = maskLabel t₀ u' n) :
    mean (unif (Fin (rounds t₀ u' c) → G.K c)) (fun z => ind (combined A t₀ d t u (withCoins u' c (coins z)) c n =
      combined A t₀ d' t' u (withCoins u' c (coins z)) c n)) ≤ rounds t₀ u' c * (7 / Fintype.card (G.K c)) := by
  have one (d : Dealt G) (t z) := audited_twice V A (u' := withCoins u' c z) d t h.sends.1 h.online.1 h.online.2 (sends_coins h.sends.2 z)
    (e.trans (label_coins z).symm)
  simp only [one]
  exact relation_apart V h
/-- **Control: an audit on the masks of check 1 shows values.** Let the tests of the two views have one first attempt, and let each place of
Open read the mask of check 1. Then the same bound holds. -/
theorem check_masks_show (A : Mat) (t t' : G.Streams) (e : (maskLabel t₀ u n).1 = (maskLabel t₀ u' n).1) :
    mean (unif (Fin (rounds t₀ u' c) → G.K c)) (fun z => ind (combined A t₀ d (checkMasks t) u (withCoins u' c (coins z)) c n =
      combined A t₀ d' (checkMasks t') u (withCoins u' c (coins z)) c n)) ≤ rounds t₀ u' c * (7 / Fintype.card (G.K c)) := by
  have one (d : Dealt G) (t z) := audit_on_check_masks V A (u' := withCoins u' c z) d t h.sends.1 h.online.1 h.online.2
    (sends_coins h.sends.2 z) (e.trans (congrArg Prod.fst (label_coins z)).symm)
  simp only [one]
  exact relation_apart V h
end ExactSeeds.Robust.Witness.Controls
