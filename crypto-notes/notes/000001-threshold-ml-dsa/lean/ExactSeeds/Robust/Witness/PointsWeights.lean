import ExactSeeds.Robust.Witness.PointsOpen
/-! # Controls: the weights of a joined audit

An audit adds the rows of up to five attempts under weights that come from its name, which holds the last digests of their runs. False
replies cancel in this sum if two attempts take one weight, or if the coordinator knows the weights before it gives its replies. The tested
wires are then zero, and the entries of the tally add up to zero. This file treats tests that do not fold. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (mixed)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

variable (Γ) in
/-- An error for each row of five attempts in one ring. -/
abbrev Errors (c : Rg) := Fin 5 → Place Γ.σ c → c.V
/-- The weighted sum of errors. -/
def weighed (c : Rg) (w : G.Wt c) (e : Errors Γ c) : G.K c := ∑ i, ∑ x, G.weight c w i x * G.emb c (G.up c (e i x))
theorem weighed_sub (w : G.Wt c) (e e' : Errors Γ c) : weighed c w (e - e') = weighed c w e - weighed c w e' := by
  simp only [weighed, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
theorem weighed_zero (w : G.Wt c) : weighed c w 0 = 0 := by simp [weighed]
theorem weighed_single (w : G.Wt c) (i : Fin 5) (x : Place Γ.σ c) (δ : c.V) :
    weighed c w (Pi.single i (Pi.single x δ)) = G.weight c w i x * G.emb c (G.up c δ) := by
  rw [weighed, sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by simp [Pi.single_eq_of_ne ne], Pi.single_eq_same,
    sum_eq_single_of_mem x (mem_univ _) fun z _ ne => by rw [Pi.single_eq_of_ne ne, map_zero, map_zero, mul_zero], Pi.single_eq_same]
/-- The errors `δ` at the place `x` of attempt `i` and `-δ` at the same place of attempt `i'`. -/
def twin (i i' : Fin 5) (x : Place Γ.σ c) (δ : c.V) : Errors Γ c := Pi.single i (Pi.single x δ) - Pi.single i' (Pi.single x δ)
theorem twin_at {i i' : Fin 5} (ne : i ≠ i') (x : Place Γ.σ c) (δ : c.V) : twin i i' x δ i x = δ ∧ twin i i' x δ i' x = -δ := by
  simp [twin, Pi.single_eq_of_ne ne, Pi.single_eq_of_ne ne.symm]
theorem twin_cancels {w : G.Wt c} {i i' : Fin 5} {x : Place Γ.σ c} (h : G.weight c w i x = G.weight c w i' x) (δ : c.V) :
    weighed c w (twin i i' x δ) = 0 := by rw [twin, weighed_sub, weighed_single, weighed_single, h, sub_self]
/-- If no weighted sum of `e` differs from zero, and the check field has more than two elements, the rule on weights fails. -/
theorem invalid_of_cancels {e : Errors Γ c} (ne : e ≠ 0) (h : ∀ w : G.Wt c, weighed c w e = 0) (big : 2 < Fintype.card (G.K c)) :
    ¬ G.Valid := fun V => by
  have := V.weights c e ne
  change mean _ (fun w => ind (weighed c w e = 0)) ≤ _ at this
  rw [funext fun w => ind_pos (h w), mean_const, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul] at this
  exact absurd (by exact_mod_cast this) big.not_ge
/-- **Contrast.** If two attempts have one weight at a place for all coins, and the check field has more than two elements, the engine breaks
the rule on weights. -/
theorem one_weight_invalid {i i' : Fin 5} (ne : i ≠ i') {x : Place Γ.σ c} (same : ∀ w, G.weight c w i x = G.weight c w i' x)
    (big : 2 < Fintype.card (G.K c)) : ¬ G.Valid :=
  invalid_of_cancels (e := twin i i' x 1) (fun z => (show (1 : c.V) ≠ 0 by cases c <;> decide) ((twin_at ne x 1).1.symm.trans (by rw [z]; rfl)))
    (fun w => twin_cancels (same w) 1) big
/-- For known weights, errors on a set of rows cancel if they can take more values than the check field has elements. -/
theorem cancels_exist (w : G.Wt c) (D : Finset (Fin 5 × Place Γ.σ c)) (many : Fintype.card (G.K c) < c.size ^ #D) :
    ∃ e : Errors Γ c, e ≠ 0 ∧ (∀ i x, (i, x) ∉ D → e i x = 0) ∧ weighed c w e = 0 := by
  let put (v : D → c.V) : Errors Γ c := fun i x => if h : (i, x) ∈ D then v ⟨_, h⟩ else 0
  obtain ⟨v, v', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => weighed c w (put v)) (by simpa using many)
  refine ⟨put v - put v', fun z => ne (funext fun y => ?_), fun i x h => by simp [put, h], by rw [weighed_sub, e, sub_self]⟩
  simpa [put, y.2, sub_eq_zero] using congrFun₂ z y.1.1 y.1.2

section Rows
variable (A : Mat) (d : Dealt G) (t : G.Streams)
/-- The value of a row: the form less the mask and less the reply. -/
def rowAt (s : G.Seen) (c : Rg) (y : Place Γ.σ c) : G.P c := ∑ n, s.row A (d.flat t) c y n
/-- The rows under the test have the values `e`, which are zero at all other places. -/
structure Rows (x : G.Test) (c : Rg) (e : Errors Γ c) : Prop where
  under : ∀ i y, x.covers i c y → rowAt A d t (x.seen i) c y = G.up c (e i y)
  off : ∀ i y, ¬ x.covers i c y → e i y = 0
variable {A d t} {x : G.Test} {e : Errors Γ c}
theorem Rows.sum (h : Rows A d t x c e) (w : G.Wt c) :
    ∑ i, ∑ y with x.covers i c y, G.weight c w i y * G.emb c (rowAt A d t (x.seen i) c y) = weighed c w e := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with q
  · rw [h.under i y q]
  · rw [h.off i y q, map_zero, map_zero, mul_zero]
/-- With no fold the summed wire is the weighted sum of the errors. -/
theorem Rows.tested (h : Rows A d t x c e) (f : ¬ x.Folds c) (w) : ∑ n, x.tested A (d.flat t) w c none n = weighed c (w c) e :=
  (Checks.tested_plain A _ f w).trans (h.sum _)
end Rows

variable {A : Mat} {d : Dealt G} {t : G.Streams} {u : G.Sight} {x : G.Test}
variable (A d t u x) in
/-- In the ring `c` all tested wires are zero, and the entries of all online parties add up to zero, as the test of a list asks. -/
def Passes (c : Rg) : Prop := (∀ i, ∑ n, x.tested A (d.flat t) u.last c i n = 0) ∧ tallied A d t u x c = 0
theorem passes_of_zero {k : ℕ} (l : Γ.f + k < #u.O) (h : ∀ i s, Sh (G.ptsK c) ((G.slotsK c).a s) k
    (fun j => x.tested A (d.own t j) u.last c i s) (x.tested A (d.flat t) u.last c i s))
    (z : ∀ i, ∑ n, x.tested A (d.flat t) u.last c i n = 0) : Passes A d t u x c :=
  ⟨z, by simp only [tallied_eq l h, z, mul_zero, sum_const_zero, ite_self]⟩
/-- If the errors cancel under the weights, a test that does not fold passes among more than `3f`. -/
theorem cancel_passes (f : ¬ x.Folds c) (l : 3 * Γ.f < #u.O) {e : Errors Γ c} (h : Rows A d t x c e) (z : weighed c (u.last c) e = 0) :
    Passes A d t u x c := by
  refine passes_of_zero (k := 2 * Γ.f) (by omega) (fun i s => (d.spread t).tested A x _ c i s) ?_
  rintro (_ | i)
  · exact (h.tested f u.last).trans z
  · simp [Test.tested, f]
/-- **Control: one weight for two attempts.** Let a test not fold, among more than `3f` online parties. Let one place have one weight on two
attempts, let its rows there have the values `δ` and `-δ`, and let all other rows of the ring under the test be zero. Then the tested wires of
the ring are zero and its entries add up to zero. -/
theorem one_weight_passes (f : ¬ x.Folds c) (l : 3 * Γ.f < #u.O) {i i' : Fin 5} {y : Place Γ.σ c} {δ : c.V}
    (same : G.weight c (u.last c) i y = G.weight c (u.last c) i' y) (h : Rows A d t x c (twin i i' y δ)) : Passes A d t u x c :=
  cancel_passes f l h (twin_cancels same δ)
/-- **Control: weights known before the replies.** Let a test not fold, among more than `3f` online parties, and let errors on a set `D` of rows
take more values than the check field has elements. For the weights of the view there are errors on `D`, not all zero, such that the tested
wires of the ring are zero and its entries add up to zero whenever the rows have these values. -/
theorem known_weights_pass (u : G.Sight) (l : 3 * Γ.f < #u.O) (D : Finset (Fin 5 × Place Γ.σ c)) (many : Fintype.card (G.K c) < c.size ^ #D) :
    ∃ e : Errors Γ c, e ≠ 0 ∧ (∀ i y, (i, y) ∉ D → e i y = 0) ∧
      ∀ A (d : Dealt G) t (x : G.Test), ¬ x.Folds c → Rows A d t x c e → Passes A d t u x c :=
  let ⟨e, ne, off, z⟩ := cancels_exist (u.last c) D many
  ⟨e, ne, off, fun _ _ _ _ f h => cancel_passes f l h z⟩
/-- **Contrast.** Under the rule on weights, rows that are fixed first and are not all zero leave the summed wire of a test that does not fold
zero with chance at most `2/k` over the weights. -/
theorem own_weights (V : G.Valid) (f : ¬ x.Folds c) {e : Errors Γ c} (h : Rows A d t x c e) (ne : e ≠ 0) (w : (c : Rg) → G.Wt c) :
    mean (unif (G.Wt c)) (fun z => ind (∑ n, x.tested A (d.flat t) (update w c z) c none n = 0)) ≤ 2 / Fintype.card (G.K c) := by
  simp only [h.tested f, update_self]
  exact V.weights c e ne

/-! ## Any errors occur -/

section Exists
open Setup.Truth (formOn products_false)
variable (A d t) (e : (c : Rg) → Place Γ.σ c → c.V) (s : G.Seen)
/-- Forms on values are values. -/
theorem form_value (s' : G.Seen) (c : Rg) (y : Place Γ.σ c) : ∃ v, G.up c v = formOn A s' (d.hand t s) false c y := by
  cases c
  · have w (z : Wire .two) : (d.hand t s).wire .two z ∈ (G.up .two).range := ⟨_, rfl⟩
    refine RingHom.mem_range.1 (sub_mem (add_mem (add_mem ?_ ?_) (zero_mem _)) (zero_mem _))
    · rw [products_false]
      refine sum_mem fun i _ => ?_
      cases y with
      | top => exact mul_mem (zero_mem _) (zero_mem _)
      | mark y =>
        simp only [Seen.pair, Seen.markPair]
        cases (mixed (s'.got (.plain .short (.shift y))))[i]? with
        | none => exact mul_mem (zero_mem _) (zero_mem _)
        | some h => rw [Option.map_some, Option.getD_some]; dsimp only; exact mul_mem (w _) (sum_mem fun l _ => w _)
    · cases y with
      | top => exact w _
      | mark y => exact add_mem (w _) (sum_mem fun l _ => w _)
  all_goals exact ⟨_, rfl⟩
/-- The replies in which each place of the forms holds the true reply on the replies `g`, less `e`. -/
def answered (g : G.One) : G.One
  | .plain c y => invFun (G.up c) (formOn A { s with got := g } (d.hand t s) false c y) - e c y
  | y => g y
theorem answered_plain (g : G.One) (c y) :
    answered A d t e s g (.plain c y) = invFun (G.up c) (formOn A { s with got := g } (d.hand t s) false c y) - e c y := rfl
/-- A form reads the replies to Top, Fetch and Shift only. -/
theorem form_congr (v : G.Hand) (g g' : G.One) : ∀ c y,
    (match c, y with
      | .two, .mark y => g (.plain .short (.shift y)) = g' (.plain .short (.shift y))
      | .short, .shift y => ∀ h, g (.plain .short (.fetch y h)) = g' (.plain .short (.fetch y h))
      | .long, .low k => ∀ i, g (.plain .two (.top k i)) = g' (.plain .two (.top k i))
      | _, _ => True) → formOn A { s with got := g } v false c y = formOn A { s with got := g' } v false c y
  | .two, .mark y, h => by simp only [formOn, products_false, Seen.cross, Seen.pair, Seen.line, Seen.known, Seen.markPair, Seen.owner, h]
  | .short, .shift y, h => by simp only [formOn, products_false, Seen.cross, Seen.pair, Seen.line, Seen.known, Seen.fetched, Seen.owner, h]
  | .long, .low k, h => by simp only [formOn, products_false, Seen.cross, Seen.pair, Seen.known, Seen.tops, h]; rfl
  | .two, .top .., _ | .short, .fetch .., _ | .long, .band _, _ | .long, .release _, _ => by
    simp only [formOn, products_false, Seen.cross, Seen.pair, Seen.known]; rfl
theorem answered_fetch (g g' y h) :
    answered A d t e s g (.plain .short (.fetch y h)) = answered A d t e s g' (.plain .short (.fetch y h)) := by
  rw [answered_plain, answered_plain, form_congr A s _ g g' .short (.fetch y h) trivial]
theorem answered_top (g g' k i) : answered A d t e s g (.plain .two (.top k i)) = answered A d t e s g' (.plain .two (.top k i)) := by
  rw [answered_plain, answered_plain, form_congr A s _ g g' .two (.top k i) trivial]
theorem answered_shift (g g' y) : answered A d t e s (answered A d t e s g) (.plain .short (.shift y)) =
    answered A d t e s (answered A d t e s g') (.plain .short (.shift y)) := by
  rw [answered_plain, answered_plain, form_congr A s _ _ _ .short (.shift y) (answered_fetch A d t e s g g' y)]
theorem rowAt_eq (g c y) :
    rowAt A d t { s with got := g } c y = formOn A { s with got := g } (d.hand t s) false c y - G.up c (g (.plain c y)) :=
  Setup.Truth.sum_row A { s with got := g } (fun _ => rfl) c y
/-- A coordinator that answers each place truly on the view so far, but for the errors `e`, makes a view whose rows have the values `e`. -/
theorem rows_exist : ∃ g : G.One, ∀ c y, rowAt A d t { s with got := g } c y = G.up c (e c y) := by
  refine ⟨answered A d t e s (answered A d t e s (answered A d t e s 0)), fun c y => ?_⟩
  rw [rowAt_eq, answered_plain, map_sub, invFun_eq (form_value A d t s _ c y),
    form_congr A s _ _ (answered A d t e s (answered A d t e s 0)) c y, sub_sub_cancel]
  split
  exacts [answered_shift .., fun _ => answered_fetch .., fun _ => answered_top .., trivial]
end Exists
end ExactSeeds.Robust.Witness.Controls
