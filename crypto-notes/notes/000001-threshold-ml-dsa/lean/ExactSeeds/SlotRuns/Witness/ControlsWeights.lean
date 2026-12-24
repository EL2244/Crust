import ExactSeeds.SlotRuns.Witness.ControlsBase
import ExactSeeds.SlotRuns.Proof.CheckBatch
/-! # Control: weights that do not differ by slot

The check adds the rows of all slots under weights. If two rows take one weight, the coordinator gives two false replies whose errors
are `δ` and `-δ`. They cancel in the sum, so all tested wires are zero and the parties pass. The rule on weights excludes such weights, and
under it the chance is at most `2/k`. This file treats checks that do not fold, and `ControlsWeightsFolds` those that do. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

/-- The weighted sum of values at the places of a ring. -/
def weighed (c : Rg) (w : G.Wt c) (e : Place Γ.σ c → c.V) : G.K c := ∑ x, G.weight c w x * G.emb c (G.up c (e x))
/-- The errors `δ` at `x` and `-δ` at `x'`. -/
def twin (x x' : Place Γ.σ c) (δ : c.V) : Place Γ.σ c → c.V := Pi.single x δ - Pi.single x' δ
theorem twin_ne {x x' : Place Γ.σ c} (ne : x ≠ x') {δ : c.V} (h : δ ≠ 0) : twin x x' δ ≠ 0 := fun e => h (by
  simpa only [twin, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, sub_zero, Pi.zero_apply] using congrFun e x)
theorem twin_off {x x' y : Place Γ.σ c} (δ : c.V) (h : y ≠ x) (h' : y ≠ x') : twin x x' δ y = 0 := by
  simp only [twin, Pi.sub_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', sub_zero]
/-- Under one weight the two errors cancel. -/
theorem twin_cancels {w : G.Wt c} {x x' : Place Γ.σ c} (h : G.weight c w x = G.weight c w x') (δ : c.V) :
    weighed c w (twin x x' δ) = 0 := by
  have one (y : Place Γ.σ c) : ∑ z, G.weight c w z * G.emb c (G.up c (Pi.single (M := fun _ => c.V) y δ z)) =
      G.weight c w y * G.emb c (G.up c δ) := by
    rw [sum_eq_single_of_mem y (mem_univ _) fun z _ ne => by rw [Pi.single_eq_of_ne ne, map_zero, map_zero, mul_zero], Pi.single_eq_same]
  simp only [weighed, twin, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib, one, h, sub_self]
/-- **The rule excludes such weights.** If two places under one check have one weight for all coins, and the check field has more than two
elements, the engine is not valid. -/
theorem one_weight_invalid {short k} {x x' : Place Γ.σ c} (ne : x ≠ x') (h : Covers short k c x) (h' : Covers short k c x')
    (same : ∀ w, G.weight c w x = G.weight c w x') (big : 2 < Fintype.card (G.K c)) : ¬ G.Valid := fun V => by
  have one : (1 : c.V) ≠ 0 := by cases c <;> decide
  have := V.weights short k c (twin x x' 1) (twin_ne ne one) fun y n => twin_off _ (fun e => n (e ▸ h)) fun e => n (e ▸ h')
  change mean _ (fun w => ind (weighed c w (twin x x' 1) = 0)) ≤ _ at this
  rw [funext fun w => ind_pos (twin_cancels (same w) 1), mean_const, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul] at this
  exact absurd (by exact_mod_cast this) big.not_ge

section Rows
variable (A : Mat) (d : Dealt G) (t : G.Streams) (s : G.Seen)
/-- The value of a row: the form less the mask and less the reply. -/
def rowAt (c : Rg) (x : Place Γ.σ c) : G.P c := ∑ n, s.row A (d.hand t s.tag none) c x n
/-- The rows under the check have the values `e`, which are zero at all other places. -/
structure Rows (short : Bool) (k : Check) (c : Rg) (e : Place Γ.σ c → c.V) : Prop where
  under : ∀ x, Covers short k c x → rowAt A d t s c x = G.up c (e x)
  off : ∀ x, ¬ Covers short k c x → e x = 0
variable {A d t s}
theorem Rows.sum {short k e} (h : Rows A d t s short k c e) (w : G.Wt c) :
    ∑ x with Covers short k c x, G.weight c w x * G.emb c (rowAt A d t s c x) = weighed c w e := by
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with q
  · rw [h.under x q]
  · rw [h.off x q, map_zero, map_zero, mul_zero]
/-- With no fold the summed wire is the weighted sum of the errors. -/
theorem Rows.tested {one k e} (h : Rows A d t s (Γ.fast && one) k c e) (f : ¬ Folds Γ k c) (w) :
    ∑ n, s.tested A (d.hand t s.tag none) one k w c none n = weighed c (w c) e :=
  (Proof.Checks.tested_plain A s _ f w).trans (h.sum _)
end Rows

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {k : Check} {a : ℕ}
/-- If the errors cancel under the weights in each ring, the honest sums pass a check that does not fold. -/
theorem cancel_passes (q : u.check t₀ = some (k, a)) (f : ∀ c, ¬ Folds Γ k c) (l : 3 * Γ.f < #u.req.O) {e : (c : Rg) → Place Γ.σ c → c.V}
    (h : ∀ c, Rows A d t (u.seen a) (Γ.short u.req) k c (e c) ∧ weighed c (u.last c) (e c) = 0) {v} (hv : v ∈ u.req.O) :
    (∀ c i, ∑ n, testedAt A d t u k a c i n none = 0) ∧ Passes A t₀ d t u v (heardBy A t₀ d t u v) := by
  have z (c i) : ∑ n, testedAt A d t u k a c i n none = 0 := by
    rcases i with _ | i
    · exact ((h c).1.tested (one := u.one) (f c) u.last).trans (h c).2
    · simp [testedAt, Seen.tested, f c]
  exact ⟨z, passes_of_zero q (fun _ => 2 * Γ.f) (fun c _ => ⟨by omega, lies_tested (f c) a, z c⟩) hv⟩
/-- The errors of a check with two false replies in the ring `c`. -/
def twinAt (x x' : Place Γ.σ c) (δ : c.V) : (c' : Rg) → Place Γ.σ c' → c'.V := Pi.single c (twin x x' δ)
theorem twinAt_cancels {w : (c : Rg) → G.Wt c} {x x' : Place Γ.σ c} (same : G.weight c (w c) x = G.weight c (w c) x') (δ : c.V) (c' : Rg) :
    weighed c' (w c') (twinAt x x' δ c') = 0 := by
  by_cases e : c' = c
  · subst e; rw [twinAt, Pi.single_eq_same, twin_cancels same]
  · simp [twinAt, Pi.single_eq_of_ne e, weighed]
/-- **Control.** Let a check not fold, with more than `3f` parties online. Let two rows have the values `δ` and `-δ` and one weight, in any
slots, and let all other rows under the check be zero. Then all tested wires are zero, and the honest sums pass at each online party. -/
theorem one_weight_passes (q : u.check t₀ = some (k, a)) (f : ∀ c, ¬ Folds Γ k c) (l : 3 * Γ.f < #u.req.O) {x x' : Place Γ.σ c} {δ : c.V}
    (same : G.weight c (u.last c) x = G.weight c (u.last c) x')
    (h : ∀ c', Rows A d t (u.seen a) (Γ.short u.req) k c' (twinAt x x' δ c')) {v} (hv : v ∈ u.req.O) :
    (∀ c i, ∑ n, testedAt A d t u k a c i n none = 0) ∧ Passes A t₀ d t u v (heardBy A t₀ d t u v) :=
  cancel_passes q f l (fun c' => ⟨h c', twinAt_cancels same δ c'⟩) hv
/-- **Contrast.** Under the rule, rows that are not all zero leave the summed wire zero with chance at most `2/k` over the weights. -/
theorem own_weights (V : G.Valid) {s : G.Seen} {one} (f : ¬ Folds Γ k c) {e} (h : Rows A d t s (Γ.fast && one) k c e) (ne : e ≠ 0) (w) :
    mean (unif (G.Wt c)) (fun z => ind (∑ n, s.tested A (d.hand t s.tag none) one k (update w c z) c none n = 0)) ≤
      2 / Fintype.card (G.K c) := by
  simp only [h.tested f, update_self]
  exact V.weights _ k c e ne h.off

/-! ## Such views exist -/

section Exists
variable (A d t) (e : (c : Rg) → Place Γ.σ c → c.V) (s : G.Seen)
/-- The replies in which each place of the forms holds the true reply on the replies `g`, less `e`. -/
def answered (g : G.One) : G.One
  | .plain c x => G.pr c (Proof.formOn A { s with got := g } (d.flat t s.tag) false c x) - e c x
  | y => g y
theorem answered_plain (g : G.One) (c x) :
    answered A d t e s g (.plain c x) = G.pr c (Proof.formOn A { s with got := g } (d.flat t s.tag) false c x) - e c x := rfl
/-- Forms on values are values. -/
theorem form_value (bits : ∀ v, G.prE (G.bit v) = v) (c x) :
    G.up c (G.pr c (Proof.formOn A s (d.flat t s.tag) false c x)) = Proof.formOn A s (d.flat t s.tag) false c x := by
  cases c
  · have w (y : Wire .two) : (d.flat t s.tag).wire .two y ∈ (G.up .two).range := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : Proof.formOn A s (d.flat t s.tag) false .two x ∈ (G.up .two).range := by
      refine sub_mem (add_mem (add_mem ?_ ?_) (zero_mem _)) (zero_mem _)
      · cases x with
        | top => exact zero_mem _
        | mark x =>
          refine sum_mem fun i _ => ?_
          simp only [Seen.markPair]
          cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
          | none => exact mul_mem (zero_mem _) (zero_mem _)
          | some h => rw [Option.map_some, Option.getD_some]; dsimp only; exact mul_mem (w _) (sum_mem fun l _ => w _)
      · cases x with
        | top => exact w _
        | mark x => exact add_mem (w _) (sum_mem fun l _ => w _)
    rw [← hv]; exact congrArg _ (bits v)
  all_goals rfl
/-- A form reads the replies to Top, Fetch and Shift only. -/
theorem form_congr (v : G.Hand) (g g' : G.One) : ∀ c x,
    (match c, x with
      | .two, .mark y => g (.plain .short (.shift y)) = g' (.plain .short (.shift y))
      | .short, .shift y => ∀ h, g (.plain .short (.fetch y h)) = g' (.plain .short (.fetch y h))
      | .long, .low k => ∀ i, g (.plain .two (.top k i)) = g' (.plain .two (.top k i))
      | _, _ => True) →
    Proof.formOn A { s with got := g } v false c x = Proof.formOn A { s with got := g' } v false c x
  | .two, .mark y, h => by simp only [Proof.formOn, Seen.cross, Seen.line, Seen.known, Seen.markPair, Seen.owner, h]
  | .short, .shift y, h => by simp only [Proof.formOn, Seen.cross, Seen.line, Seen.known, Seen.fetched, Seen.owner, h]; rfl
  | .long, .low k, h => by simp only [Proof.formOn, Seen.cross, Seen.known, Seen.tops, h]; rfl
  | .two, .top .., _ | .short, .fetch .., _ | .long, .band _, _ | .long, .release _, _ => rfl
theorem answered_fetch (g g' y h) :
    answered A d t e s g (.plain .short (.fetch y h)) = answered A d t e s g' (.plain .short (.fetch y h)) := by
  rw [answered_plain, answered_plain, form_congr A s _ g g' .short (.fetch y h) trivial]
theorem answered_top (g g' k i) : answered A d t e s g (.plain .two (.top k i)) = answered A d t e s g' (.plain .two (.top k i)) := by
  rw [answered_plain, answered_plain, form_congr A s _ g g' .two (.top k i) trivial]
theorem answered_shift (g g' y) : answered A d t e s (answered A d t e s g) (.plain .short (.shift y)) =
    answered A d t e s (answered A d t e s g') (.plain .short (.shift y)) := by
  rw [answered_plain, answered_plain, form_congr A s _ _ _ .short (.shift y) (answered_fetch A d t e s g g' y)]
theorem rowAt_eq (g c x) :
    rowAt A d t { s with got := g } c x = Proof.formOn A { s with got := g } (d.flat t s.tag) false c x - G.up c (g (.plain c x)) :=
  Proof.sum_row A { s with got := g } (d.flat t s.tag) c x
/-- **Any errors occur.** A coordinator that answers each place truly on the view so far, but for the errors `e`, makes a view whose rows have
the values `e`. -/
theorem rows_exist (bits : ∀ v, G.prE (G.bit v) = v) : ∃ g : G.One, ∀ c x, rowAt A d t { s with got := g } c x = G.up c (e c x) := by
  refine ⟨answered A d t e s (answered A d t e s (answered A d t e s 0)), fun c x => ?_⟩
  rw [rowAt_eq, answered_plain, map_sub, form_value A d t { s with got := _ } bits c x,
    form_congr A s _ _ (answered A d t e s (answered A d t e s 0)) c x, sub_sub_cancel]
  split
  exacts [answered_shift .., fun _ => answered_fetch .., fun _ => answered_top .., trivial]
end Exists
/-- In the short schedule, a run whose low part has no mark sends Verdict on Top and the low part beside its last Mark. -/
theorem early_exists (fast : Γ.fast = true) (t₀ : Vec 6 Fq) (u : G.Sight) (one : u.req.attempts.length = 1) (w s s') :
    Sight.check t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s'] } = some (.early, 0) := by
  have m : unmarked u.req [0] = [0] := by simp [unmarked, one]
  have e : Sight.step t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s'] } = .mark true := by
    simp only [Sight.step, step, m]; rfl
  simp only [Sight.check, e]
  exact if_pos (by simp [Profile.short, fast, one])
end ExactSeeds.SlotRuns.Witness
