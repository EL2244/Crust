import ExactSeeds.SlotRuns.Proof.HonestTrue
import ExactSeeds.SlotRuns.Proof.HonestCourseRounds
/-! The number of rounds of a run on true replies, and the sum of their costs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Sched hiding after_req after_view next_view
open Course
variable {X : Setup} {u₀ u v : X.G.Sight} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {c : Rg} {V : X.Vals}

/-- A round with a level stands at the last Mark or at the levels. -/
theorem level_length (l : u.level X.t c ≠ none) : 4 ≤ u.view.length := by
  obtain ⟨⟨a, n⟩, e⟩ := Option.ne_none_iff_exists'.1 l
  obtain ⟨-, i, q, -⟩ := level_iff.1 e
  rcases clock_iff.1 q with ⟨s, -⟩ | ⟨g, s, -⟩
  · exact (mark_length s).ge
  · exact (spot_length (show ExactSeeds.Proof.spot (u.step X.t) = some (a, g) by rw [s]; rfl)).trans' (by omega)
/-- No level comes in the first four rounds. -/
theorem Grown.level_late (h : X.Grown u) (l : u.level X.t c ≠ none) : 4 ≤ u.round := by
  obtain ⟨⟨a, n⟩, e⟩ := Option.ne_none_iff_exists'.1 l
  obtain ⟨-, i, q, -⟩ := level_iff.1 e
  exact (level_length l).trans (length_le h (clock_slow h q))
/-- A run that stops after three replies has had at most four rounds. -/
theorem Grown.three_early (h : X.Grown u) (l : u.view.length = 3) (e : ¬ u.Goes X.t) : u.round ≤ 4 := by
  have := round_early h l.le
  have : u.sub = 0 := by
    refine sub_zero h rfl ?_
    unfold Sight.Goes at e
    generalize u.step X.t = s at e
    cases s <;> simp_all [lastOf]
  omega

/-! ## The levels that lie ahead -/

/-- The levels of a ring, by attempt and number, that some round on true replies holds from `u` on. -/
def ahead (V : X.Vals) (u : X.G.Sight) (c : Rg) : Finset (ℕ × ℕ) :=
  {x ∈ range u.req.attempts.length ×ˢ range X.G.deep | ∃ v, V.Exact u v ∧ v.level X.t c = some x}
/-- The costs of these levels. -/
def budget (V : X.Vals) (u : X.G.Sight) : ℝ≥0∞ := ∑ c, #(ahead V u c) * (15 / (Fintype.card (X.G.K c) : ℝ≥0∞))
theorem level_mem (h : X.Grown u) {x} (l : u.level X.t c = some x) : x ∈ range u.req.attempts.length ×ˢ range X.G.deep := by
  obtain ⟨n, i, q, l1, l2⟩ := level_iff.1 l
  have := (X.fits.engine.folds (clock_slow h q) u.one c n).2.2.1
  exact mem_product.2 ⟨mem_range.2 (clock_active q).1, mem_range.2 (by omega)⟩
theorem budget_next (h : X.Grown u) (s : V.Round u v) : cost u + budget V v ≤ budget V u := by
  have f : X.Follows u v := let ⟨y, t, e⟩ := s; ⟨_, y, t, e⟩
  have sub (c) : ahead V v c ⊆ ahead V u c := fun x hx => by
    obtain ⟨a, w, p, l⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨after_req (.single f) ▸ a, w, p.head s, l⟩
  rw [cost, budget, budget, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  split_ifs with l
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 l
    have : #(ahead V v c) + 1 ≤ #(ahead V u c) := card_lt_card ⟨sub c, fun b => by
      obtain ⟨-, w, p, l'⟩ := mem_filter.1 (b (mem_filter.2 ⟨level_mem h e, u, .refl, e⟩))
      obtain ⟨-, i, q, -, n⟩ := level_iff.1 e
      obtain ⟨-, i', q', -, n'⟩ := level_iff.1 l'
      have := clock_rises h (TransGen.head' f p.after) q q'
      rw [after_one (ReflTransGen.head f p.after)] at n'
      omega⟩
    rw [add_comm, ← add_one_mul]
    gcongr
    exact_mod_cast this
  · rw [zero_add]
    gcongr
    exact sub c
theorem cost_ne_top : cost u ≠ ⊤ := ENNReal.sum_ne_top.2 fun c _ => by
  split_ifs
  exacts [ENNReal.div_ne_top (by simp) (by simp), ENNReal.zero_ne_top]
theorem cost_le (h : X.Grown u) : cost u ≤ budget V u := sum_le_sum fun c _ => by
  split_ifs with l
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 l
    have : x ∈ ahead V u c := mem_filter.2 ⟨level_mem h e, u, .refl, e⟩
    exact le_mul_of_one_le_left zero_le (Nat.one_le_cast.2 (card_pos.2 ⟨x, this⟩))
  · exact zero_le
theorem budget_le : budget V u ≤ u.req.attempts.length * .ofReal X.G.nodeChance := by
  have le (c) : (#(ahead V u c) : ℝ≥0∞) ≤ u.req.attempts.length * X.G.deep := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have long : ahead V u .long = ∅ := filter_eq_empty_iff.2 fun x _ h => h.elim fun _ l => (level_iff.1 l.2).1 rfl
  have e (c) : ENNReal.ofReal (15 / Fintype.card (X.G.K c)) = 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [budget, show (univ : Finset Rg) = {.two, .short, .long} from rfl, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, long, card_empty, Nat.cast_zero, zero_mul, add_zero, nodeChance, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), e, e, ENNReal.ofReal_natCast, ← mul_assoc, mul_add]
  gcongr <;> exact le _
theorem Vals.Course.mono {n ε ε'} (h : V.Course u n ε) (l : ε ≤ ε') : V.Course u n ε' := by
  cases h with
  | done g => exact .done g
  | more g k e => exact .more g k (e.trans l)
/-- If all attempts have a mark on the low part, the path of true replies ends after three replies. -/
theorem _root_.ExactSeeds.SlotRuns.Proof.Trail.short {E : Scene} {r : RunReq E.Γ.N} {h : Held E.ρ} {w : List Reply}
    (p : Trail E r h [] w) (c : unmarked r [E.φ0 r h] = []) : w.length ≤ 3 := by
  rcases p with _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨l, -⟩⟩⟩⟩ <;> try simp
  have : E.stepAt r (E.three r h) = .stop := if_pos c
  exact absurd (this ▸ l : liveOf .stop = true) (by decide)
theorem course_from (f : X.First u₀) : ∀ (n : ℕ) (u : X.G.Sight), V.Exact u₀ u →
    7 + u.req.attempts.length * (X.G.levels u.one + 7) ≤ u.round + n → V.Course u n (budget V u)
  | n, u, p, l => by
    have G := grown_of f p.after
    by_cases g : u.Goes X.t
    swap
    · exact .done g
    have := round_lt G g
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have one (y) (s : ¬ u.Stops X.t y.2) : V.Round u (X.next u (V.reply u) y) :=
      ⟨y, ⟨g, by funext a z; simp only [Vals.reply, Sight.keep]; split_ifs <;> rfl, s⟩, rfl⟩
    refine .more (ε := budget V u - cost u) g (fun y s => ?_) ?_
    · exact (course_from f n _ (p.tail (one y s)) (by rw [next_req, next_one, next_round]; omega)).mono
        (ENNReal.le_sub_of_add_le_left cost_ne_top (budget_next G (one y s)))
    · exact (add_tsub_cancel_of_le (cost_le G)).le
theorem course (b : Basis st.values u₀) : (X.vals μ m st).Course u₀ (7 + u₀.req.attempts.length * (X.G.levels u₀.one + 7))
    (if unmarked u₀.req [X.scene.φ0 u₀.req st.values] = [] then 0 else u₀.req.attempts.length * .ofReal X.G.nodeChance) := by
  refine (course_from b.first _ u₀ .refl (Nat.le_add_left _ _)).mono ?_
  split_ifs with c
  · refine (sum_eq_zero fun c' _ => ?_).le
    suffices ahead (X.vals μ m st) u₀ c' = ∅ by rw [this, card_empty, Nat.cast_zero, zero_mul]
    refine filter_eq_empty_iff.2 ?_
    rintro x - ⟨v, p, l⟩
    have := level_length (c := c') (by rw [l]; simp)
    have := (exact_view b p).short (by rwa [after_req p.after])
    omega
  · exact budget_le
end ExactSeeds.SlotRuns.Proof.Setup
