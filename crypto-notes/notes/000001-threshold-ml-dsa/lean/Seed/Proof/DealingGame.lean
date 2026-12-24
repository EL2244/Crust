import Seed.Proof.DealingGameBind
import Seed.Proof.DealingGameHonest
/-! # An honest dealer: simulation and hiding

The real world follows the ideal one until a call of H(stream; ·) holds the key of a member that is not corrupted. The
ideal world reads such a key nowhere, so each call meets it with chance 1/|K|. For hiding, the ideal world of one
vector maps to that of another by a polynomial that vanishes on the corrupted members. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.DealingGame.Plan
open Classical Finset Polynomial Common Seed.Dealing
open scoped ENNReal
variable {F K : Type} [Field F] {p : Plan F}

/-- The members that the calls xs corrupt. -/
abbrev after (xs : List (p.Call K)) : Finset F := Tree.after step ∅ xs
theorem after_cons (y : p.Call K) (xs : List (p.Call K)) : after (y :: xs) = step y (after xs) := rfl
theorem subset_step (y : p.Call K) (W : Finset F) : W ⊆ step y W := by
  cases y <;> simp only [step, subset_rfl]
  split_ifs <;> simp [subset_insert]
theorem after_mono {xs ys : List (p.Call K)} (h : ys <:+ xs) : after ys ⊆ after xs := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact subset_rfl
  | cons y l ih => exact ih.trans (subset_step y _)
theorem after_ok (xs : List (p.Call K)) : after xs ⊆ p.members ∧ #(after xs) ≤ p.limit := by
  induction xs with
  | nil => exact ⟨empty_subset _, Nat.zero_le _⟩
  | cons y xs ih =>
    rw [after_cons]
    cases y <;> simp only [step] <;> try exact ih
    split_ifs with h
    · exact ⟨insert_subset h.1 ih.1, (card_insert_le _ _).trans h.2⟩
    · exact ih

/-- The answers of the two worlds. -/
def rep (x : Fin p.U → F) (isReal : Bool) : Tree.Rep (p.Draws K) (p.Call K) Call.Reply :=
  fun ω xs y => reply x ω isReal (after (y :: xs)) y
/-- A call of H(stream; ·) holds the key of a member that is not corrupted. -/
def Hit (ω : p.Draws K) (xs : List (p.Call K)) (y : p.Call K) : Prop :=
  ∃ j, y = .stream j (ω.key j) ∧ j ∉ after xs
def Good (ω : p.Draws K) (xs : List (p.Call K)) : Prop := ¬ ∃ y ys, y :: ys <:+ xs ∧ Hit ω ys y

theorem rep_toReal (hp : p.Ok) {x : Fin p.U → F} (hx : p.zero → x = 0) (ω : p.Draws K) {y : p.Call K}
    {ys : List (p.Call K)} (hg : ¬ Hit ω ys y) : rep x true (toReal x ω) ys y = rep x false ω ys y := by
  cases y with
  | posts => simp only [rep, reply, if_true, real_toReal ω hp hx, Bool.false_eq_true, if_false]
  | values => simp only [rep, reply, if_true, real_toReal ω hp hx, Bool.false_eq_true, if_false]
  | weigh h => rfl
  | corrupt j => rfl
  | stream j κ =>
    simp only [rep, reply, not_true, false_and, if_false, Bool.false_eq_true, not_false_eq_true, true_and, toReal]
    refine if_congr ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨(after_ok _).1 h.1, h.2⟩⟩ rfl rfl
    by_contra hn
    exact hg ⟨j, by rw [h.2], hn⟩

theorem follows_real (hp : p.Ok) {x : Fin p.U → F} (hx : p.zero → x = 0) :
    Tree.Follows (rep (K := K) x true) (rep x false) Good := fun _ =>
  ⟨toReal x, toReal_injective hp hx, fun ω hg y ys hs => rep_toReal hp hx ω fun h => hg ⟨y, ys, hs, h⟩⟩

/-- The ideal draws for x' that give the members of W the points that ω gives them for x. -/
def shift (x x' : Fin p.U → F) (W : Finset F) (ω : p.Draws K) : p.Draws K :=
  { ω with coef := fun i => tailCoeffs p.d (poly (x i) (ω.coef i) + C (x' i - x i) * lam W) }
theorem shift_value {W : Finset F} (hW : #W ≤ p.d) (x x' : Fin p.U → F) (ω : p.Draws K) (i : Fin p.U) :
    poly (x' i) ((shift x x' W ω).coef i) = poly (x i) (ω.coef i) + C (x' i - x i) * lam W := by
  have h0 : (poly (x i) (ω.coef i) + C (x' i - x i) * lam W).eval 0 = x' i := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, lam_eval_zero, poly_eval_zero]; ring
  have hd : (poly (x i) (ω.coef i) + C (x' i - x i) * lam W).natDegree ≤ p.d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (poly_natDegree _ _)
      ((Polynomial.natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW)))
  conv_rhs => rw [← poly_tail hd, h0]
  rfl
theorem shift_injective {W : Finset F} (hW : #W ≤ p.d) (x x' : Fin p.U → F) :
    Function.Injective (shift (K := K) x x' W) := by
  intro ω ω' h
  have hc : ω.coef = ω'.coef := funext fun i => by
    have := congrArg (fun z : p.Draws K => poly (x' i) (z.coef i)) h
    simp only [shift_value hW] at this
    rw [← tail_poly (x i) (ω.coef i), add_right_cancel this, tail_poly]
  cases ω; cases ω'
  simp only [shift, Draws.mk.injEq] at h hc ⊢
  tauto
theorem shift_point {W : Finset F} (hW : #W ≤ p.d) (h0 : (0 : F) ∉ W) (x x' : Fin p.U → F) (ω : p.Draws K) {j : F}
    (hj : j ∈ W) : (ideal x' (shift x x' W ω)).point j = (ideal x ω).point j := by
  have e : (fun i => (poly (x' i) ((shift x x' W ω).coef i)).eval j) = fun i => (poly (x i) (ω.coef i)).eval j :=
    funext fun i => by
      rw [shift_value hW, Polynomial.eval_add, Polynomial.eval_mul, lam_eval_mem h0 hj, mul_zero, add_zero]
  simp only [ideal, e]
  rfl

theorem shift_part (W : Finset F) (x x' : Fin p.U → F) (ω : p.Draws K) :
    (ideal x' (shift x x' W ω)).part = (ideal x ω).part := by simp only [ideal, shift]
theorem shift_resp (W : Finset F) (x x' : Fin p.U → F) (ω : p.Draws K) :
    (ideal x' (shift x x' W ω)).resp = (ideal x ω).resp := by simp only [ideal, shift]

theorem rep_shift {W : Finset F} (hW : #W ≤ p.d) (h0 : (0 : F) ∉ W) (hs : p.shown = false) (x x' : Fin p.U → F)
    (ω : p.Draws K) {y : p.Call K} {ys : List (p.Call K)} (hy : after (y :: ys) ⊆ W) :
    rep x' false (shift x x' W ω) ys y = rep x false ω ys y := by
  have hk : (shift x x' W ω).key = ω.key := rfl
  have hst : (shift x x' W ω).stream = ω.stream := rfl
  cases y with
  | posts => simp only [rep, reply, Bool.false_eq_true, if_false, shift_part, shift_resp]
  | values => simp only [rep, reply, hs, Bool.false_eq_true, if_false]
  | weigh h => rfl
  | corrupt j => simp only [rep, reply, hk]
  | stream j κ =>
    simp only [rep, reply, Bool.false_eq_true, if_false, not_false_eq_true, true_and, hk, hst, shift_part]
    split_ifs with h
    · rw [shift_point hW h0 x x' ω (hy h.1)]
    · rfl

theorem follows_other (hp : p.Ok) (hl : p.limit ≤ p.d) (hz : p.zero = false) (hs : p.shown = false)
    (x x' : Fin p.U → F) : Tree.Follows (rep (K := K) x' true) (rep x false) Good := fun xs => by
  have hW : #(after xs) ≤ p.d := (after_ok xs).2.trans hl
  have h0 : (0 : F) ∉ after xs := fun h => hp.1 ((after_ok xs).1 h)
  have hx : p.zero → x' = 0 := fun h => by simp [hz] at h
  refine ⟨fun ω => toReal x' (shift x x' (after xs) ω), (toReal_injective hp hx).comp (shift_injective hW x x'),
    fun ω hg y ys hys => ?_⟩
  have hn : ¬ Hit (shift x x' (after xs) ω) ys y := fun ⟨j, e, hj⟩ => hg ⟨y, ys, hys, j, e, hj⟩
  exact (rep_toReal hp hx _ hn).trans (rep_shift hW h0 hs x x' ω (after_mono hys))

variable [Fintype F] [Fintype K] [Nonempty K]
/-- In the ideal world the key of a member that is not corrupted is uniform beside all answers. -/
theorem hit_le (x : Fin p.U → F) (xs : List (p.Call K)) (j : F) (κ : K) (hj : j ∉ after xs) (A : Finset (p.Draws K))
    (hA : Tree.Whole (rep x false) xs A) :
    (#{ω ∈ A | ω.key j = κ} : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #A := by
  have hm := Tree.card_meets_le (Ω := p.Draws K) (fun ω => ω.key j)
    (fun ω g => { ω with key := Function.update ω.key j g }) (fun ω g => by simp) (fun ω => by simp)
    (fun ω g g' => by simp) A
    (fun ω hω g => hA ω hω _ fun y ys hs => by
      have hne : ∀ i ∈ after (y :: ys), Function.update ω.key j g i = ω.key i := fun i hi =>
        Function.update_of_ne (fun e : i = j => hj (e ▸ after_mono hs hi)) _ _
      cases y with
      | stream i κ' =>
        simp only [rep, reply, Bool.false_eq_true, if_false, not_false_eq_true, true_and]
        exact if_congr (and_congr_right fun hi => by rw [hne i hi]) rfl rfl
      | corrupt i =>
        simp only [rep, reply]
        split_ifs with hi
        · rw [hne i hi]
        · rfl
      | _ => rfl)
    (fun _ => {κ}) (fun _ _ _ => rfl) 1 fun _ _ => (card_singleton κ).le
  have hK : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.mul_le_mul_iff_left hK (ENNReal.natCast_ne_top _), mul_right_comm,
    ENNReal.inv_mul_cancel hK (ENNReal.natCast_ne_top _)]
  refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq (by simp)))
  simp only [mem_singleton]

theorem bad_le (x : Fin p.U → F) (𝒜 : Prog (p.Call K) Call.Reply Bool) (n : ℕ)
    (hn : 𝒜.Calls (· matches .stream ..) n) :
    (Tree.prob (rep x false) 𝒜 fun _ ω xs => ¬ Good ω xs).toReal ≤ n / Fintype.card K := by
  have hb := Tree.hits_le (rep x false) Hit (fun _ _ => False) (fun _ => 0) (· matches .stream ..)
    (Fintype.card K : ℝ≥0∞)⁻¹
    (fun xs y A hA => by
      simp only [zero_mul, add_zero, zero_add]
      cases y with
      | stream j κ =>
        by_cases hj : j ∈ after xs
        · rw [filter_eq_empty_iff.2 fun ω _ ⟨i, e, hi⟩ => hi (by cases e; exact hj)]
          simp
        · refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) ((hit_le x xs j κ hj A hA).trans (by simp))
          obtain ⟨hω', i, e, -⟩ := mem_filter.1 hω
          simp only [Call.stream.injEq] at e
          exact mem_filter.2 ⟨hω', by rw [e.2, e.1]⟩
      | _ => simp [Hit])
    (fun xs A _ => by simp) 𝒜 n hn
  have hle := (Tree.prob_mono (rep x false) 𝒜 (E := fun _ ω xs => ¬ Good ω xs)
    fun _ ω xs h => .inr (not_not.1 h)).trans hb
  have hK : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (ENNReal.toReal_mono (by finiteness) hle).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

theorem play_eq (x : Fin p.U → F) (isReal : Bool) (𝒜 : Prog (p.Call K) Call.Reply Bool) :
    play x isReal 𝒜 = (Tree.prob (rep x isReal) 𝒜 fun a _ _ => a = true).toReal :=
  Tree.chance_eq step ∅ (fun ω W y => reply x ω isReal W y) 𝒜 fun a _ _ => a = true

theorem simulates (hp : p.Ok) : p.Simulates K := fun x 𝒜 n hx hn => by
  rw [play_eq, play_eq]
  exact (Tree.close_of_maps (follows_real hp hx) (fun _ => ⟨id, Function.injective_id, fun _ _ _ _ _ => rfl⟩) 𝒜
    fun a _ => a = true).trans (bad_le x 𝒜 n hn)

theorem hides (hp : p.Ok) : p.Hides K := fun hl hz hs x x' 𝒜 n hn => by
  rw [play_eq, play_eq]
  exact (Tree.close_of_maps (follows_real hp fun h => by simp [hz] at h) (follows_other hp hl hz hs x x') 𝒜
    fun a _ => a = true).trans (bad_le x 𝒜 n hn)
end Seed.DealingGame.Plan

namespace Seed.DealingGame
theorem claim (F K : Type) [Field F] [Fintype F] [Fintype K] [Nonempty K] : Claim F K :=
  ⟨Corrupt.binds, Corrupt.bindsZero, fun _ hp => ⟨Plan.honestPasses hp, Plan.simulates hp, Plan.hides hp⟩⟩
end Seed.DealingGame
