import Moulin.Proof.Reloading
/-! # The game of conditional release can be played, its bound is nearly met, and the mask `φ` is needed

One attempt has one row with one mask of value 0. The claim "the mask is `τ`" is true for `τ = 0` and false otherwise. The
corrupt parties' shares are 0. -/
noncomputable section
namespace Moulin.Cover.Witness
open Classical Common Finset Function Moulin.Proof
open scoped ENNReal

abbrev One : Unit → Type := fun _ => Unit
/-- The player claims `τ`, returns `f` of the third message as the sum, and wins if the fourth message is `z` itself. -/
def player (τ : F) (f : F → F) (z : Vec 5 Fp) : Player Fp 1 One :=
  .ask (0, .check 0 0 fun _ => ⟨1, τ⟩) fun r => .ask (0, .release (f (r.getD 0)) z) fun y => .ret (y = some z)
/-- A broken party, whose mask `φ` is 0. -/
def unmasked : (x : Call Fp One) → Stage (Shares One) → PMF (x.Reply × Stage (Shares One))
  | .check m C c, .fresh => (unif (Keys Unit)).map fun K =>
      (some ((total m (K.1, 0, K.2.2) - C).masked c), .checked (total m (K.1, 0, K.2.2) - C))
  | x, s => real x s

/-- On true values the honest party's share shows for certain, in both games. -/
def Shows : Prop := ∀ z, (attempts 1 real).Pr (player 0 id z) = 1 ∧ (attempts 1 ideal).Pr (player 0 id z) = 1
/-- On a false claim the real game shows `z` with probability `P^-3` at least, and the ideal game with `P^-1280`. -/
def Tight : Prop := ∀ z, 1 / (P : ℝ) ^ 3 ≤ (attempts 1 real).Pr (player 1 id z) ∧
  (attempts 1 ideal).Pr (player 1 id z) = 1 / (P : ℝ) ^ 1280
/-- Control: with no mask, a coordinator that returns 0 gets `z` on a false claim for certain. -/
def MaskNeeded : Prop := ∀ z, (attempts 1 unmasked).Pr (player 1 (fun _ => 0) z) = 1
/-- One loading with a shifted key passes with probability `P^-3`, and never in the ideal test, so that bound is met. -/
def ReloadTight : Prop := ∀ k : Unit → F, let A : Prog (Shift Unit) (fun _ => Prop) Prop := call (1, 0, 0)
  A.Calls (fun _ => true) 1 ∧ (loadings k).Pr A = 1 / (P : ℝ) ^ 3 ∧ (idealLoadings k).Pr A = 0

/-- 1 if `a` holds, and else 0. -/
def ind (a : Prop) : ℝ≥0∞ := PMF.pure a True
theorem point_true (a : Prop) : PMF.pure a True = ind a := rfl
theorem ind_pos {a : Prop} (h : a) : ind a = 1 := by rw [eq_true h, ind, PMF.pure_apply_self]
theorem ind_true : ind True = 1 := ind_pos trivial
theorem ind_neg {a : Prop} (h : ¬ a) : ind a = 0 := PMF.pure_apply_of_ne _ _ fun e => h (of_eq_true e.symm)
theorem mean_ind {α : Type} (p : PMF α) (a : α) : mean p (fun x => ind (x = a)) = p a := by
  rw [← mean_point]; congr 1; funext x; split_ifs with h; exacts [ind_pos h, ind_neg h]
theorem unif_irrel {α : Type} (i i' : Fintype α) [Nonempty α] : @unif α i _ = @unif α i' _ := by rw [Subsingleton.elim i i']
theorem zero_masked (c : (ρ : Unit) → Claim (One ρ)) : (0 : Shares One).masked c = 0 := by
  have := masked_sub c (0 : Shares One) 0; rwa [sub_self, sub_self] at this
theorem zero_cover (s : F) : (0 : Shares One).cover s = 0 := by
  have := shares_cover_sub s (0 : Shares One) 0; rwa [sub_self, sub_self] at this
theorem error_eq (τ : F) (ρ : Unit) : (⟨1, τ⟩ : Claim (One ρ)).error ((0 : (ρ : Unit) → One ρ → Fp) ρ) = -τ := by
  simp [Claim.error]

theorem real_eq (τ z) : win (par real) (player τ id z) (fun _ => .fresh) =
    mean (unif (Keys Unit)) fun K => ind (cover (K.1 () * -τ) K.2.2 = 0) := by
  simp only [player, win_ask, par, real, mean_map, mean_pure, update_self, win_ret, point_true, sub_zero, masked_total,
    cover_total, error_eq, Option.getD_some, id_eq, add_sub_cancel, Option.some.injEq, add_eq_left, univ_unique,
    sum_singleton, PUnit.default_eq_unit]
  exact congrArg (mean · _) (unif_irrel _ _)
theorem ideal_eq (τ z) : win (par ideal) (player τ id z) (fun _ => .fresh) =
    mean (simRelease (0 : Shares One) 0 (if τ = 0 then some z else none)) fun y => ind (y = z) := by
  simp only [player, win_ask, par, ideal, mean_map, update_self, win_ret, point_true, simCheck, zero_masked, sub_zero,
    error_eq, Option.getD_some, id_eq, and_true, neg_eq_zero, forall_const, Option.some.injEq]
  by_cases h : τ = 0 <;> simp only [h, if_true, if_false, simRelease, zero_cover, mean_const]

theorem shows : Shows := fun z => by
  rw [Pr_attempts, Pr_attempts, real_eq, ideal_eq]
  simp only [neg_zero, mul_zero, cover_zero, mean_const, simRelease, zero_cover, mean_pure, ind_true, if_true, sub_zero,
    ENNReal.toReal_one, and_self]
theorem tight : Tight := fun z => by
  rw [Pr_attempts, Pr_attempts, ideal_eq, if_neg one_ne_zero, simRelease, mean_ind, PMF.uniformOfFintype_apply]
  constructor
  · have h : eps ≤ win (par real) (player 1 id z) fun _ => .fresh := by
      have hm : (unif (Unit → F)).map (fun Δ => ∑ ρ, Δ ρ * -1) = unif F := (congrArg (PMF.map _) (unif_irrel _ _)).trans
        (macCheck Unit (fun _ => -1) fun h => neg_ne_zero.2 one_ne_zero (congrFun h ()))
      have e : eps = mean (unif F) fun x => ind (x = 0) := by rw [mean_ind, PMF.uniformOfFintype_apply, eps]
      rw [real_eq, mean_unif_prod, e, ← hm, mean_map]
      refine mean_mono _ fun Δ => ?_
      simp only [univ_unique, sum_singleton, PUnit.default_eq_unit]
      by_cases h0 : Δ () * -1 = 0
      · simp only [h0, cover_zero, ind_true, mean_const, le_refl]
      · rw [ind_neg h0]; exact zero_le
    refine le_of_eq_of_le ?_ (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one _ _ _)) h)
    rw [eps, fieldSize, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div]
  · rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div]
theorem maskNeeded : MaskNeeded := fun z => by
  rw [Pr_attempts]
  simp only [player, win_ask, par, unmasked, real, mean_map, mean_pure, update_self, win_ret, point_true, sub_zero,
    cover_total, add_zero, cover_zero, ind_true, mean_const, ENNReal.toReal_one]
theorem reloadTight : ReloadTight := fun k => by
  refine ⟨⟨le_rfl, fun _ => trivial⟩, ?_, ?_⟩
  · have e : (loadings k).Pr (call (1, 0, 0)) = (mean (unif F) fun χ => win (realTest k) (call (1, 0, 0)) χ).toReal := by
      rw [Env.Pr, Env.law, bind_apply_eq]; rfl
    have h (χ : F) : win (realTest k) (call (1, 0, 0)) χ = ind (χ = 0) := by
      rw [call, win_ask, realTest, mean_pure, win_ret, point_true]
      refine congrArg ind (propext ?_)
      simp only [loadError, Pi.one_apply, Pi.zero_apply, add_zero, mul_add, mul_one, add_sub_cancel_left, forall_const]
    simp only [e, h]
    rw [mean_ind, PMF.uniformOfFintype_apply, fieldSize, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div]
  · have e : (idealLoadings k).Pr (call (1, 0, 0)) = (win (idealTest k) (call (1, 0, 0)) ()).toReal := by
      rw [Env.Pr, Env.law]; exact congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)
    rw [e, call, win_ask, idealTest, mean_pure, win_ret, point_true, ind_neg fun h => one_ne_zero (α := F) (congrFun h.1 ()),
      ENNReal.toReal_zero]
end Moulin.Cover.Witness
