import Gyre.Band.Released.Proof.Hit
import Gyre.Band.Proof.Top
/-! # The chain for released signatures -/
noncomputable section
namespace Gyre.Band.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online hiding Shown Forger Starts attempt game game_eq hybrid Unforgeable unforgeable_of
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA))

/-- The chance of a win at the end. -/
def won (pk : PK) : Last := fun o es => valid H pk o * ind (¬ ∃ e ∈ es, e.opened ∧ e.msg = o.1 ∧ e.sig = some o.2)
/-- The mean of `last` over seeds, keys and real runs. -/
def overRuns (last : PK → Last) : ℝ≥0∞ := overKeys expandA fun a s =>
  value (real H a.2 s (.of a (image a.2 s))) (last (.of a (image a.2 s))) (B (a, image a.2 s)) []
theorem overRuns_le_one {last : PK → Last} (h : ∀ pk o es, last pk o es ≤ 1) : overRuns H expandA B last ≤ 1 :=
  overKeys_le_one _ fun _ _ => value_le (h _) _ _

attribute [local irreducible] run
theorem game_eq : (World.plain H expandA).Pr (game _ B) = (overRuns H expandA B (won H)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (mean · ind) (law_bind' (run (.plain H expandA) B _ s) _)).trans ((mean_bind _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (run_eq (last := won H _) H expandA B _ s)
  refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
  rw [mean_bind, won, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

theorem band_eq : (World.plain H expandA).Pr (Band.game _ true (toBand _ B)) =
    (overRuns H expandA B fun pk o es => wins H pk true o (logOf es)).toReal := by
  refine (Band.game_eq H expandA true 0 _).trans (congrArg ENNReal.toReal ?_)
  refine congrArg (mean _) (funext fun rho => congrArg (mean _) (funext fun s => ?_))
  simp only [Nat.not_lt_zero, if_false]
  exact val_online (f := real H _ s _) _ (fun _ _ => rfl) (fun _ _ => rfl) _ []

theorem won_le (pk : PK) (N : ℕ) (o : Bytes × Sig) (es : List Entry) (h : es.length ≤ N) :
    won H pk o es ≤ wins H pk true o (logOf es) + ∑ τ ∈ range N, hit τ o es := by
  by_cases c : (o.1, some o.2) ∈ logOf es
  · by_cases n : ∃ e ∈ es, e.opened ∧ e.msg = o.1 ∧ e.sig = some o.2
    · rw [won, ind_neg (not_not.2 n), mul_zero]; exact zero_le
    · obtain ⟨e, he, eq⟩ := List.mem_map.1 (List.mem_reverse.1 c)
      obtain ⟨τ, hτ, rfl⟩ := List.getElem_of_mem he
      have e1 := (Prod.mk.inj eq).1; have e2 := (Prod.mk.inj eq).2
      have one : hit τ o es = 1 := ind_pos ⟨_, List.getElem?_eq_getElem hτ, fun x => n ⟨_, he, x, e1, e2⟩, e1, e2⟩
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (single_le_sum (f := fun τ => hit τ o es) (fun _ _ => zero_le) (mem_range.2 (hτ.trans_le h)))
      rw [one]
      exact mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)
  · exact le_trans (mul_le_mul_right (ind_mono fun _ => by simpa using c) _) le_self_add

theorem split {N : ℕ} (hN : Starts _ B N) : overRuns H expandA B (won H) ≤
    (overRuns H expandA B fun pk o es => wins H pk true o (logOf es)) + ∑ τ ∈ range N, overRuns H expandA B fun _ => hit τ := by
  unfold overRuns overKeys
  simp only [← mean_sum, ← mean_add]
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
  refine (value_mono _ _ N (hN _) fun o es h => won_le H _ N o es (by simpa using h)).trans_eq ?_
  exact (value_add _ _).trans (congrArg _ (value_sum _ _ _ _))

theorem hit_bound (τ : ℕ) : (overRuns H expandA B fun _ => hit τ) ≤ 2⁻¹ ^ 2000 :=
  mean_le _ fun _ _ => mean_le _ fun s _ => hit_le (fun _ d _ g hg => guess d H _ s _ g hg) _ _ (Nat.zero_le _)

theorem reduces : Reduces := by
  intro H expandA N B hN
  refine ⟨?_, fun pk => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x xs => ?_) (hN pk) _).mono (one_mul N).le)⟩
  · have a1 := le_one_ne_top (overRuns_le_one H expandA B fun pk o es => wins_le_one H pk true o (logOf es))
    have h := (split H expandA B hN).trans (add_le_add le_rfl
      (sum_le_card_nsmul _ _ _ fun τ (_ : τ ∈ range N) => hit_bound H expandA B τ))
    rw [game_eq, band_eq]
    generalize 2000 = k at h ⊢
    rw [card_range, nsmul_eq_mul] at h
    have := toReal_le_add a1 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.pow_ne_top (by simp))) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow,
      ← div_eq_mul_inv] at this
  · rcases x with y | x | i
    · exact y.elim
    · exact Prog.Calls.map (Prog.Calls.call _)
    · trivial

theorem unforgeable_of (hu : Band.Unforgeable) : Unforgeable := by
  intro H expandA N L B hN hL
  obtain ⟨h1, h2⟩ := reduces H expandA N B hN
  have h3 := (hu H expandA N L _ h2 hL).2
  dsimp only at h1 h3 ⊢
  generalize (N : ℝ) / 2 ^ 2000 = z at *
  generalize (N : ℝ) * L / 2 ^ 25600 = z' at *
  generalize (N : ℝ) / 2 ^ 299 = z'' at *
  linarith
end Gyre.Band.Released
