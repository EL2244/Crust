import Gyre.Online.Released.Proof.Search
import Gyre.Online.Released.Proof.Far
import Gyre.Online.Proof.Top
/-! # The chain for released signatures -/
noncomputable section
namespace Gyre.Online.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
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

attribute [local irreducible] run play
theorem game_eq : (World.plain H expandA).Pr (game _ B) = (overRuns H expandA B (won H)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (mean · ind) (law_bind' (run (.plain H expandA) B _ s _) _)).trans ((mean_bind _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (run_eq (last := won H _) H expandA B _ s _)
  refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
  rw [mean_bind, won, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

theorem online_eq : (World.plain H expandA).Pr (Online.game _ true (toOnline _ B)) =
    (overRuns H expandA B fun pk o es => wins H pk true o (logOf es)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ((play_eq H expandA true (toOnline _ B) _ s _).trans ?_)
  exact val_online _ (fun _ _ => rfl) (fun _ _ => rfl) _ []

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

/-- The chance that the distinguisher accepts the widened sample `b`, for one seed and key. -/
def accept (τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) : ℝ≥0∞ :=
  value (planted H a.2 s (.of a (image a.2 s)) τ b) (found a.2 b τ) (B (a, image a.2 s)) []
theorem toSearch_eq (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) : mean (law (toSearch (.plain H expandA) B τ a b)) ind =
    mean Stock.key fun s => mean widening fun e => accept H expandA B τ a s (b + image a.2 e) := by
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => (law_sample_mean _ _ _).trans
    (congrArg _ (funext fun e => ?_))))
  refine (congrArg (mean · ind) (law_bind' (run (.plain H expandA) B _ s _) _)).trans ((mean_bind _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _)))
    ((run_eq (last := found a.2 (b + image a.2 e) τ) H expandA B _ s _).trans ?_)
  unfold accept
  congr 1
  funext j d m
  unfold planted real
  split_ifs
  · exact law_map _ _
  · rfl

theorem hit_bound (hw : Widens) (τ : ℕ) : (overRuns H expandA B fun _ => hit τ).toReal ≤
    (World.plain H expandA).mlwe65 (toSearch _ B τ) + 1 / 2 ^ 13000 := by
  let T := overKeys expandA fun a s => mean masks fun m => accept H expandA B τ a s (maskSample a.2 m)
  let U := mean (unif Rho) fun rho => mean Stock.key fun s => mean widening fun e => mean (unif (Vec 6 Fq)) fun b =>
    accept H expandA B τ (rho, expandA rho) s (b + image (expandA rho) e)
  have e : (World.plain H expandA).mlwe65 (toSearch _ B τ) = T.toReal - U.toReal := by
    refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
    · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
      refine (law_sample_mean _ _ _).trans ?_
      refine (congrArg _ (funext fun s' => toSearch_eq H expandA B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
      refine congrArg _ (funext fun s => ?_)
      have := congrArg (mean · (accept H expandA B τ (rho, expandA rho) s)) (hw (expandA rho))
      simpa only [mean_bind, mean_map] using this
    · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
      refine (law_sample_mean _ _ _).trans ?_
      refine (congrArg _ (funext fun b => toSearch_eq H expandA B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
      exact congrArg _ (funext fun s => mean_comm _ _ _)
  have h1 : (overRuns H expandA B fun _ => hit τ) ≤ T :=
    mean_mono _ fun rho _ => mean_mono _ fun s _ => hit_le H _ s _ _ [] (Nat.zero_le _)
  have t1 : T ≤ 1 := overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => value_le (fun _ _ => ind_le_one _) _ _
  have h2 : U ≤ 2⁻¹ ^ 13000 := mean_le _ fun rho _ => mean_le _ fun s _ => mean_le _ fun e _ =>
    (mean_mono _ fun b _ => value_le (fun o es => ind_mono fun ⟨x, _, _, hx⟩ => ⟨_, hx⟩) _ _).trans (far _ _)
  generalize 13000 = k at h2 ⊢
  have r1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top t1) h1
  have r2 := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h2
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, ← one_div] at r2
  linarith

theorem reduces_of (hw : Widens) : Reduces := by
  intro H expandA N B hN
  refine ⟨?_, fun pk => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x xs => ?_) (hN pk) _).mono (one_mul N).le)⟩
  · have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 := fin (overRuns_le_one H expandA B fun pk o es => wins_le_one H pk true o (logOf es))
    have a2 (τ) := fin (overRuns_le_one H expandA B (last := fun _ => hit τ) fun _ _ _ => ind_le_one _)
    have a3 := ENNReal.sum_ne_top.2 fun τ (_ : τ ∈ range N) => a2 τ
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a1, a3⟩) (split H expandA B hN)
    rw [ENNReal.toReal_add a1 a3, ENNReal.toReal_sum fun τ _ => a2 τ] at h
    have s := sum_le_sum fun τ (_ : τ ∈ range N) => hit_bound H expandA B hw τ
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div] at s
    rw [game_eq, online_eq]
    generalize (N : ℝ) / 2 ^ 13000 = z at *
    linarith
  · rcases x with y | x | i
    · exact y.elim
    · exact Prog.Calls.map (Prog.Calls.call _)
    · trivial

theorem unforgeable_of (hr : Reduces) (hu : Online.Unforgeable) : Unforgeable := by
  intro H expandA N L B hN hL
  obtain ⟨h1, h2⟩ := hr H expandA N B hN
  have h3 := (hu H expandA N L _ h2 hL).2
  dsimp only at h1 h3 ⊢
  rw [sum_add_distrib]
  generalize (N : ℝ) / 2 ^ 13000 = z at *
  generalize (N : ℝ) * L / 2 ^ 25600 = z' at *
  generalize (N : ℝ) / 2 ^ 299 = z'' at *
  linarith
end Gyre.Online.Released
