import Flurry.Proof.HideWorld
import Flurry.Proof.BaseRun
import Common.OracleGames.Statement.Hide
import Common.OracleGames.Statement.Relay
import Common.Dist
import Common.Prog
import Common.Oracle
import Common.Tools.Prog
import Common.MLDSA
import Common.Tools.Mean
import Common.Basic
import Common.OracleGames.Proof.Mean
import Common.Laws
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.Base
/-! # Pairs: the game on pair keys is near the game on the functions of pairs -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

abbrev Fine (E : Event G) : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun f ok _ m K => K.Good ∧ E f ok m
abbrev Keen (E : Event G) : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun f ok _ m K => K.Good ∧ K.Apart ∧ E f ok m
abbrev carrier (E : Event G) := relay plainLaw carried (pure (Mid.empty 0)) (Fine E)
/-- The probability in world b is a mean over the keys of the game on the functions of pairs, read through the map. -/
theorem world (hR : Relays) (E : Event G) (𝒜 : Attacker G) (b : Bool) :
    Hide.chance host b ((carrier E).run (framedBy 𝒜)) (fun a _ => pure a) = (mean (unif (Keys G)) fun s =>
      lazy (bigLaw G) ((game hiddenKeys (pure (.empty 0)) (Fine E) 𝒜).via (go true b s)) (fun _ => none) True).toReal := by
  refine (chance_eq b _ _).trans ?_
  rw [(hR G _ _ _ _ _ plainLaw carried _ _ 𝒜).1]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun s => ?_))
  rw [bind_pure, lazy_under, via_map, lazy_decide, show game carried (pure (.empty 0)) (Fine E) 𝒜 =
    (game hiddenKeys (pure (.empty 0)) (Fine E) 𝒜).via route from (Factored.game_via ..).symm, via_via,
    show (fun z => (route z).via (under (ans b s))) = go true b s from funext (route_go b s)]
theorem fits (hR : Relays) (E : Event G) (𝒜 : Attacker G) {qS qD v} (h : Sends 𝒜 qS qD v) {a c : HCall G → Bool}
    (ha : ∀ p, a (.ask p) = true) : (carrier E).Fits (marks G) a c (framedBy 𝒜) 1 (mine G qS) := by
  refine (hR G _ _ _ _ _ plainLaw carried _ _ 𝒜).2 _ _ 1 qS qD v h fun A => ⟨fun x _ => ?_, fun y _ => ⟨rfl, one_pos, fun _ => trivial⟩,
    fun y _ => ⟨Nat.zero_le _, fun _ => trivial⟩, fun rho x s _ => ?_⟩
  · cases x <;> first | exact ⟨rfl, one_pos, fun _ => trivial⟩ | exact ⟨ha _, one_pos, fun _ => trivial⟩
  · rw [carried, ← Factored.step_via]
    refine calls_route (fun z => ?_) (step_hidden rho A x s)
    rcases z with y | x | _ | _
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases x <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩

/-- A party's call on a pair's key reads that pair's function in world true. -/
theorem hit_own {s : Keys G} {i j : Party G} {x : Paired G} (hx : Names i j x) :
    hitAt s (s (min i j) (max i j)) x = some (min i j, max i j) := by
  cases x with
  | keep l grp r ds F => obtain ⟨rfl, rfl⟩ := hx; simp only [hitAt, min_self, max_self, if_true]
  | _ => simp only [hitAt, hx.1, hx.2, if_true]
theorem uniform_true (A : Mat) (s : Keys G) (g) :
    Uniform (pulled false true s g) (pulled true true s g) (Rekeyed s 0) (logged A) (hiddenKeys A) := by
  have hh (x : GIn G) : pulled false true s g (.inr (.g x)) = pulled true true s g (.inr (.g x)) := by cases x <;> rfl
  refine uniform_logs A (fun _ => rfl) hh fun m i j x hx => alike_key ?_
  by_cases hj : j ∈ G.C
  · rw [show pairKey m s i j = m.named i j from if_pos hj, byPair, if_pos hj]
    exact .up (congrArg PMF.pure (hh _))
  · rw [show pairKey m s i j = s (min i j) (max i j) from if_neg hj, byPair, if_neg hj]
    refine .up (congrArg PMF.pure ?_)
    show (pairSpot (hitAt s _ x) _ x).2 (g (pairSpot (hitAt s _ x) _ x).1) = _
    rw [hit_own hx]; rfl
theorem uniform_self (A : Mat) (s : Keys G) (g) : Uniform g g (Rekeyed s s) (logged A) (logged A) := by
  refine uniform_logs A (fun _ => rfl) (fun _ => rfl) fun m i j x _ => alike_key fun K K' hK F F' hB hF => ?_
  have := Alike.up (S := Rekeyed s s) (g := g) (g' := g) (p := own (.g (.pair (pairKey m s i j) x))) rfl K K' hK F F' hB hF
  obtain ⟨_, rfl⟩ := hK
  exact this
/-- For fixed keys, the keyed game is at most world true. -/
theorem keyed_le (E : Event G) (𝒜 : Attacker G) (s : Keys G) : chance (game logged (pure (.empty s)) (Keen E) 𝒜) ≤
    lazy (bigLaw G) ((game hiddenKeys (pure (.empty 0)) (Fine E) 𝒜).via (go true true s)) (fun _ => none) True := by
  by_cases hs : ∀ i ∉ G.C, ∀ j ∉ G.C, s i i = s j j → i = j
  · rw [chance, ← lazy_go true s, ← mean_ind_true, ← mean_ind_true]
    have (z : Own G ⊕ (Bytes ⊕ Own G)) : Countable (Big G z) := by
      rcases z with x | z
      exacts [inferInstanceAs (Countable x.Ans), inferInstanceAs (Countable (Plain G z))]
    refine averaged _ _ _ _ (bigLaw G) _ _ ind ind fun g => ?_
    show mean _ ind ≤ mean _ ind
    rw [fixed_go, fixed_go, mean_game, mean_game]
    refine mean_mono _ fun A _ => ?_
    rw [mean_pure', mean_pure']
    refine mean_mono _ fun rho _ => (uniform_true A s g).worth rho A (fun f m K K' h => (uniform_true A s g).ends A rho f m K K' ?_ h)
      _ _ _ _ ⟨rfl, rfl⟩
    rintro ok x K _ ⟨_, rfl⟩ h; exact ⟨h.1, h.2.2⟩
  · refine le_trans (chance_le (p' := pure False) 0 0 fun g => ?_) (by simp)
    rw [mean_game]
    refine mean_le _ fun A _ => ?_
    rw [mean_pure']
    refine mean_le _ fun rho _ => le_trans ((uniform_self A s g).worth rho A (fin' := fun _ _ => 0) (fun f m K K' h => ?_)
      _ _ _ (.empty s) ⟨rfl, rfl⟩) ((worth_le _ _ (fun _ _ => le_rfl) _ _).trans zero_le)
    refine (ends_zero (P := fun K : Mid G => K.pair = s) (fun _ _ _ h => h) ?_ f K h.1).le
    rintro f ok x K rfl h; exact hs h.2.1
theorem sharp_eq (E : Event G) (𝒜 : Attacker G) :
    sharp E 𝒜 = mean (unif (Keys G)) fun s => chance (game logged (pure (.empty s)) (Keen E) 𝒜) := by
  show (unif Mat).bind (fun A => (Mid.empty <$> unif (Keys G)).bind fun s =>
    lazy plainLaw (play (logged A) A s 𝒜 (reading (logged A) A (Keen E))) fun _ => none) True =
    mean (unif (Keys G)) fun s => (unif Mat).bind (fun A => (PMF.pure (Mid.empty s)).bind fun s =>
    lazy plainLaw (play (logged A) A s 𝒜 (reading (logged A) A (Keen E))) fun _ => none) True
  simp only [← mean_ind_true, mean_bind, mean_map', mean_pure]
  exact mean_comm ..
end PairHide
open Classical PairHide
theorem pairs (hR : Relays) : Pairs := by
  intro G E 𝒜 qS qD v x e hS hres
  have near := hres _ _ _ _ (carrier E) (fits hR E 𝒜 hS fun _ => rfl) _ _ host (fun a _ => pure a) ok PairHide.hidden
  rw [world hR, world hR] at near
  have no : (mean (unif (Keys G)) fun s => lazy (bigLaw G) ((game hiddenKeys (pure (.empty 0)) (Fine E) 𝒜).via
      (go true false s)) (fun _ => none) True) = mid hiddenKeys E 𝒜 :=
    (mean_congr _ fun s _ => congrFun (congrArg DFunLike.coe (lazy_go false s _)) True).trans (mean_const _ _)
  rw [no] at near
  refine le_trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono ?_ ?_)) near
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => PMF.coe_le_one _ _)
  · rw [sharp_eq]; exact mean_mono _ fun s _ => keyed_le E 𝒜 s
end Flurry
