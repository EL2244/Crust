import Glaze.Game.Quantum.Proof.Sessions.Prices
import Glaze.Game.Quantum.Proof.Sessions.Plan
import Glaze.Game.Main
import JointTest.Quantum.Main
/-! # Sessions against quantum calls: the classical game around the translator ends in key-only forgery -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest
open Finset hiding image
open Sess
open scoped ENNReal
variable {Γ : Setting} {n : Numbers} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {α : Type}

namespace Paid
/-! ## Counts and gains -/
theorem costs_steps {A : Adversary (scheme Γ) α} (h : ∀ x, Law.Calls (· matches .step ..) (A x) n.qM) (b : ℕ) (x) :
    Costs (moveWeight 0 0 b) (A x) (b * n.qM) :=
  (Costs.of_marked (h x) b).of_le fun y => by rcases y with (_ | _) | _ | _ | _ <;> simp [moveWeight]
/-- The calls that filler, translator and the layers below them make of their own. -/
theorem own_above {A : Adversary (scheme Γ) α} (row : Γ.ρ ∈ rows) (h : ∀ x, Law.Calls (· matches .step ..) (A x) n.qM)
    {I G β : Type} {RG : G → Type} {L : Layer (Handed Γ) (Move.Reply (S := scheme Γ)) α I RG β} {c p J a} (hp : p ≤ 1)
    (u : Fund L c p (moveWeight 1 0 (2 ^ 16)) J a) {mark} (e : ∀ y, (mark y).toNat = price c p y) :
    ((plain (filler n C)).comp ((translator U.1 α).comp L)).Own Move.isOracle mark A (a + own n) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have m₁ := Nat.mul_le_mul hN hp
  have m₂ := Nat.mul_le_mul hK hp
  have m₃ := Nat.mul_le_mul hK m₁
  have f := ((flat_filler n C (b := 2 ^ 18) (by simp only [Weights.Under, honest]; ring_nf at *; omega)).comp
    ((flat_translator U.1 α (f := 2 ^ 16) (by simp only [Weights.Under]; ring_nf at *; omega) (by ring_nf at *; omega)).comp u)).own
    (o := Move.isOracle) e fun x => (costs_steps h (2 ^ 18) x).of_le fun y => by rcases y with (_ | _) | _ | _ | _ <;> exact le_rfl
  exact own_mono f (by unfold own; omega)
theorem fund_simulator (row : Γ.ρ ∈ rows) (j : Party Γ.ρ) (p : ℕ) :
    Flat (plain (simulator n U j)) (coreWeight U n.Z 1 0 0) p (moveWeight 1 0 (2 ^ 16)) 0 :=
  flat_simulator n U j (by have := (row_sizes row).1; simp only [Weights.Under, Sess.veiled]; omega)
theorem gained_player {A v} (row : Γ.ρ ∈ rows) (g : Gained n v A) (j : Party Γ.ρ) :
    JointTest.Quantum.Gained (player n C U j A) (atCore n v) n.moves := by
  refine ⟨?_, fun o => ?_⟩
  · have pr := Pass.profile_comp (profile_filler n C) (Pass.profile_comp (profile_translator U.1 _) (profile_simulator n U j))
    have ow := own_above (C := C) (U := U) row g.2.2 zero_le_one (fund_simulator (n := n) (U := U) row j 0).fund (mark := onBelow Sum.isLeft) fun y => by
      rcases y with (_ | _ | ⟨_, x⟩) | _
      any_goals rfl
      cases x <;> rfl
    let k : Public := ((0, 0), 0)
    have := Pass.bounds_layer (L := (plain (filler n C)).comp ((translator U.1 _).comp (plain (simulator n U j))))
      ((⟨(k, 0), []⟩, fun _ => none), { key := k, pair := 0, spare := 0 },
      (k, (deal Γ.ρ).support_nonempty.some, 0), ⟨(k, 0), []⟩, fun _ => {}, {}) pr ow g.2.1
    rwa [composes, composes, run_filler, run_simulator, Nat.zero_add] at this
  · obtain ⟨hK, hT, hm⟩ := row_hidden row
    refine Costs.calls (Costs.of_le (fun x => ?_)
      (((costs_tosses n.Z j hT n.Qa n.Qs _ o).add (costs_stages U n.Z j hK n.Qa n.Qs _ o)).mono ?_))
    · rcases x with x | x | ⟨a, x⟩
      · exact le_rfl
      · exact le_rfl
      · cases x <;> exact le_rfl
    · have e : #U.1ᶜ ≤ 7 := by rw [card_compl, U.2, Fintype.card_fin]; exact hm
      have := Nat.mul_le_mul_right (3 * n.Qa) e
      unfold Numbers.moves; omega
/-- The classical parts are read at a count `q` of their own: all typed calls are those of the reductions. -/
theorem cheap {A q} (row : Γ.ρ ∈ rows) (h : ∀ x, Law.Calls (· matches .step ..) (A x) n.qM) (hq : q + 2 ^ 16 * (n.qM + 1) = own n) :
    Cheap { n with q } U ((translator U.1 _).run (fill (model Γ n.Qa n.Qs) C A)) := fun k d K => by
  obtain ⟨hK, hN⟩ := row_sizes row
  have e := Nat.mul_le_mul hK hN
  have f := (flat_filler n C (h := 0) (o := 0) (b := 2 ^ 17) (by simp [Weights.Under, honest])).run (costs_steps h _)
  rw [run_filler] at f
  refine (Costs.serve (costs_ruling (b := 2 ^ 16) ?_ U _ _ k) ((flat_translator U.1 _ (p := 0) (f := 0) ?_ ?_).run f _) _).mono ?_
  · simp only [Weights.Under]; ring_nf at e ⊢; omega
  · simp [Weights.Under]
  · ring_nf at e ⊢; omega
  · rw [own] at hq; simp only [Numbers.calls]; omega

/-! ## The classical parts -/
variable (n U) (B : Adversary (scheme Γ) (Forgery (types Γ)))
theorem ended_le : ended n U B ≤ cleanWin n U B +
    stopped n U B .coll + stopped n U B .long + stopped n U B .hit + ∑ l ∈ U.1ᶜ, stopped n U B (.fail l) := by
  have e : ∑ c ∈ insert .coll (insert .long (insert .hit (U.1ᶜ.map ⟨Cause.fail, fun _ _ h => Cause.fail.inj h⟩))), stopped n U B c =
      stopped n U B .coll + stopped n U B .long + stopped n U B .hit + ∑ l ∈ U.1ᶜ, stopped n U B (.fail l) := by
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_map, add_assoc, add_assoc]; rfl
  refine le_trans ?_ (le_of_eq ((congrArg (cleanWin n U B + ·) e).trans (by ring)))
  refine pr_split _ (runs_watchedRun n U B) _ (fun c r => r.2.1.stop = some c) fun r h b => ?_
  have none : r.2.1.stop = none := by
    rcases e : r.2.1.stop with _ | c
    · rfl
    · refine absurd e (b c ?_)
      rcases c with _ | _ | _ | l
      any_goals simp
      exact ⟨l, h.2 l e, rfl⟩
  exact .right _ fun ok => .pure fun w => (w.resolve_right (not_not.2 none)).imp_right (⟨·, none⟩)
theorem middle : Middle := middle_of
  (fun m h => by interval_cases m; exacts [saneAt0, saneAt1, saneAt2, saneAt3, saneAt4, saneAt5, saneAt6, saneAt7])
  fun m h => by
    interval_cases m
    exacts [tieAt0, tieAt1, tieAt2, tieAt3, tieAt4, tieAt5_of saneAt0 saneAt1 tieAt0 tieAt1, tieAt6, tieAt7]
/-- Sessions reduce to the game on attempts, for each adversary with few typed calls. -/
theorem ended_core (fit : Γ.Fits n) (ch : Cheap n U B) (j : Party Γ.ρ) : ended n U B ≤
    3 * n.calls ^ 2 / 2 ^ 513 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 + n.Qa * (Γ.ρ.m * n.long) +
    Pr (forging n U B j) + ∑ l ∈ U.1ᶜ, Pr (failing n U B l) := by
  have w : cleanWin n U B ≤ Pr (forging n U B j) + 0 := (lift Γ n U B fit j _ 0 le_rfl).1 fun g => by
    rw [← (plain_holds Γ n U B fit g j).1, ENNReal.ofReal_zero, add_zero]
    refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
    rw [mean_mixed U]
    refine mean_mono _ fun K _ => mean_le _ fun K' _ => (middle Γ n U B fit g j d a K K').1.trans ?_
    exact (late Γ n U B fit g j d a K fun r c => ind (CoreWin U g (keyOf d a).pub r.1 c)).le
  have f (l) : stopped n U B (.fail l) ≤ Pr (failing n U B l) + 0 := (lift Γ n U B fit l _ 0 le_rfl).2 _ fun g => by
    rw [← (plain_holds Γ n U B fit g l).2, ENNReal.ofReal_zero, add_zero]
    refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
    rw [mean_mixed U]
    refine mean_mono _ fun K _ => mean_le _ fun K' _ => (middle Γ n U B fit g l d a K K').2.1.trans ?_
    exact (late Γ n U B fit g l d a K fun _ c => ind (Failed c)).le
  have h : stopped n U B .hit ≤ Pr (pure False) + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 :=
    (lift Γ n U B fit j _ _ (by positivity)).2 _ fun g => by
      refine le_trans (mean_le _ fun a _ => mean_le _ fun d _ => ?_) le_add_self
      rw [mean_mixed U]
      exact mean_le _ fun K _ => (mean_mono _ fun K' _ => (middle Γ n U B fit g j d a K K').2.2).trans
        (Sess.hidden Γ n U B fit ch g j d a K)
  have z : Pr (pure False) = 0 := by
    show ((PMF.pure False : PMF Prop) True).toReal = 0
    simp
  have s := ended_le n U B
  have c := Sess.collides Γ n U B fit ch
  have o := long Γ n U B fit
  have sum := sum_le_sum fun l (_ : l ∈ U.1ᶜ) => f l
  simp only [add_zero] at sum w
  rw [z] at h
  linarith
end Paid

open Paid in
theorem ends : Ends := by
  intro Γ n C U j A v fit sub g
  obtain ⟨heavy, cover, near⟩ := Near.near_all fit.chances fit.covers.1 Γ.heavy fun C h e c a b s f =>
    (fit.covers.2 C h e c a b s f).imp fun _ => And.symm
  let t : (Γ.test U n.Z).Team → (Γ.test U n.Z).Entries → Chal → PMF ((Γ.test U n.Z).Toss × ℤ) :=
    (Setting.test { Γ with heavy } U n.Z).tilted
  obtain ⟨meets, rare⟩ := Prem.premises { Γ with heavy } n U ⟨fit.row, fit.dealer, fit.chances, ⟨fit.covers.1, fun C h e c a b s f =>
    ⟨0, fun x => (cover C h e c a b s f x).trans le_self_add, by simp⟩⟩, fit.order⟩ cover
  replace meets : ((Γ.test U n.Z).retilt t).Meets (Good Γ) (n.figures Γ.ρ.m) := meets
  obtain ⟨bad, rate, card, -⟩ := keys Γ n U fit
  have c := gained_player (C := C) (U := U) fit.row g
  obtain ⟨q, hq⟩ : ∃ q, q + 2 ^ 16 * (n.qM + 1) = own n := ⟨(2 ^ 18 - 2 ^ 16) * (n.qM + 1), by unfold own; omega⟩
  have s : ended n U ((translator U.1 _).run (fill (model Γ n.Qa n.Qs) C A)) ≤
      3 * own n ^ 2 / 2 ^ 513 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * own n / 2 ^ 256 + n.Qa * (Γ.ρ.m * n.long) +
      (Γ.test U n.Z).forgery n.counts (given (keyed Γ.ρ) (Passed Γ)) (player n C U j A) +
      ∑ l ∈ U.1ᶜ, (Γ.test U n.Z).reaches n.counts (given (keyed Γ.ρ) (Passed Γ)) (·.FailedAtPick) (player n C U l A) :=
    hq ▸ ended_core { n with q } U _ ⟨fit.row, fit.dealer, fit.chances, fit.covers, fit.order⟩ (cheap (C := C) fit.row g.2.2 hq) j
  have w := JointTest.Quantum.forges (Γ.test U n.Z) t n.spill (Good Γ) (n.figures Γ.ρ.m) n.counts (keyed Γ.ρ) (Passed Γ) n.R _ _ n.moves meets
    fit.covers.1 (fun _ _ _ _ => near ..) fit.order.2.2 rate (c j)
  have e (l) := (JointTest.Proof.reaches_over t _ _ _).trans (JointTest.Quantum.fails ((Γ.test U n.Z).retilt t) (Good Γ) (n.figures Γ.ρ.m) n.counts
    (given (keyed Γ.ρ) (Passed Γ)) _ _ _ n.moves n.fail meets (JointTest.Quantum.Proof.Gained.over (c l) t) fit.chances.ranges.2.2.1 rare)
  have sum := (sum_le_sum fun l (_ : l ∈ U.1ᶜ) => (e l).trans (add_le_add_left (add_le_add_left bad _) _))
  rw [sum_const, card, nsmul_eq_mul] at sum
  have a0 : n.α ≠ 0 := by have := fit.order.1; positivity
  have pw : Real.exp (n.α * n.price Γ.ρ.m) ^ ((n.Qs : ℝ) / n.α) = Real.exp (n.Qs * n.price Γ.ρ.m) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  simp only [Numbers.figures, Numbers.counts, pw] at w sum
  simp only [bound, Numbers.figures, Numbers.counts, forger, shownDeal] at s w sum ⊢
  clear hq
  nlinarith [w, sum, s, bad]

end Glaze.Game.Quantum.Sessions
