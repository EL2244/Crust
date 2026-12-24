import MoulinMajority.Witness.Controls.GamePass
import MoulinMajority.Witness.PackedControls.GameCoverDrawLaw
open Common.Hop MoulinMajority.Ablation
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC ridC afterW LW WorldAt)
open MoulinMajority.Ablation.Game (stepC)
open scoped ENNReal

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem avg_pbind {α β : Type} (p : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) :
    avg (p.bind f) φ = avg p fun a => avg (f a) φ := avg_bind p f φ

variable (T δ) in
def sDraw (w₀ : World Gc) (v : Party Gc → OutputShares) (lost : Bool) : Uc.σ :=
  (Function.update (Function.update (Function.update (fun _ => none) s0
    (some (outOf w₀ (keptT T δ s0) (ended tc (γT T δ)) v))) s1 (some (outOf w₀ (keptT T δ s1) (ended tc (γT T δ)) v))) s2
    (some (outOf w₀ (keptT T δ s2) (ended tc (γT T δ)) v)), lost)

theorem ready_of {w₀ : World Gc} (hw : WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) {j : Party Gc}
    (hj : j ∈ three) : Ready (T := T) (δ := δ) w₀ j :=
  ⟨hw.run_at (three_hon hj), hw.tags17, hw.tables1 (by omega)⟩

theorem ready_set {w : World Gc} {i j : Party Gc} (hi : i ∈ three) (hj : j ∈ three) (hij : i ≠ j)
    (hr : Ready (T := T) (δ := δ) w j) (a : PrepRun Gc) (p : List (SessionId Gc × (Party Gc → OutputShares))) :
    Ready (T := T) (δ := δ) { w with runs := w.runs.set (num tc i) a, committed := p } j :=
  ⟨by rw [List.getElem?_set_ne (num_ne hi hj hij)]; exact hr.run, hr.tags, hr.tables⟩

theorem outOf_set (w : World Gc) (rs : List (PrepRun Gc)) (a : PrepRun Gc) (κ : PrepResult Gc) (v : Party Gc → OutputShares) :
    outOf { w with runs := rs } a κ v = outOf w a κ v := rfl

theorem worth_draw (hgo : Goes tc (γT T δ) 17) {w₀ : World Gc}
    (hw : WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) :
    Hop.val (stepC bareCopy.mem true Task.plan (μD T δ)) (fun a z => payc a z.2) (finC bareCopy (histT T δ)) (w₀, sc) =
      if ({ w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } : World Gc).Sound Task.plan (keptT T δ s0).transcript then
        avg (({ w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } : World Gc).redraw Task.plan (keptT T δ s0)
          (ended tc (γT T δ))) fun aim => avg (unif (Table Gc)) fun π =>
            payc (guessC bareCopy (histT T δ)) (sDraw T δ w₀ (({ w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } :
              World Gc).added (keptT T δ s0) (ended tc (γT T δ)) aim π) false)
      else payc (guessC bareCopy (histT T δ)) (sDraw T δ w₀ 0 true) := by
  have hk := hubAt18 hgo
  have r0 := ready_of hw s0_three
  have r1 := ready_of hw s1_three
  have r2 := ready_of hw s2_three
  set κ := ended tc (γT T δ)
  set w' : World Gc := { w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } with hw'
  have rest : ∀ (v : Party Gc → OutputShares) (lost : Bool), ∃ W, lawWith (stepC bareCopy.mem true Task.plan (μD T δ))
      (.ask (.reply (num tc s1) (γT T δ 18) (pT T δ 18 s1)) fun _ =>
        .ask (.reply (num tc s2) (γT T δ 18) (pT T δ 18 s2)) fun _ => .ret (guessC bareCopy (histT T δ)))
      ({ w' with committed := [(ridC tc (γT T δ), v)] }, (Function.update (fun _ => none) s0
        (some (outOf w₀ (keptT T δ s0) κ v)), lost)) =
      PMF.pure (guessC bareCopy (histT T δ), (W, sDraw T δ w₀ v lost)) := by
    intro v lost
    have e2 := step_later hgo s1_three { w' with committed := [(ridC tc (γT T δ), v)] }
      ((Function.update (fun _ => none) s0 (some (outOf w₀ (keptT T δ s0) κ v)), lost) : Uc.σ)
      (ready_set s0_three s1_three (by decide) r1 _ _) v rfl
    have n1 : Function.update (fun _ => (none : Option OutputShares)) s0 (some (outOf w₀ (keptT T δ s0) κ v)) s1 = none := by
      rw [Function.update_of_ne (by decide)]
    rw [Walk.lawWith_ask_pure _ e2]
    refine ⟨?W, ?_⟩
    rotate_left
    refine (Walk.lawWith_ask_pure _ (step_later hgo s2_three _ _ ?hr v ?hp)).trans ?_
    case hp => rfl
    case hr => exact ⟨by
        show ((w₀.runs.set (num tc s0) (keptT T δ s0)).set (num tc s1) (keptT T δ s1))[num tc s2]? = _
        rw [List.getElem?_set_ne (num_ne s1_three s2_three (by decide)), List.getElem?_set_ne
          (num_ne s0_three s2_three (by decide))]; exact r2.run, r2.tags, r2.tables⟩
    have n2 : Function.update (Function.update (fun _ => (none : Option OutputShares)) s0 (some (outOf w₀ (keptT T δ s0) κ v))) s1
        (some (outOf w₀ (keptT T δ s1) κ v)) s2 = none := by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp only [n1, n2, if_true, outOf_set]
    rfl
  have lawAsk : ∀ {β : Type} (x : Move Gc) (k : x.Reply → Prog (Move Gc) Move.Reply β) (z : World Gc × Uc.σ),
      lawWith (stepC bareCopy.mem true Task.plan (μD T δ)) (.ask x k) z =
        (stepC bareCopy.mem true Task.plan (μD T δ) x z).bind fun r => lawWith (stepC bareCopy.mem true Task.plan (μD T δ))
          (k r.1) r.2 := fun x k z => rfl
  unfold Hop.val finC
  rw [hk]
  unfold finR
  dsimp only
  rw [lawAsk, step_first hgo w₀ sc r0 hw.passed]
  dsimp only
  have hsc : sc.1 s0 = none := rfl
  by_cases hs : World.Sound Task.plan w' (keptT T δ s0).transcript
  · rw [if_pos hs, if_pos hs]
    refine (congrArg (fun p => avg p _) (PMF.bind_bind _ _ _)).trans ?_
    refine (avg_pbind _ _ _).trans (congrArg _ (funext fun aim => ?_))
    refine (congrArg (fun p => avg p _) (PMF.bind_bind _ _ _)).trans ?_
    refine (avg_pbind _ _ _).trans (congrArg _ (funext fun π => ?_))
    refine (congrArg (fun p => avg p _) (PMF.pure_bind _ _)).trans ?_
    obtain ⟨W, hW⟩ := rest (w'.added (keptT T δ s0) κ aim π) false
    exact (congrArg (fun p => avg p _) hW).trans (Game.avg_pmf_pure _ _)
  · rw [if_neg hs, if_neg hs]
    refine (congrArg (fun p => avg p _) (PMF.pure_bind _ _)).trans ?_
    obtain ⟨W, hW⟩ := rest 0 true
    exact (congrArg (fun p => avg p _) hW).trans (Game.avg_pmf_pure _ _)
end MoulinMajority.Packed.Ablation.Game.Cover
