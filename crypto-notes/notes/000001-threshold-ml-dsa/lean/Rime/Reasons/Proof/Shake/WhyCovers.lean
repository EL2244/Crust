import Rime.Proof.Shake.MarkCovers
import Rime.Reasons.Proof.Shake.WhyKeys
import Rime.Reasons.Statement.Shake.Claims
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Shake.Mk
open Rime.Reasons (Why val_attempt val_firstOf)
variable {ρ : Row} {W : World ρ.n} (x : Tests) (C : Whole.Coding (signer ρ W)) (G : (z : Hash) → Ans C.L z)

theorem round_same (p j) (a : Rime.Run (setting ρ W)) (r : Reply ρ W W.identity.Sig) :
    sval C G (roundWhy C (fixedScheme W C.L) p j (roundKeys j) (toRun a) r) =
      (Live.val (tab C G) (roundKeys j a (sameReply r))).bind fun k =>
        Live.val (tab C G) (Rime.Reasons.roundWhy p j k a (sameReply r)) := by
  have plain (a y) : sval C G (up C do Rime.Reasons.roundWhy p j (← roundKeys j a y) a y) =
      (Live.val (tab C G) (roundKeys j a y)).bind fun k => Live.val (tab C G) (Rime.Reasons.roundWhy p j k a y) :=
    (sval_up ..).trans (val_bind ..)
  cases a <;> cases r <;> first | exact plain .. | rfl | skip
  rename_i run rs vw e₁ mine e
  have v (k) : ev G (up C (roundDigest vw k (e k).1) >>= (passes C (fixedScheme W C.L) (p.keys k) "round" · (e k).2)).run =
      Live.val (tab C G) (test (W.identity.verify (p.keys k) (context "round") (Mk.digest (tab C G) vw k (e k).1).bytes (e k).2)) := by
    refine (sval_bind ..).trans ?_
    rw [sval_up, val_round, Option.bind_some, passes, sval_bind, sval_lift, Option.bind_some, sval_up]; rfl
  simp only [roundWhy, toRun, sameReply, roundKeys, Rime.Reasons.roundWhy, sval_bind, sval_lift, Mk.ev_each, v,
    Option.bind_some, sval_up, val_pure, val_firstOf, val_naming, val_unnamed, val_need, val_bind, val_H, Mk.digest]
theorem why_same (y : Move ρ W W.identity.Sig) (t : Model.State ρ W) :
    sval C G (why C (fixedScheme W C.L) y (Mk.above t)) = Live.val (tab C G) (Rime.Reasons.why W.C (sameMove y) t) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := t
  cases y with
  | name p => rfl
  | start j => exact sval_up ..
  | ack j gid => exact sval_up ..
  | request m y => exact sval_up ..
  | deliver m r =>
    simp only [why, whyWith, sameMove, Rime.Reasons.why, Rime.Reasons.whyWith, Mk.above, strip, sval_bind, sval_up, val_bind, val_need,
      List.getElem?_map]
    rcases params with _ | p
    · rfl
    rcases runs[m]? with _ | ⟨j, _ | a⟩
    · rfl
    · rfl
    simp only [Option.map_some, Option.bind_some, round_same]
  | recover j r =>
    simp only [why, whyWith, sameMove, Rime.Reasons.why, Rime.Reasons.whyWith, Mk.above, strip, sval_bind, sval_up, val_bind, val_need,
      sval_lift, val_attempt, Option.bind_some]
    refine Key.bind_eq rfl fun p => Key.bind_eq rfl fun _ => ?_
    have : ev G (unboxed C (fixedScheme W C.L) p j (seed j) r).run = Live.val (tab C G) (Rime.unboxed p (seed j) j (sameRec r)) := by
      refine (sval_bind ..).trans ?_
      rw [check_same, Rime.unboxed, val_bind]
      exact Key.bind_eq rfl fun _ => sval_up ..
    rw [this]; rfl
theorem refuses_same (y : Move ρ W W.identity.Sig) (r) : refuses y (sameBack y r) = Rime.Reasons.refuses (sameMove y) r := by
  cases y <;> first | rfl | exact Option.isNone_map
theorem told_same (y t) : fixed G (answer x C (fixedScheme W C.L) (reasons C (fixedScheme W C.L)) y (Mk.above t)) =
    (fixed (tab C G) (Rime.Reasons.answer (Rime.Reasons.reasons W) x (sameMove y) t)).map
      fun r => ((sameBack y r.1.1, r.1.2), Mk.above r.2) := by
  rw [fixed_told G x _ (still_why (plain C)), answer_same, Rime.Reasons.fixed_told _ _ still_reasons, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply, refuses_same]
  exact congrArg (fun w => ((sameBack y r.1, if Rime.Reasons.refuses (sameMove y) r.1 then w else none), Mk.above r.2)) (why_same C G y t)
theorem covers : Covers := fun ρ W C x k least weak A => by
  rw [Reasons.chance, Rime.Reasons.game, game, chance_on, chance_on]
  have : ∀ z, Countable (Ans C.L z) := fun z => by cases z <;> infer_instance
  have e (G : (z : Hash) → Ans C.L z) : fixed G (play (opening C (fixedScheme W C.L))
      (host x C (fixedScheme W C.L) (reasons C (fixedScheme W C.L))) (final C (fixedScheme W C.L) k least weak) A) true =
      fixed G (play (setup.via (text C)) (Rime.Reasons.host (Rime.Reasons.reasons W) x (full C))
        (fun f s => (Model.final k least weak f s).via (text C)) fun vk => (·, 0) <$> same C A vk) true := by
    refine (Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).trans (Eq.trans ?_ (Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).symm)
    rw [opening_same, fixed_text, avg_map]
    refine congrArg _ (funext fun y => ?_)
    simp only [same, Sim.val_map, val_via, Function.comp_def]
    refine val_lift Mk.above (fun f t => ?_) (fun z t => ?_) _ _
    · rw [final_same, fixed_text]
    · rcases z with z | z
      · symm
        exact (congrArg (PMF.map fun r : Ans C.L z × Model.State ρ W => (r.1, Mk.above r.2)) (PMF.pure_bind (G z, t) PMF.pure)).trans
          (PMF.pure_map _ (G z, t))
      · refine (told_same x C G z t).trans ?_
        rw [Roster.Core.Sim.lawWith_map, Roster.Core.Sim.lawWith_call, PMF.map_comp, ← fixed_text]; rfl
  exact congrArg ENNReal.toReal (le_antisymm (Sim.lazy_mono (law C.L) fun G => (e G).le) (Sim.lazy_mono (law C.L) fun G => (e G).ge))
end Rime.Shake.Reasons
