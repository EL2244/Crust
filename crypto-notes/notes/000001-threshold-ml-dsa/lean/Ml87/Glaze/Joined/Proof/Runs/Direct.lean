import Ml87.Glaze.Joined.Proof.Runs.Hosts
import Ml87.Glaze.Joined.Proof.Runs.Played
import Ml87.Glaze.Joined.Proof.Runs.Split
-- A copy of `Glaze.Joined.Proof.Runs.Direct` at the constants of ML-DSA-87.
/-! # The honest run over the argument: the game is the run on the uses -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α Z : Type} (G : Table₄ Γ) (T : Teller Γ Z)

/-- The answers to the calls of member `i`. -/
def desk₃ (i : Party Γ.ρ) : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Run Γ) → Z → PMF (Two (Hashes₃ Γ) Run.Ans y × Z)
  | .inl y, z => .pure (G y, z) | .inr x, z => T.own i x z
variable {G T} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
theorem desk_proving (p : Code₃ Γ α) (z) : lawWith (desk₃ G T i) (proving p) z = (fixed G.three p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem argue_low (os y) (u : Own × Z) : (under (desk₃ G T i) (argue i os) y u).map (fun r => (r.1, r.2.1, r.2.2, ())) =
    low₃ T G.two (fixedRig G.three) os i y (u.1, u.2, ()) := by
  obtain ⟨⟨kp, o⟩, z⟩ := u
  rcases y with y | y | y
  · rw [Tabled.hash (L := low₃ T G.two (fixedRig G.three) os i)]
    rcases y with y | y <;> simp only [under, argue, lawWith_map, lawWith_call, desk₃, PMF.pure_map] <;> rfl
  · cases y with
    | take => rw [low₃_take]; simp only [under, argue, lawWith_map, lawWith_call, desk₃, PMF.map_comp]; rfl
    | _ => rw [low₃_run _ (by trivial)]; simp only [under, argue, lawWith_map, lawWith_call, desk₃, PMF.map_comp]; rfl
  cases y with
  | commit => rw [low₃_commit]; simp only [under, argue, lawWith_map, desk_proving, fixedRig, PMF.map_comp]; rfl
  | prove r =>
    rw [low₃_prove]; simp only [under, argue, lawWith_map]
    cases kp.2 r.1 <;> simp only [Option.elim, desk_proving, lawWith_pure, fixedRig, Use.code, fixed_checked, PMF.map_comp, PMF.pure_map]
    rfl
  | proveKey r =>
    rw [low₃_proveKey]; simp only [under, argue, lawWith_map]
    cases kp.2 r.1 <;> simp only [Option.elim, desk_proving, lawWith_pure, fixedRig, Use.code, fixed_checked, PMF.map_comp, PMF.pure_map]
    rfl
  | verify r =>
    rw [low₃_verify]; simp only [under, argue]
    cases (os r.2.1).bind Sum.getLeft? <;> simp only [Option.elim, lawWith_map, desk_proving, lawWith_pure, fixedRig, PMF.map_comp, PMF.pure_map]
    rfl
  | verifyKey r =>
    rw [low₃_verifyKey]; simp only [under, argue]
    cases (os r.2.1).bind Sum.getRight? <;> simp only [Option.elim, lawWith_map, desk_proving, lawWith_pure, fixedRig, PMF.map_comp, PMF.pure_map]
    rfl
  | _ => simp only [under, argue, low₃, lowCode, lawWith_pure, PMF.pure_map]
/-- A round over any session. -/
theorem round_upper {S : Session Γ} {T : Teller Γ S.State} (own : T.own = S.own bad) (U x m) (W : Whole (scheme₃ Γ S)) :
    (direct G bad ((scheme₃ Γ S).step · 0) U (.round (x.map id (·, m))) W).map (fun r => (fun i => (r.1 i).map (·.1), fun i => (r.1 i).bind (·.2), r.2.1, r.2.2, ())) =
      upper T U G.two (fixedRig G.three) (.round x) (m, W.1, W.2, ()) := by
  rw [direct, upper, ← each_abs (m := turnAt G bad ((scheme₃ Γ S).step · 0) U (x.map id (·, m))) (fun w => (w.1, w.2, ())) (fun i w => ?_) W, PMF.map_comp]
  · rfl
  unfold turnAt stepBy
  split_ifs
  swap; · exact PMF.pure_map ..
  have e : turn G bad ((scheme₃ Γ S).step · 0) (x.map id (·, m)) i (w.1 i) w.2 =
      (lawWith (desk₃ G T i) (step₃ i 0 (x.map id (·, m)) (w.1 i)) w.2).map fun r => (((r.1.1, []), r.1.2), r.2) := by
    refine (PMF.pure_bind ..).trans ((lawWith_map ..).trans (congrArg _ ((lawWith_via ..).trans (congrArg (lawWith · _ _) (funext₂ ?_)))))
    rintro (y | y) z <;> rw [lawWith_call]
    exacts [(Witness.fixed_map ..).trans (PMF.pure_map ..), (PMF.bind_pure _).trans (by rw [desk₃, own]; rfl)]
  rw [e, move₃, move, ← lawWith_abs (h := under (desk₃ G T i) (argue i (heard m x))) (fun u => (u.1, u.2, ())) (argue_low _) _ (((w.1 i).2, none), w.2), step₃,
    show (x.map id (·, m)).map id (·.1) = x by cases x <;> rfl, show (x.map id (·, m)).elim (fun _ _ => none) (·.2) = heard m x by cases x <;> rfl]
  simp only [lawWith_map, lawWith_serve', PMF.map_comp]
  rfl
theorem opened_upper (S x) (u : Proofs Γ × Whole (scheme₃ Γ (early Γ))) :
    (under (direct G bad ((scheme₃ Γ (early Γ)).step · 0) S) opened x u).map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2, ())) =
      upper (tell bad) S G.two (fixedRig G.three) x (u.1, u.2.1, u.2.2, ()) := by
  obtain ⟨m, W⟩ := u
  rcases x with (y | y) | (y | y) | x
  case round => simp only [under, opened, lawWith_map, lawWith_call, PMF.map_comp]; exact round_upper (S := early Γ) rfl ..
  all_goals simp only [under, opened, upper, lawWith_map, lawWith_call, lawWith_pure, direct, PMF.map_comp, PMF.pure_map]
  iterate 2 rfl
  exact congrArg _ (PMF.bind_pure _)
/-- **The game at a table is the run on the uses.** -/
theorem play_whole (G : Table₄ Γ) {J : Job Γ} {Qa Qs} (fits : J.Fits Qa Qs) (C : Finset (Party Γ.ρ)) (last) :
    fixed G ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ (early Γ) Qa Qs).play C (J.network₃ last)) = fixed G ((wholeCode (· ∈ C) J last).via down) := by
  rw [play₃_direct G fits, fixed_down, law_whole]
  rw [show fixed G (scheme₃ Γ (early Γ)).setup = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K =>
    (PMF.pure fun _ => none).bind fun z => .pure (((a, image a.2 d.secret), d.estimate ∅), seats (a, image a.2 d.secret) d K, z) from rfl]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun K => ?_)))
  have := lawWith_abs (fun u : Proofs Γ × Whole (scheme₃ Γ (early Γ)) => ((u.1, u.2.1, u.2.2, ()) : Stand Γ (Sess Γ) Unit)) (opened_upper (G := G) (bad := (· ∈ C)) J.S)
    (J.lead₂ (τ := realTest) (step := step₂ false) ((a, image a.2 d.secret), d.estimate ∅) last).run (fun _ => none, seats (a, image a.2 d.secret) d K, fun _ => none)
  erw [← this]
  simp only [Job.lead₃, lawWith_map, lawWith_serve', PMF.map_comp]
  rfl

end Glaze.Game.Joined.Run
