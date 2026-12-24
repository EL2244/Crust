import Ml87.Glaze.Groups.Proof.Runs.Direct
import Ml87.Glaze.Groups.Proof.Runs.Rounds
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Drawn` for keys on small groups.
/-! # The honest run over the argument: from tables to random oracles -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X α : Type} (R : Rig Γ X) (x₀ : X) (τ : Testing) (J : Job Γ) (last : Party Γ.ρ)

/-- The entries do not depend on the host. -/
theorem drawAll_entries (d coins) : (drawAll R J d coins x₀).map (fun y i => (y i).1) = entries J d := by
  rw [entries, ← restrict_each J.S _ (.pure (Classical.arbitrary (Draw₃ J)).1), drawAll, PMF.map_comp]
  refine Cpl.map_eq ((cpl_each (drawStep R J d coins) _ (fun _ _ => True) (fun _ a y _ => y.1 = a) (fun _ => True) (fun _ _ _ => True) (fun i x _ _ => ?_)
    (fun _ _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ _ => id) trivial fun _ => trivial).imp fun _ _ e => funext fun i => e.1 i)
  unfold drawStep
  split_ifs
  · refine (Cpl.self _).bind_left fun e _ h => fun F F' _ hF => ?_
    rw [one_mul, add_zero, mean_pure]
    refine mean_le _ fun r hr => hF _ _ ?_
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
    exact ⟨h.1, trivial, trivial⟩
  · exact Coupled.pure ⟨rfl, trivial, trivial⟩
def coinsCode (K : Party Γ.ρ → Party Γ.ρ → B32) (x : ℕ → Quartet) (i : Party Γ.ρ) : Code₂ Γ (ℕ → Quartet) :=
  (fun r => (sessionOf J last ∅ none fun _ => none).share x i + padWith 0 fun q => signed J.S i (r q)) <$>
    each J.B.quartets fun q => forMembers (J.S.erase i) 0 fun l => askPool (.pads (K (min i l) (max i l)) J.id (min i l) (max i l) q)
theorem fixed_coinsCode (g : Table₂ Γ) (K x) : fixed g (each _ (coinsCode J last K x)) = .pure (coins₃ g J K last x) := (reads_fixed g).each fun i => by
  have r := reads_fixed g
  refine (r.map _ (r.each fun q => reads_members r (v := fun l => g.G (.pads (K (min i l) (max i l)) J.id (min i l) (max i l) q)) fun _ _ => rfl)).trans ?_
  simp only [signed_ite]
  rfl
theorem only_coinsCode (K x) : Only (¬ ∃ n, Tossing n ·) (each _ (coinsCode J last K x)) := only_loop fun i => only_bind (only_loop fun q => only_loop fun l => by
  split_ifs
  exacts [⟨fun h => h.choose_spec, fun _ => trivial⟩, trivial]) fun _ => trivial
/-- The run with no parties, where the host gives the nodes. -/
def runCode₃ (toss : (Columns → Spins J → Code₂ Γ (Public × Option Sig)) → Dig → Code₂ Γ (Public × Option Sig)) : Code₂ Γ (Public × Option Sig) :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d => .draw (Common.unif _) fun K => .draw (each _ fun _ => J.B.line.quartet) fun x : Values J =>
    each _ (coinsCode J last K (padWith 0 x)) >>= fun coins => .draw (drawAll R J d coins x₀) fun y => let k : Public := (a, image a.2 d.secret)
      seedCode J k (fun i => rooted J (y i)) >>= toss fun lam ω => lifted ((k, ·) <$> lastCode J k d (fun _ => τ) false 0 x (fun i => rooted J (y i)) lam ω)
theorem fixed_called₃ (g : Table₂ Γ) : fixed g (runCode₃ R x₀ τ J last (tossCalls J)) =
    (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K => let k : Public := (a, image a.2 d.secret)
      ((each _ fun _ => J.B.line.quartet).bind fun x : Values J => (drawAll R J d (coins₃ g J K last (padWith 0 x)) x₀).bind fun y =>
        afterDraws J k d (fun _ => τ) false 0 g x fun i => rooted J (y i)).map (k, ·) := by
  simp only [runCode₃, fixed, Witness.fixed_bind, fixed_coinsCode, fixed_seedCode, PMF.pure_bind, PMF.map_bind, fixed_tossCalls, fixed_keyed, afterDraws]
theorem fixed_drawn₃ (g : Table₂ Γ) : fixed g (runCode₃ R x₀ τ J last (tossDraws J)) = fixed g (runCode J (fun _ => τ) false 0 (tossDraws J)) := by
  simp only [runCode₃, runCode, tossDraws, fixed, Witness.fixed_bind, fixed_coinsCode, fixed_seedCode, PMF.pure_bind, fixed_keyed]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => .trans (congrArg (PMF.bind _) (funext fun K => ?_)) (PMF.bind_const ..)))
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  have first : (drawAll R J d (coins₃ g J K last (padWith 0 x)) x₀).map (fun y i => (y i).1) = (pi fun i : J.S => draws J d i).map fun y i => (y i).1 := by
    rw [drawAll_entries, ← pi_map]
    simp only [entries, draws, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]
  have := congrArg (PMF.bind · fun e => (Common.unif Columns).bind fun lam => (each _ fun _ => spun _ Γ.R J.B.K).bind fun ω =>
    (lastLaw J (a, image a.2 d.secret) d (fun _ => τ) false 0 (lower g) x (fun i => (e i, 0)) lam ω).map ((a, image a.2 d.secret), ·)) first
  simp only [PMF.bind_map] at this
  exact this
variable {J}
/-- **The run with no parties is the plain experiment.** -/
theorem lazy_plain₃ {r Qa Qs} (sound : Γ.Sound r) (fits : J.Fits Qa Qs) :
    lazy laws₂ (runCode₃ R x₀ τ J last (tossCalls J)) (fun _ => none) = (world Γ).env.law (J.plain fun _ => τ) := by
  have one := law_passing J (fun _ => τ) false 0 (fun _ hd _ => ⟨shorts sound fits hd, .inr (by simp)⟩) (runCode J (fun _ => τ) false 0 (tossCalls J)) fun g => by
    simpa only [Int.cast_zero] using fixed_called J (fun _ => τ) false 0 g
  rw [← one, env₂]
  refine .trans ?_ (Env.law_random laws₂ _).symm
  rw [law_drawn J _ false 0 _ (fixed_called J _ false 0), ← lazy_congr_fixed laws₂ (fixed_drawn₃ R x₀ τ J last)]
  simp only [runCode₃, lazy]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun K => congrArg (PMF.bind _) (funext fun x =>
    lazy_after _ (only_coinsCode J last K _) (fun _ T hT => ?_) fun _ _ => rfl))))
  exact congrArg (PMF.bind _) (funext fun y => lazy_after _ (only_seedCode J _ _)
    (fun seed T hT => lazy_tossCalls J (fun _ _ _ => only_lifted (fun y => by cases y <;> exact id) _) seed hT) hT)
variable {R x₀ τ last}
/-- At a table in the supports, the run on the uses gives the result of the run with no parties, until the host is bad. -/
theorem whole_cpl (D : Rigged J τ R) {r Qa Qs bad} (row : Γ.OnLines) (sound : Γ.Sound r) (tame : Tamed Γ.R) (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) (good : ¬ bad last)
    (free : D.toMarks.Fresh J x₀) (g : Table₂ Γ) (sup : ∀ y, g y ∈ (laws₂ y).support) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o) (lawWith (both g R) (wholeCode bad J last) x₀) (fixed g (runCode₃ R x₀ τ J last (tossCalls J))) := by
  rw [law_whole, fixed_called₃]
  exact Cpl.draw _ fun a _ => Cpl.draw _ fun d hd => Cpl.draw _ fun K _ => Coupled.map
    ((lead₃_cpl D row (dealt_of hd) fits some' hl good (fun s i b => tame _ (sup (.inr (.inr (.turn s i b))))) (shorts sound fits hd) free).imp fun _ _ e => e.imp_right (congrArg _))

end Glaze.Game.Joined.Run
