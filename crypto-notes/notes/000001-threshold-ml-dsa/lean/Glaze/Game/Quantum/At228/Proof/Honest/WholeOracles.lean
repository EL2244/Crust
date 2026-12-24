import Glaze.Game.Quantum.At228.Proof.Honest.WholeRun
import Glaze.Game.Proof.Honest.WholeOracles
/-! # The honest run over the argument: from tables to random oracles -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Code₂ Cpl Tosses Tossing coinsCode cpl_lazy draws first fixed_drawn fixed_each fixed_lastCode fixed_renamed fixed_seedCode lastCode lawWith_serve' laws laws₂ lazy_after lazy_congr_fixed lazy_lifted lazy_renamed lazy_tossed leafAt only_all only_bind only_call only_every only_map only_pure only_via pairOf reads_fixed restrict_each runCode seedCode signed_congr tail tossCalls)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (draw)
end Glaze.Game.At228.Run.Cpl
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α : Type}

def into₃ : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ := Sum.map id .inl
def back₃ : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₃ Γ (into₃ y) → Hashes₂ Γ y | .inl _, v => v | .inr _, v => v
def raised (p : Code₂ Γ α) : Code₄ Γ α := p.via fun y => back₃ y <$> call (R := Hashes₃ Γ) (into₃ y)
def argued (p : Code₃ Γ α) : Code₄ Γ α :=
  p.via fun z => (fun v : Hashes₃ Γ (.inr (.inr z)) => (v : z.Ans)) <$> call (R := Hashes₃ Γ) (.inr (.inr z))
theorem fixed_raised (G : Table₄ Γ) (p : Code₂ Γ α) : fixed G (raised p) = fixed G.two p :=
  (fixed_renamed into₃ back₃ G p).trans (congrArg (fixed · p) (funext fun y => by cases y <;> rfl))
theorem fixed_argued (G : Table₄ Γ) (p : Code₃ Γ α) : fixed G (argued p) = fixed G.three p :=
  fixed_renamed (V' := Hashes₃ Γ) (fun z => .inr (.inr z)) (fun _ v => v) G p
theorem lazy_raised (p : Code₂ Γ α) (T) : lazy laws₃ (raised p) T = lazy laws₂ p fun y => (T (into₃ y)).map (back₃ y) := by
  refine lazy_renamed laws₂ (e := into₃) (Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩) back₃ ?_ p T
  rintro (_ | _ | _)
  exacts [(PMF.map_id (Common.unif Out)).symm, (PMF.map_id (Ora.law _)).symm, (PMF.map_id (Ora₂.law _)).symm]
def Tossing₃ : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Prop | .inr (.inl y) => Tossing (.inr y) | _ => False

variable (J : Job Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (last : Party Γ.ρ) (x : Fin (J.B * Γ.ρ.K) → Coin)
def drawCode (i : Party Γ.ρ) : Code₄ Γ (Draw₃ J) := raised (coinsCode J K last x i) >>= fun coins =>
  .draw (each _ fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d J.S i))) fun e => argued (commitPool J.id i J.B (leafAt coins e)) >>= fun m =>
    .draw (Common.unif B32) fun s => .draw (Common.unif B32) fun s' => .ret (e, m, s, s')
def drawsCode : Code₄ Γ (J.S → Draw₃ J) := (fun a (i : J.S) => a i) <$> each _ fun i =>
  if i ∈ J.S then drawCode J d K last x i else pure (Classical.arbitrary _)
theorem fixed_drawsCode (G : Table₄ Γ) : fixed G (drawsCode J d K last x) = pi fun i : J.S => draws₃ G J d (coinsAt G J K last x i) i := by
  have coins (i) : fixed G.two (coinsCode J K last x i) = .pure (coinsAt G J K last x i) := by
    have r := reads_fixed G.two
    refine r.bind (r.each fun n => r.members (v := fun l => G.two.G (.pads (pairOf K i l) J.id (min i l) (max i l) n)) fun _ _ => rfl) ?_
    simp only [signed_congr, dite_eq_ite]
    rfl
  rw [drawsCode, fixed_map, fixed_each, ← restrict_each J.S _ (.pure (Classical.arbitrary _))]
  refine congrArg (fun q => PMF.map _ (each _ q)) (funext fun i => ?_)
  split_ifs
  · simp only [drawCode, fixed, fixed_bind, fixed_raised, fixed_argued, coins, PMF.pure_bind]
    rfl
  · rfl
theorem only_drawsCode : Only (¬ Tossing₃ ·) (drawsCode J d K last x) := by
  refine only_map (only_every fun i => ?_)
  split_ifs
  swap; · trivial
  unfold drawCode raised argued coinsCode
  refine only_bind (only_via (P := (¬ Tossing ·)) (only_bind (only_every fun _ => only_every fun _ => ?_) fun _ => only_pure) ?_) fun _ _ _ =>
    only_bind (only_via (only_all _) fun _ _ => only_map (only_call id)) fun _ _ _ _ _ => trivial
  · split_ifs
    exacts [only_call id, trivial]
  · rintro (_ | _) h <;> exact only_map (only_call h)
/-- The run with no parties, where `toss` gives the twists for a seed. -/
def runCode₃ (toss : Dig → Code₂ Γ (Tosses J)) : Code₄ Γ (Public × Option Sig) :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d => .draw (Common.unif _) fun K =>
    .draw (each _ fun _ => Γ.ρ.values) fun x => drawsCode J d K last x >>= fun y => raised <|
      seedCode J (a, image a.2 d.secret) (fun i => rooted (y i)) >>= fun seed =>
        toss seed >>= lastCode J (a, image a.2 d.secret) d 0 x fun i => rooted (y i)
theorem fixed_called₃ (G : Table₄ Γ) : fixed G (runCode₃ J last (tossCalls J)) = (Common.unif (Rho × Mat)).bind fun a =>
    (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K =>
      (poolAt₃ G J (a, image a.2 d.secret) d K last).map ((a, image a.2 d.secret), ·) := by
  obtain ⟨f, hf⟩ : ∃ f : Dig → Fin (J.B * Γ.ρ.K) × Party Γ.ρ → Twist Γ.R, ∀ s x, f s x = G.two.G (.tossOut s x.2 x.1) := ⟨_, fun _ _ => rfl⟩
  have e (seed) : fixed G.two (tossCalls J seed) = .pure fun m => f seed (finProdFinEquiv.symm m) :=
    (reads_fixed G.two).each fun _ => by rw [hf]; rfl
  simp only [runCode₃, fixed, fixed_bind, fixed_raised, fixed_drawsCode, fixed_seedCode, e, PMF.pure_bind, fixed_lastCode,
    Equiv.symm_apply_apply, poolAt₃, PMF.map_bind]
  simp only [hf]
  rfl
theorem fixed_drawn₃ (G : Table₄ Γ) (l : PMF (Tosses J)) :
    fixed G (runCode₃ J last fun _ => sample l) = fixed G.two (runCode J 0 fun _ => sample l) := by
  simp only [runCode₃, runCode, fixed, fixed_bind, fixed_raised, fixed_drawsCode, fixed_seedCode, PMF.pure_bind, fixed_lastCode]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => .trans (congrArg _ (funext fun K => ?_)) (PMF.bind_const ..)))
  refine congrArg _ (funext fun x => ?_)
  have first : ((pi fun i : J.S => draws₃ G J d (coinsAt G J K last x i) i).map fun y i => (y i).1) =
      (pi fun i : J.S => draws J d i).map fun y i => (y i).1 := by
    rw [← pi_map, ← pi_map]
    simp only [draws₃, draws, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const]
  have := congrArg (PMF.bind · fun e => (fixed G.two (sample l)).bind fun w => (if ∀ i n, (e i n).1.Fits then
    tail J (a, image a.2 d.secret) d G.two.low e (fun n i => w (finProdFinEquiv (n, i))) fun n => (x n).1 + (0 : ℤ) else .pure none).map
      ((a, image a.2 d.secret), ·)) first
  simp only [PMF.bind_map] at this
  exact this
theorem lazy_called₃ : lazy laws₃ (runCode₃ J last (tossCalls J)) (fun _ => none) =
    lazy laws₃ (runCode₃ J last fun _ => sample (each _ fun _ => Γ.R.twist)) fun _ => none := by
  simp only [runCode₃, lazy]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun K =>
    congrArg (PMF.bind _) (funext fun x => lazy_after _ (only_drawsCode J d K last x) (fun y T hT => ?_) fun _ _ => rfl))))
  rw [lazy_raised, lazy_raised]
  refine lazy_tossed J _ d 0 x _ ?_
  rintro (_ | z) h
  exacts [h.elim, congrArg (Option.map _) (hT (.inr (.inl z)) h)]
theorem lazy_plain₃ (some : J.S.Nonempty) : lazy laws₃ (runCode₃ J last (tossCalls J)) (fun _ => none) = lazy laws J.plain fun _ => none :=
  (lazy_called₃ J last).trans ((lazy_congr_fixed laws₃ fun G : Table₄ Γ => (fixed_drawn₃ J last G _).trans
    ((fixed_drawn J some G.two 0).trans (fixed_raised G _).symm)).trans ((lazy_raised ..).trans (lazy_lifted _)))
variable {J last} {bad : Party Γ.ρ → Prop}
/-- At a table in the supports, the run gives the result of the run with no parties unless the flag is set. -/
theorem flagged_cpl (complete : Complete) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (size : #J.S = Γ.ρ.T) (few : J.B * Γ.ρ.K < 2 ^ 16)
    (ls : Γ.Δ.listed J.S) (hl : last ∈ J.S) (good : ¬ bad last) (G : Table₄ Γ) (sup : ∀ y, G y ∈ (laws₃ y).support) :
    Cpl (fun r o => (r.2 ∧ ¬ Works G.three) ∨ r.1 = o) (fixed G (flagged J last bad)) (fixed G (runCode₃ J last (tossCalls J))) := by
  rw [fixed_flagged, fixed_called₃]
  change Cpl _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine Cpl.draw _ fun a _ => Cpl.draw _ fun d _ => Cpl.draw _ fun K _ => ?_
  rw [lead₃, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
  exact Coupled.map ((lead₃_cpl complete row tame sup size few ls hl good).imp fun _ _ e => e.imp_right (congrArg _))
theorem runs₃_of_complete (complete : Complete) (rare : FlagRare) : Runs₃ := runs₃_of_cpl rare fun _ J last _ row tame size few ls hl good =>
  by
    rw [← lazy_plain₃ J last ⟨last, hl⟩]
    exact cpl_lazy laws₃ fun G sup => (flagged_cpl complete row tame size few ls hl good G sup).imp fun _ _ e => e.imp_left (·.1)

end Glaze.Game.At228.Run
