import Moulin.Proof.Engine.Bridge
import MoulinUnaided.Carries.Proof.Engine.BridgeLaw
import MoulinUnaided.Carries.Proof.Model.Reductions
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Common.Coin Common.Hop
noncomputable section
namespace Moulin.Engine.Bridge
open Classical Finset
open scoped ENNReal
open _root_.Common (ofCoins Tab Two lazy lazyT fixed lazyT_bind lazyT_map lazy_bind lazy_map aside keeps)
open _root_.Common (Nothing Closed odds)
variable {G : Setup} {F : Face G} {α β γ ι Z : Type} {V : Z → Type} {K : After F α} (ρ : Rules G)
  (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
attribute [local irreducible] crs trapdoor answerC answer family elt samples flat each below realC hybridC runsC

theorem law_underC {h} (hh : Hosts K h) (pre : ι → M β) (post : β → Mid F (Crs G × Mode F)) (acc : World G → Prop) (i : ι) :
    fixed (fun _ => ()) ((K.underC ρ pre post acc).run A i) = distM 0 (do
      let b ← pre i; let y ← (lifted K).init
      let r ← (up (post b) >>= fun x => runsC ρ x.1 (upMode x.2) (att A) y.1).serve h y.2
      pure (r.2.2 && decide (acc r.1.2))) := by
  refine (law_on K.ν _ (hostC ρ K) (ending acc K) A).trans ?_
  simp only [play, LawfulMonad.bind_assoc, pure_bind]
  rw [lazy_bind, lazyT_draws, PMF.bind_map, lawM_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [Function.comp_apply, lazy_bind, lawM_bind, show distM 0 (lifted K).init = _ from lawM_step K _ _ _]
  refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
  refine congrArg _ (funext fun y => ?_)
  rw [Function.comp_apply, lazy_bind, serve_bind, LawfulMonad.bind_assoc, lawM_bind, law_up hh]
  refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
  refine congrArg _ (funext fun r => ?_)
  rw [Function.comp_apply, bind_pure_comp, lawM_map]
  unfold runsC
  exact (law_codedC hh ρ r.1.1.1 r.1.1.2 acc (A (y.1.1, r.1.1.1)) _ ((r.1.2, r.2), false)).symm
theorem real_eqC : (K.realC ρ).chance A = chanceC 0 ρ (lifted K) (att A) wins := by
  have h := law_underC ρ A (hosts_around K) (fun _ : Unit => crs) (fun s => pure (s, realC ρ s)) (fun _ => True) ()
  simp only [up_pure, pure_bind, up_realC] at h
  rw [Game.chance, odds, After.realC, h, chanceC, PrM]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  simp only [Upper.play, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem plant_eqC (n x) : fixed (fun _ => ()) ((K.forTrapdoorC ρ n).run A x) = distM 0 (toPlantC ρ (att A) (lifted K) wins n x.1 x.2) := by
  unfold After.forTrapdoorC toPlantC Upper.play
  rw [law_underC ρ A (hosts_around K)]
  simp only [up_bind, up_plant, up_pure, pure_bind, up_realC, LawfulMonad.bind_assoc, bind_map_left]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem solve_eqC (i back) (pre : ι → M (Crs G × Code G)) (x) : fixed (fun _ => ()) ((K.solvingC ρ i back pre).run A x) =
    distM 0 (pre x >>= fun y => solveC ρ (att A) (lifted K) wins i back y.1 y.2) := by
  unfold After.solvingC solveC Upper.play
  rw [law_underC ρ A (hosts_around K)]
  simp only [up_bind, up_plant, up_pure, pure_bind, up_hybridC, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_prop _ _))
theorem plants_eqC : K.trapdoorTermsC ρ A = plantTermC ρ (att A) (lifted K) wins 0 := by
  simp only [After.trapdoorTermsC, plantTermC, learning_eq (plant_eqC ρ A _)]
theorem hides_eqC : K.hidingTermsC ρ A = hideC ρ (att A) (lifted K) wins 0 := by
  unfold After.hidingTermsC hideC
  refine congrArg (· + _) (sum_congr rfl fun i _ => sum_congr rfl fun back _ => ?_)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)) ?_) ?_
  all_goals refine learning_eq fun x => (solve_eqC ρ A i back _ x).trans (congrArg _ ?_)
  · simp only [forCkC, toCkC, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forRkC, toRkC, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forUkC, toUkC, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forSkC, toSkC, LawfulMonad.bind_assoc, pure_bind]; rfl

def simHostC (x : Move F) (t : (Crs G × Trapdoor G) × World G) :
    Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) (x.Reply × (Crs G × Trapdoor G) × World G) :=
  inIdeal ((fun r => (r.1, t.1, r.2)) <$> answerC ρ t.1.1 (hybridC ρ t.1.1 t.1.2 ρ.nb) x t.2)
theorem sim_runC (i : F.I) : (simulatorC ρ).run A i = Prod.fst <$> (inIdeal (do
      let s ← crs; let π ← trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World G))) >>= fun y =>
      (A y.1).serve (simHostC ρ) y.2 >>= fun r => pure r.1).serve (keeps fun _ => pure ()) fun _ => none := rfl
theorem served_serveC (B : Common.Prog (Move F) Move.Reply α) (s : Crs G) (π : Trapdoor G) (v : World G) (w : K.σ) :
    (served K (B.serve (simHostC ρ) ((s, π), v)) w >>= fun r => K.last r.1.1 r.2) =
      B.serve (hostC ρ (closed K)) ((s, hybridC ρ s π ρ.nb), v, w) >>= fun r => ending (fun _ => True) (closed K) r.1 r.2 := by
  induction B generalizing v w with
  | ret a =>
    refine Eq.trans (id_map (K.last a w)).symm ?_
    exact congrArg (· <$> K.last a w) (funext fun b => by simp)
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b v w)
  | ask x k ih =>
    refine (congrArg (· >>= _) (served_bind _ _ w)).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (hostC ρ (closed K) x _) _ _).symm)
    rw [simHostC, served_boxing, hostC, ← bind_pure_comp, ← bind_pure_comp, coins_bind, fserve_bind]
    simp only [LawfulMonad.bind_assoc, coins_pure, fserve_pure, pure_bind]
    exact congrArg _ (funext fun r => ih _ _ _)
theorem boxed_eqC : K.ideal.chance ((simulatorC ρ).run A) = boxedAtC 0 ρ (att A) (lifted K) wins := by
  have h := law_underC (K := closed K) ρ A (hosts_shut K) (fun _ : Unit => pure ()) (fun _ => do
    let s ← crs; let π ← trapdoor; pure (s.withTrapdoor π, hybridC ρ (s.withTrapdoor π) π ρ.nb)) (fun _ => True) ()
  unfold Game.chance odds boxedAtC PrM simC
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on K.ν K.init K.answer K.last _).trans (Eq.trans ?_ (h.trans ?_)))
  · refine Eq.trans ?_ (law_on K.ν _ (hostC ρ (closed K)) (ending (fun _ => True) (closed K)) A).symm
    refine congrArg (lazy K.ν · _) ?_
    refine Eq.trans ?_ (LawfulMonad.bind_assoc K.init _ _).symm
    refine congrArg (K.init >>= ·) (funext fun y => ?_)
    rw [sim_runC, serve_aside, served_bind, served_boxing]
    simp only [served_bind, LawfulMonad.bind_assoc, coins_bind, coins_pure, fserve_bind, fserve_pure, pure_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun π => ?_))
    exact served_serveC ρ _ _ _ _ _
  · simp only [up_bind, up_string, up_plant, up_pure, pure_bind, up_hybridC, LawfulMonad.bind_assoc, serve_bind, serve_map,
      bind_map_left]
    exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
      congrArg pure (and_true' _))

theorem givesC (whole : WholeC) : RealizesC := fun G F α K ρ A hG hρ hK => by
  rw [After.BoundC, real_eqC, plants_eqC, hides_eqC, boxed_eqC]
  exact whole G (more F α) Unit 0 ρ (att A) (lifted K) wins (setting ρ hG hρ hK)
end Moulin.Engine.Bridge
