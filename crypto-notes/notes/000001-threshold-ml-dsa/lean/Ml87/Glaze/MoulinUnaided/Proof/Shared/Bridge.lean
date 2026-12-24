import Ml87.Glaze.Moulin.Proof.Engine.Bridge
import Ml87.Glaze.MoulinUnaided.Proof.Shared.BridgeLaw
-- A copy of `MoulinUnaided.Proof.Shared.Bridge`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Bridge
open Classical Finset
open Moulin.Engine.Bridge
open scoped ENNReal
open _root_.Common (ofCoins Tab Two lazy lazyT fixed lazyT_bind lazyT_map lazy_bind lazy_map aside keeps)
open _root_.Common (Nothing Closed odds)
variable {G : Setup} {F : Face G} {α β γ ι : Type} {K : After F α} (ν : Naming G) (ρ : Rules G)
  (A : F.I × Crs ν.N → Prog (Move F) Move.Reply α)
attribute [local irreducible] crs trapdoors answer family elt samples flat each below real hybrid runs

def att : Adv (more F α) ν Unit := fun i s => coded (A (i, s))
theorem law_under {h} (hh : Hosts K h) (pre : ι → M β) (post : β → Mid F (Crs ν.N × Mode F)) (acc : World G → Prop) (i : ι) :
    fixed (fun _ => ()) ((under ν ρ K pre post acc).run A i) = distM 0 (do
      let b ← pre i; let y ← (lifted K).init
      let r ← (Bridge.up (post b) >>= fun x => runs ν ρ x.1 (upMode x.2) (att ν A) y.1).serve h y.2
      pure (r.2.2 && decide (acc r.1.2))) := by
  refine (law_on K.ν _ (host ν ρ K) (ending ν acc K) A).trans ?_
  simp only [Hop.play, LawfulMonad.bind_assoc, pure_bind]
  rw [lazy_bind, lazyT_draws, PMF.bind_map, lawM_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [Function.comp_apply, lazy_bind, lawM_bind, show distM 0 (lifted K).init = _ from lawM_step K _ _ _]
  refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
  refine congrArg _ (funext fun y => ?_)
  rw [Function.comp_apply, lazy_bind, serve_bind, LawfulMonad.bind_assoc, lawM_bind, law_up hh]
  refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
  refine congrArg _ (funext fun r => ?_)
  rw [Function.comp_apply, bind_pure_comp, lawM_map]
  unfold runs
  exact (law_coded ν ρ r.1.1.2 hh r.1.1.1 acc (A (y.1.1, r.1.1.1)) _ ((r.1.2, r.2), false)).symm
theorem game_eq : (game ν ρ K).chance A = chance ν 0 ρ (att ν A) (lifted K) Bridge.wins := by
  have h := law_under ν ρ A (hosts_around K) (fun _ : Unit => crs) (fun s => pure (s, real ρ)) (fun _ => True) ()
  simp only [up_pure, pure_bind, up_realOn] at h
  rw [Game.chance, odds, game, h, chance, PrM]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  simp only [Upper.play, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem plant_eq (n x) :
    fixed (fun _ => ()) ((forTrapdoor ν ρ K n).run A x) = distM 0 (toPlant ν ρ (att ν A) (lifted K) Bridge.wins n x.1 x.2) := by
  unfold forTrapdoor toPlant Upper.play
  rw [law_under ν ρ A (hosts_around K)]
  simp only [up_bind, up_planting, up_pure, pure_bind, up_realOn, LawfulMonad.bind_assoc, bind_map_left]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem solve_eq (i back) (pre : ι → M (Crs ν.N × Code G)) (x) : fixed (fun _ => ()) ((solving ν ρ K i back pre).run A x) =
    distM 0 (solver ν ρ (att ν A) (lifted K) Bridge.wins i back pre x) := by
  unfold solving solver solve Upper.play
  rw [law_under ν ρ A (hosts_around K)]
  simp only [up_bind, up_planting, up_pure, pure_bind, up_hybridOn, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_prop _ _))
theorem plants_eq : trapdoorTerms ν ρ K A = plantTerm ν 0 ρ (att ν A) (lifted K) Bridge.wins := by
  simp only [trapdoorTerms, plantTerm, learning_eq (plant_eq ν ρ A _)]
theorem hides_eq : hidingTerms ν ρ K A = hide ν 0 ρ (att ν A) (lifted K) Bridge.wins := by
  unfold hidingTerms hide
  refine congrArg (· + _) (sum_congr rfl fun i _ => sum_congr rfl fun back _ => ?_)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)) ?_) ?_
  all_goals exact learning_eq fun x => solve_eq ν ρ A i back _ x

def simHost (x : Move F) (t : (Crs ν.N × Trapdoor ν.N) × World G) :
    Prog (F.Q ⊕ Empty) (Two F.R Nothing) (x.Reply × (Crs ν.N × Trapdoor ν.N) × World G) :=
  inIdeal ((fun r => (r.1, t.1, r.2)) <$> answer ρ (ν.str t.1.1) (hybrid ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb) x t.2)
theorem sim_run (i : F.I) : (simulator ν ρ).run A i = Prod.fst <$> (inIdeal (do
      let s ← crs; let π ← trapdoors ν
      pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World G))) >>= fun y =>
      (A y.1).serve (simHost ν ρ) y.2 >>= fun r => pure r.1).serve (keeps fun _ => pure ()) fun _ => none := rfl
theorem served_serve (B : Prog (Move F) Move.Reply α) (s : Crs ν.N) (π : Trapdoor ν.N) (v : World G) (w : K.σ) :
    (Bridge.served K (B.serve (simHost ν ρ) ((s, π), v)) w >>= fun r => K.last r.1.1 r.2) =
      B.serve (host ν ρ (closed K)) ((s, hybrid ρ (ν.str s) (ν.keys π) ρ.nb), v, w) >>= fun r =>
        ending ν (fun _ => True) (closed K) r.1 r.2 := by
  induction B generalizing v w with
  | ret a =>
    refine Eq.trans (id_map (K.last a w)).symm ?_
    exact congrArg (· <$> K.last a w) (funext fun b => by simp)
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b v w)
  | ask x k ih =>
    refine (congrArg (· >>= _) (served_bind _ _ w)).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (host ν ρ (closed K) x _) _ _).symm)
    rw [simHost, served_boxing, host, ← bind_pure_comp, ← bind_pure_comp, coins_bind, fserve_bind]
    simp only [LawfulMonad.bind_assoc, coins_pure, fserve_pure, pure_bind]
    exact congrArg _ (funext fun r => ih _ _ _)
theorem boxed_eq : K.ideal.chance ((simulator ν ρ).run A) = boxedAt ν 0 ρ (att ν A) (lifted K) Bridge.wins := by
  have h := law_under (K := closed K) ν ρ A (hosts_shut K) (fun _ : Unit => pure ()) (fun _ => do
    let s ← crs; let π ← trapdoors ν
    pure (s.withTrapdoor π, hybrid ρ (ν.str (s.withTrapdoor π)) (ν.keys π) ρ.nb)) (fun _ => True) ()
  unfold Game.chance odds boxedAt PrM sim
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on K.ν K.init K.answer K.last _).trans (Eq.trans ?_ (h.trans ?_)))
  · refine Eq.trans ?_ (law_on K.ν _ (host ν ρ (closed K)) (ending ν (fun _ => True) (closed K)) A).symm
    refine congrArg (lazy K.ν · _) ?_
    refine Eq.trans ?_ (LawfulMonad.bind_assoc K.init _ _).symm
    refine congrArg (K.init >>= ·) (funext fun y => ?_)
    rw [sim_run, serve_aside, served_bind, served_boxing]
    simp only [served_bind, LawfulMonad.bind_assoc, coins_bind, coins_pure, fserve_bind, fserve_pure, pure_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun π => ?_))
    exact served_serve ν ρ _ _ _ _ _
  · simp only [up_bind, up_names, up_planting, up_pure, pure_bind, up_hybridOn, LawfulMonad.bind_assoc, serve_bind, serve_map,
      bind_map_left]
    exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
      congrArg pure (and_true' _))

theorem gives (whole : Whole) : Realizes := fun G F α ν K ρ A hG hν hρ hK => by
  rw [game_eq, plants_eq, hides_eq, boxed_eq]
  exact whole G (more F α) Unit ν 0 ρ (att ν A) (lifted K) Bridge.wins ⟨hν, setting ρ hG hρ hK⟩
end MoulinUnaided.Engine.Shared.Bridge
