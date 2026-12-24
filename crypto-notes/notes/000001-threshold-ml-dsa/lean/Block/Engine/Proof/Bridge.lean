import Block.Engine.Proof.BridgeLaw
import Moulin.Proof.Engine.Bridge
open Common Common.Coin Common.Hop
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Bridge.and_prop Bridge.and_true' Bridge.coins_bind Bridge.coins_pure Bridge.fserve_bind
  Bridge.fserve_pure Bridge.law_on Bridge.lazyT_draws Bridge.learning_eq)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Bridge
open Classical Finset
open scoped ENNReal
open _root_.Common (ofCoins Tab Two lazy lazyT fixed lazyT_bind lazyT_map lazy_bind lazy_map aside keeps)
open _root_.Common (Nothing Closed odds)
variable {G : Setup} {F : Face G} {α β γ ι Z : Type} {V : Z → Type} {K : After F α} (ρ : Rules G)
  (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
attribute [local irreducible] crs trapdoor answer family elt samples flat each below real hybrid runs

def att : Adv (more F α) Unit := fun i s => coded (A (i, s))
def wins (_ : Unit) (w : (lifted K).σ) : Prop := w.2 = true
theorem law_under {h} (hh : Hosts K h) (pre : ι → M β) (post : β → Mid F (Crs G × Mode F)) (acc : World G → Prop) (i : ι) :
    fixed (fun _ => ()) ((K.under ρ pre post acc).run A i) = distM 0 (do
      let b ← pre i; let y ← (lifted K).init
      let r ← (up (post b) >>= fun x => runs ρ x.1 (upMode x.2) (att A) y.1).serve h y.2
      pure (r.2.2 && decide (acc r.1.2))) := by
  refine (law_on K.ν _ (host ρ K) (ending acc K) A).trans ?_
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
  unfold runs
  exact (law_coded hh ρ r.1.1.1 r.1.1.2 acc (A (y.1.1, r.1.1.1)) _ ((r.1.2, r.2), false)).symm
theorem real_eq : (K.real ρ).chance A = chance 0 ρ (lifted K) (att A) wins := by
  have h := law_under ρ A (hosts_around K) (fun _ : Unit => crs) (fun s => pure (s, real ρ s)) (fun _ => True) ()
  simp only [up_pure, pure_bind, up_real] at h
  rw [Game.chance, odds, After.real, h, chance, PrM]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  simp only [Upper.play, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem plant_eq (n x) : fixed (fun _ => ()) ((K.forTrapdoor ρ n).run A x) = distM 0 (toPlant ρ (att A) (lifted K) wins n x.1 x.2) := by
  unfold After.forTrapdoor toPlant Upper.play
  rw [law_under ρ A (hosts_around K)]
  simp only [up_bind, up_plant, up_pure, pure_bind, up_real, LawfulMonad.bind_assoc, bind_map_left]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_true' _))
theorem solve_eq (i back) (pre : ι → M (Crs G × Code G)) (x) : fixed (fun _ => ()) ((K.solving ρ i back pre).run A x) =
    distM 0 (pre x >>= fun y => solve ρ (att A) (lifted K) wins i back y.1 y.2) := by
  unfold After.solving solve Upper.play
  rw [law_under ρ A (hosts_around K)]
  simp only [up_bind, up_plant, up_pure, pure_bind, up_hybrid, LawfulMonad.bind_assoc]
  exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (and_prop _ _))
theorem plants_eq : K.trapdoorTerms ρ A = plantTerm ρ (att A) (lifted K) wins 0 := by
  simp only [After.trapdoorTerms, plantTerm, learning_eq (plant_eq ρ A _)]
theorem hides_eq : K.hidingTerms ρ A = hide ρ (att A) (lifted K) wins 0 := by
  unfold After.hidingTerms hide
  refine congrArg (· + _) (sum_congr rfl fun i _ => sum_congr rfl fun back _ => ?_)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)) ?_) ?_
  all_goals refine learning_eq fun x => (solve_eq ρ A i back _ x).trans (congrArg _ ?_)
  · simp only [forCk, toCk, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forRk, toRk, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forUk, toUk, LawfulMonad.bind_assoc, pure_bind]; rfl
  · simp only [forSk, toSk, LawfulMonad.bind_assoc, pure_bind]; rfl

def simHost (x : Move F) (t : (Crs G × Trapdoor G) × World G) :
    Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) (x.Reply × (Crs G × Trapdoor G) × World G) :=
  inIdeal ((fun r => (r.1, t.1, r.2)) <$> answer ρ t.1.1 (hybrid ρ t.1.1 t.1.2 ρ.nb) x t.2)
theorem sim_run (i : F.I) : (simulator ρ).run A i = Prod.fst <$> (inIdeal (do
      let s ← crs; let π ← trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World G))) >>= fun y =>
      (A y.1).serve (simHost ρ) y.2 >>= fun r => pure r.1).serve (keeps fun _ => pure ()) fun _ => none := rfl
def served (K : After F α) (p : Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) β) (w : K.σ) : Common.Prog K.Z K.V (β × K.σ) :=
  p.serve (fun | .inl x, w => K.answer x w | .inr e, _ => e.elim) w
theorem serve_aside (p : Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) β) (w : K.σ) (T) :
    ((Prod.fst <$> p.serve (keeps fun _ => pure ()) T).serve K.answer w) = served K p w := by
  induction p generalizing w with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b w)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (Common.Prog.bind _) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem served_bind (p : Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) β) (f : β → Common.Prog _ (Two F.R Nothing) γ) (w : K.σ) :
    served K (p >>= f) w = served K p w >>= fun r => served K (f r.1) r.2 := fserve_bind _ p f w
theorem served_boxing (p : Mid F β) (w : K.σ) : served K (inIdeal p) w = (ofCoins p).serve (closed K).around w := by
  induction p generalizing w with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext fun i => ih i w)
  | ask x k ih =>
    cases x with
    | base y => exact congrArg (Common.Prog.bind _) (funext fun r => ih r.1 r.2)
    | draw e l => exact congrArg (Prog.draw _) (funext fun z => ih z w)
    | enter v e => exact ih none w
theorem served_serve (B : Common.Prog (Move F) Move.Reply α) (s : Crs G) (π : Trapdoor G) (v : World G) (w : K.σ) :
    (served K (B.serve (simHost ρ) ((s, π), v)) w >>= fun r => K.last r.1.1 r.2) =
      B.serve (host ρ (closed K)) ((s, hybrid ρ s π ρ.nb), v, w) >>= fun r => ending (fun _ => True) (closed K) r.1 r.2 := by
  induction B generalizing v w with
  | ret a =>
    refine Eq.trans (id_map (K.last a w)).symm ?_
    exact congrArg (· <$> K.last a w) (funext fun b => by simp)
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b v w)
  | ask x k ih =>
    refine (congrArg (· >>= _) (served_bind _ _ w)).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (host ρ (closed K) x _) _ _).symm)
    rw [simHost, served_boxing, host, ← bind_pure_comp, ← bind_pure_comp, coins_bind, fserve_bind]
    simp only [LawfulMonad.bind_assoc, coins_pure, fserve_pure, pure_bind]
    exact congrArg _ (funext fun r => ih _ _ _)
theorem boxed_eq : K.ideal.chance ((simulator ρ).run A) = boxedAt 0 ρ (att A) (lifted K) wins := by
  have h := law_under (K := closed K) ρ A (hosts_shut K) (fun _ : Unit => pure ()) (fun _ => do
    let s ← crs; let π ← trapdoor; pure (s.withTrapdoor π, hybrid ρ (s.withTrapdoor π) π ρ.nb)) (fun _ => True) ()
  unfold Game.chance odds boxedAt PrM sim
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on K.ν K.init K.answer K.last _).trans (Eq.trans ?_ (h.trans ?_)))
  · refine Eq.trans ?_ (law_on K.ν _ (host ρ (closed K)) (ending (fun _ => True) (closed K)) A).symm
    refine congrArg (lazy K.ν · _) ?_
    refine Eq.trans ?_ (LawfulMonad.bind_assoc K.init _ _).symm
    refine congrArg (K.init >>= ·) (funext fun y => ?_)
    rw [sim_run, serve_aside, served_bind, served_boxing]
    simp only [served_bind, LawfulMonad.bind_assoc, coins_bind, coins_pure, fserve_bind, fserve_pure, pure_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun π => ?_))
    exact served_serve ρ _ _ _ _ _
  · simp only [up_bind, up_string, up_plant, up_pure, pure_bind, up_hybrid, LawfulMonad.bind_assoc, serve_bind, serve_map,
      bind_map_left]
    exact congrArg _ (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
      congrArg pure (and_true' _))

theorem setting (hG : G.Ok) (hρ : ρ.Ok) (hK : K.IdealRules ρ.lay) : Setting 0 ρ (lifted K) wins := by
  obtain ⟨base, coins, takes, L, hl⟩ := hK
  have box {γ : Type} (p : Coin.Prog F.Q F.R γ) (w : St K) : distM 0 ((rename p).serve (lifted K).answer w) =
      (distM 0 (p.serve K.upper.answer w.1)).map fun r => (r.1, r.2, w.2) := by
    induction p generalizing w with
    | ret b => exact (PMF.pure_map (fun r : γ × K.σ × Tab K.V => (r.1, r.2, w.2)) (b, w.1)).symm
    | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i w)).trans (PMF.map_bind _ _ _).symm
    | ask x k ih =>
      refine (lawM_bind _ _ _).trans (Eq.trans ?_ (congrArg _ (lawM_bind _ _ _)).symm)
      rw [show distM 0 ((lifted K).answer (.inl x) w) = _ from lawM_map _ _ _, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ _)
  have ent (v e w) : distM 0 ((lifted K).enter v e w) = (distM 0 (K.upper.enter v e w.1)).map fun r => (r.1, r.2, w.2) :=
    lawM_map _ _ _
  refine ⟨hG, hρ, (base ·.1.1), fun w c => ((coins w.1.1 c, w.1.2), w.2), (takes · ·.1.1), ⟨fun w c => ?_, fun r hr => ?_,
    fun x w c hx => ?_, fun v e w c => ?_, fun v e w => ?_, fun r v w => ?_, fun v a u out w h1 h2 h3 h4 h5 h6 => ?_,
    fun v a u out w ht => ?_, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => .rfl⟩
  · obtain ⟨a, b, c', d⟩ := L.set w.1 c
    exact ⟨a, fun c'' => congrArg (·, w.2) (b c''), congrArg (·, w.2) c', d⟩
  · rw [show distM 0 (lifted K).init = _ from lawM_map _ _ _] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact L.init r' hr'
  · rcases x with x | μ | a
    · refine (lawM_map _ _ _).trans ?_
      rw [L.outer x w.1 c hx, show distM 0 ((lifted K).answer (.inl x) w) = _ from lawM_map _ _ _, PMF.map_comp, PMF.map_comp]; rfl
    · rw [show distM 0 ((lifted K).answer (.inr (.inl μ)) w) = _ from lawM_map _ _ _, PMF.map_comp]; exact lawM_map _ _ _
    · rw [show distM 0 ((lifted K).answer (.inr (.inr a)) w) = _ from lawM_map _ _ _, PMF.map_comp, ← hl a w.1.1 c]
      exact lawM_map _ _ _
  · rw [ent, L.enter v e w.1 c, PMF.map_comp]
    refine Eq.symm ((congrArg _ (ent v e w)).trans ((PMF.map_comp _ _ _).trans ?_))
    rfl
  · refine ⟨fun h => ?_, fun h r hr => ?_⟩
    · rw [ent, (L.fits v e w.1).1 h, PMF.pure_map]; rfl
    · rw [ent] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (L.fits v e w.1).2 h r' hr'
  · refine (box _ w).trans ?_
    rw [L.toss r v w.1]
    split_ifs
    · exact PMF.map_comp _ _ _
    · exact PMF.pure_map _ _
  · refine (box _ w).trans ?_
    rw [L.gate v a u out w.1 h1 h2 h3 h4 h5 h6, PMF.map_bind]
    exact congrArg _ (funext fun u' => (ent _ _ _).symm)
  · refine (box _ w).trans ?_
    rw [L.refuse v a u out w.1 ht, PMF.pure_map]; rfl
  · exact congrArg (_ <$> ·) (L.honest v w.1 e e' h1 h2 h3 h4)
theorem gives (whole : Whole) : Realizes := fun G F α K ρ A hG hρ hK => by
  rw [After.Bound, real_eq, plants_eq, hides_eq, boxed_eq]
  exact whole G (more F α) Unit 0 ρ (att A) (lifted K) wins (setting ρ hG hρ hK)
end MoulinBlock.Engine.Bridge
