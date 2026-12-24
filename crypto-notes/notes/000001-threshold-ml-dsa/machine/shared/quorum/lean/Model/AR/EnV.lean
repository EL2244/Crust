import Model.AR.EnS
import Model.AR.EnB
import Model.AR.Link
/-! The whole game. -/
namespace E2E.AR.En
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type}

variable (c : Cx) (fin : α → Setup → RWorld K → BP K Bool) (G : α → ZS K → Setup → RW K → Rat)
noncomputable def valL (T : Prog (RCmdA K) (RAnsA K) α) (a : ZA K) (x : SB K) : Rat :=
  ((T.via (rctrlA c.cap c.E c.np c.named) a).run (c.sa K) x).E fun r =>
    ((if BorneA r.1.2.U r.1.2.s then fin r.1.1 r.1.2.U r.1.2.s else .ret false).run (c.st K) r.2).E fun u => ind u.1
noncomputable def valR (T : Prog (RCmdA K) (RAnsA K) α) (b : ZS K) (U : Setup) (z : RW K) : Rat :=
  (runA c (T.via (sstepA c.cd c.cap c.E c.np c.nk c.cm c.named) b) U z).E fun r => G r.1.1 r.1.2 r.2.1 r.2.2
theorem valL_ask (q : RCmdA K) (k : RAnsA K → Prog (RCmdA K) (RAnsA K) α) (a : ZA K) (x : SB K) : valL c fin (.ask q k) a x =
    ((rctrlA c.cap c.E c.np c.named a q).run (c.sa K) x).E fun r => valL c fin (k r.1.1) r.1.2 r.2 := by
  simp only [valL, via, E_run_bind]
theorem valR_ask (q : RCmdA K) (k : RAnsA K → Prog (RCmdA K) (RAnsA K) α) (b : ZS K) (U) (z : RW K) : valR c G (.ask q k) b U z =
    (runA c (sstepA c.cd c.cap c.E c.np c.nk c.cm c.named b q) U z).E fun r => valR c G (k r.1.1) r.1.2 r.2.1 r.2.2 := by
  simp only [valR, runA, via, E_map, Fr.via_bind]
theorem valL_nonneg (T a x) : 0 ≤ valL c fin T a x := E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
theorem lost (T : Prog (RCmdA K) (RAnsA K) α) (a : ZA K) (x : SB K) (d : ¬ BorneA a.U a.s) : valL c fin T a x ≤ 0 :=
  E_le_const _ Rat.le_refl fun r hr => by
    rw [if_neg fun b => d ((all_supp (via_later c.cap c.E c.np c.named a T) hr).borne b), E_false]; exact Rat.le_refl
variable {c fin G}
theorem val_le (St : AllSteps K) (hG : ∀ o b U z, 0 ≤ G o b U z) (hS : ∀ o b U (z : RW K), Stable fun Γ => G o b U { z with Γ := Γ })
    (he : ∀ o a x b U z, Joint c a x b U z → BorneA a.U a.s → ((fin o a.U a.s).run (c.st K) x).E (fun u => ind u.1) ≤ G o b U z)
    (T : Prog (RCmdA K) (RAnsA K) α) {a x b U z} (J : Joint c a x b U z) : valL c fin T a x ≤ valR c G T b U z := by
  induction T generalizing a x b U z with
  | ret o =>
    simp only [valL, valR, via, run, E_pure, runA_ret, ← J.eq.2.2.2.2]
    split
    · exact he o a x b U z J ‹_›
    · rw [E_false]; exact hG ..
  | coin d k ih =>
    have e : valR c G (.coin d k) b U z = d.E fun v => valR c G (k v) b U z := by simp only [valR, runA, via, run, E_map, E_bind]
    rw [e]; simp only [valL, via, run, E_bind]; exact E_mono _ fun v => ih v J
  | ask q k ih =>
    rw [valL_ask, valR_ask]
    refine step_le St J q _ _ (fun r r' e _ h => ?_) (fun r d => lost c fin _ _ _ d) (fun _ => E_nonneg _ fun _ => hG ..)
      fun o U z => runA_stable c ((k o.1).via _ o.2) (fun r => G r.1.1 r.1.2 r.2.1 r.2.2) (fun o U z => hS o.1 o.2 U z) U z
    rw [e]; exact ih _ h
theorem joint0 (c : Cx) (U : Setup) : Joint (K := K) c { U := U } ({}, {}) { U := U } U (z0 c.cap) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rinv0 (c.at U), lite0 U⟩

noncomputable def xst (bx : ISt K → BQ K → KP K (BA K × ISt K)) (nk cm : Nat) : Step (ISt K × AK.KX K) (AK.BQX K) (AK.BAX K) :=
  (AK.boxX bx nk cm).step
theorem kx_run {bx nk cm} (T : AK.XP K α) (x : SB K) (F : α × ISt K × AK.KX K → Rat) :
    (T.run (kx bx nk cm) x).E (fun r => F (r.1, r.2.1, r.2.2.toKSt, r.2.2.log)) =
      (T.run (xst bx nk cm) (x.1, x.2.toKSt, x.2.log)).E F := by
  induction T generalizing x with
  | ret a => simp only [run, E_pure]
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b x
  | ask q k ih => simp only [run, E_bind]; exact (E_map _ _ _).trans (E_congr _ fun r => ih _ _)
theorem sa_run {bx nk cm} (T : AK.AP K α) (x : SB K) (F : α → Rat) : (T.run (ksA bx nk cm) x).E (fun r => F r.1) =
    (T.run (Prog.wrap AK.boxL (xst bx nk cm)) (x.2.L, x.1, x.2.toKSt, x.2.log)).E fun r => F r.1 := by
  induction T generalizing x with
  | ret a => simp only [run, E_pure]
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b x
  | ask q k ih =>
    simp only [run, E_bind, ksA, E_map, ih]
    rw [Prog.wrap, E_map, ← kx_run]; rfl
theorem rplayA_eq (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (sm : np ≤ 2 ^ 120) (A : RAdvA K α) (fin : EndA K α) :
    rplayA U cap np named BorneA A fin (boxLE K cd nk cm) =
      envLaw.E fun E => valL ⟨cd, U, cap, E, np, nk, cm, named, sm⟩ (fin E) (A E) { U := U } ({}, {}) := by
  unfold rplayA rprogA
  refine E_congr _ fun E => ?_
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  refine ((E_map _ _ _).trans (E_pure _ _)).trans ((sa_run _ ({}, {}) fun b => ind (id b)).symm.trans ?_)
  rw [E_run_bind]
  refine E_congr _ fun r => ?_
  split
  · exact up_run ..
  · simp only [run, E_pure]; rfl
theorem rplayA_le (St : AllSteps K) (N : End) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (sm : np ≤ 2 ^ 120)
    (A : RAdvA K α) (φ : α → Sh K → β) (fin : EndA K α) (fin' : Env → AL.FinA β)
    (he : ∀ E V o s x σ z, RInv ⟨cd, V, cap, E, np, nk, cm, named, sm⟩ s x σ z → BorneA V s →
      ((fin E o V s).run (kse K cd nk cm) x).E (fun u => ind u.1) ≤ ((fin' E (φ o σ) (wide V cap) z.w.1).run (vstN N E cap) z.w.2).Pr (·.1)) :
    rplayA U cap np named BorneA A fin (boxLE K cd nk cm) ≤
      AL.playA N (wide U cap) cap false (simBy K cd U cap np nk cm named φ A) fin' AD.engA := by
  refine Rat.le_trans ?_ (stPlay N (wide U cap) cap β _ fin')
  rw [rplayA_eq cd U cap np nk cm named sm]
  refine E_mono _ fun E => ?_
  have a := val_le (c := ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) (fin := fin E)
    (G := fun o b V z => ((fin' E (φ o b.σ) (wide V cap) z.w.1).run (vstN N E cap) z.w.2).Pr (·.1)) St
    (fun _ _ _ _ => E_nonneg _ fun _ => ind_nonneg _) (fun _ _ _ _ => by dsimp only; exact stable_const _)
    (fun o a x b V z J h => J.eq.2.1 ▸ he E a.U o a.s x b.σ z J.inv h) (A E) (joint0 _ U)
  have b := stStage K U cap E _ (simRun K cd U cap np nk cm named A E)
    (fun o W w => ((fin' E (φ o.1 o.2.σ) W w.1).run (vstN N E cap) w.2).Pr (·.1)) fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _
  rw [simBy, E_run_map]
  exact Rat.le_trans a (Rat.le_trans (le_of_eq' (E_map _ _ _)) b)

end E2E.AR.En
