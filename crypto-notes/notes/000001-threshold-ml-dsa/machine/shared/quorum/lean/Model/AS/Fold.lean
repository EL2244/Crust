import Model.AS.Say
import Model.AS.Marks
import Model.AS.End
import Model.AS.Stmt
import Model.AR.EnV
/-! From the store to the simulated game with labels. -/
namespace E2E.AS.Fo
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AX E2E.AL E2E.AR.En
open E2E.SKC (TP isR ext Lb label Fixed Tied1 RConsistent AllStored)
attribute [local irreducible] unifT
variable {K : Kem1} (c : Cx)

noncomputable def hi : AT K → ZS K → Setup → RW K → Lb → Rat
  | .ret _, b, U, z, lb => pay c.E (wide U c.cap) z.w lb (lkX b.x)
  | .coin d k, b, U, z, lb => d.E fun v => hi (k v) b U z lb
  | .ask q k, b, U, z, lb => if Pre b.σ.w.rids.length (wide U c.cap) z.w.1 then
      (runA c (sc c b q) U z).E fun r => hi (k r.1.1) r.1.2 r.2.1 r.2.2 (lab (ann q b.σ r.1.2.σ) lb) else 0
theorem hi_nonneg (T : AT K) (b U z lb) : 0 ≤ hi c T b U z lb := by
  induction T generalizing b U z lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun v => ih v _ _ _ _
  | ask q k ih => unfold hi; split; exact E_nonneg _ fun r => ih _ _ _ _ _; exact Rat.le_refl
theorem hi_stable (T : AT K) (b U) (z : RW K) (lb) : Stable fun Γ => hi c T b U { z with Γ := Γ } lb := by
  induction T generalizing b U z lb with
  | ret a => exact stable_const (pay c.E (wide U c.cap) z.w lb (lkX b.x))
  | coin d k ih =>
    refine ⟨fun Γ Γ' e => E_congr _ fun v => (ih v b U z lb).1 Γ Γ' e, fun Γ x => ?_⟩
    simp only [hi]; rw [E_comm]; exact E_congr _ fun v => (ih v b U z lb).2 Γ x
  | ask q k ih =>
    by_cases p : Pre b.σ.w.rids.length (wide U c.cap) z.w.1
    · simp only [hi, if_pos p]
      exact runA_stable c _ (fun r => hi c (k r.1.1) r.1.2 r.2.1 r.2.2 (lab (ann q b.σ r.1.2.σ) lb)) (fun o U z => ih o.1 o.2 U z (lab (ann q b.σ o.2.σ) lb)) U z
    · simp only [hi, if_neg p]; exact stable_const 0
theorem hi_mid (T : AT K) (b U) (z : RW K) (lb : Lb) (g : GT K) (h : Fr.Alike z.used z.known z.Γ g) :
    hi c T b U z lb ≤ mid c T b ((g, z.used), wide U c.cap, z.w) lb := by
  induction T generalizing b U z lb g with
  | ret a => exact Rat.le_refl
  | coin d k ih => exact E_mono _ fun v => ih v b U z lb g h
  | ask q k ih =>
    simp only [hi, mid]
    split
    case isFalse => exact Rat.le_refl
    rw [runA, E_map]
    refine Rat.le_trans (stageA2 c.cap c.E (sc c b q)
      (fun a t Γ => hi c (k a.1) a.2 t.1 ⟨a.2.x, t.2.1, t.2.2.1, t.2.2.2, Γ⟩ (lab (ann q b.σ a.2.σ) lb))
      (fun a t w => mid c (k a.1) a.2 (t, w) (lab (ann q b.σ a.2.σ) lb)) (fun _ _ _ => mid_nonneg c _ _ _ _)
      (fun a V u kn w Γ Γ' al => ih _ _ V ⟨a.2.x, u, kn, w, Γ⟩ _ Γ' al) _ _ _ _ _ _ h) (le_of_eq' ?_)
    exact E_run_via (implSA c.cap) (istA c.cap c.E) (sc c b q) (g, z.used) (wide U c.cap, z.w)
      fun r : (RAnsA K × ZS K) × MS K => mid c (k r.1.1) r.1.2 r.2 (lab (ann q b.σ r.1.2.σ) lb)
variable {c}
theorem pre_of {s : RWorld K} {x σ z} (H : RInv c s x σ z) : Pre σ.w.rids.length c.W z.w.1 := by
  refine ⟨level_of H, fun P hP m ns e => ?_⟩
  have I := H.inv.toInv0
  obtain ⟨h, eh⟩ := List.mem_iff_getElem?.1 hP
  rw [I.rids, ← I.runs.1]
  rcases I.iproc h P eh with ⟨n, _, _, a, b, -⟩ | ⟨rid, a⟩
  · rw [e] at a; cases a; exact (List.getElem?_eq_some_iff.1 b).1
  · obtain ⟨Q, P', tw, -, e2, al, -⟩ := I.hs _ _ _ a
    cases eh.symm.trans e2
    have := al.2.2.2.2.2.1; rw [e] at this; cases this
    exact (List.getElem?_eq_some_iff.1 (I.eng Q rid tw).1.2.1).1
theorem lab_step {q : RCmdA K} {s t : RWorld K} {σ σ' : Sh K} {lb : Lb} (o : Opens1 q s t) (e0 : σ.w.rids = s.rids) (e1 : σ'.w.rids = t.rids)
    (hl : ∀ n, lb n = s.rids[n]?) (m : Nat) : lab (ann q σ σ') lb m = t.rids[m]? := by
  rcases o with st | ⟨-, ⟨y, st⟩, _, _, _, _, rfl⟩
  · have : ann q σ σ' = none := by
      unfold ann; split
      · rw [e0, e1, st, List.getElem?_eq_none (Nat.le_refl _)]; rfl
      · rfl
    rw [this, st]; exact hl m
  · simp only [ann, e0, e1, st, List.getElem?_concat_length, Option.map_some, lab, label]
    rw [if_pos ((hl _).trans (List.getElem?_eq_none (Nat.le_refl _)))]
    unfold E2E.upd; split
    · rename_i e; rw [e, List.getElem?_concat_length]
    · rw [hl m]
      by_cases l : m < s.rids.length
      · rw [List.getElem?_append_left l]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem val_hi (St : AllSteps K) (T : AT K) {a x b U z} (lb : Lb) (J : Joint c a x b U z) (L : Past a.U a.s x.1) (hl : ∀ n, lb n = a.s.rids[n]?) :
    valL c (rbrokenA c.E) T a x ≤ hi c T b U z lb := by
  induction T generalizing a x b U z lb with
  | ret o =>
    simp only [valL, hi, via, run, E_pure]
    split
    · simp only [rbrokenA, run, E_pure, pay]
      by_cases y : RConsistent a.U c.E a.s ∧ Lasting a.U a.s
      · rw [decide_eq_false (not_not_intro ⟨y.1, L.stored, y.2⟩)]; exact ind_nonneg _
      · have t : Tied1 (wide a.U c.cap) (standing (wide a.U c.cap) z.w.1) lb (lkX z.x) ∧ ¬ Consistent (wide a.U c.cap) c.E z.w.1 z.w.2.1 :=
          ⟨tied_of J.inv fun n y e => (hl n).trans e, fun g => y (cons_of J.inv L.link g)⟩
        rw [J.eq.2.1, ← J.eq.2.2.2.2, decide_eq_true t]; exact ind_le_one _
    · simp only [run, E_pure, ind_false]; exact ind_nonneg _
  | coin d k ih => simp only [valL, hi, via, run, E_bind]; exact E_mono _ fun v => ih v lb J L hl
  | ask q k ih =>
    have p : Pre b.σ.w.rids.length (wide U c.cap) z.w.1 := J.eq.2.1 ▸ pre_of J.inv
    rw [valL_ask, hi, if_pos p, on_supp (d := (rctrlA c.cap c.E c.np c.named a q).run (c.sa K) x) fun r hr => Past.step (c := c.at a.U) L rfl J.inv q hr]
    refine step_le St J q _ _ (fun r r' e _ h => ite_le (fun n => ?_) (hi_nonneg ..)) (fun r d => ite_le (fun _ => lost c _ _ _ _ d) Rat.le_refl)
      (fun _ => hi_nonneg ..) fun o U z => hi_stable c (k o.1) o.2 U z (lab (ann q b.σ o.2.σ) lb)
    rw [e]
    exact ih _ _ h (n.2 (c' := c.at r.1.2.U) rfl h.inv) (lab_step n.1 J.inv.inv.rids h.inv.inv.rids hl)

end E2E.AS.Fo
