import Model.PM.Stmt
import Model.QL.OutD
import Model.PF2.Asks
/-! The success against t + δ, and the calls of the solver. -/
namespace E2E.PM
open MM Fields Classical Skel Skel.Dist Skel.Prog LF PF2
open Lighter (CallS)
attribute [local irreducible] unifT unifNat keyLaw matLaw xaLaw flatT draws

theorem distM_pr (B : ForgerM) (A : Mat) (t : List Fq) :
    (distM B A t).Pr id = (unifT Sb).E fun sb => ((shiftedM B sb A t).out sysH).Pr id := by
  unfold distM Dist.Pr; exact E_bind ..
theorem hard_ar {a b c : Rat} : a ≤ a - (b + c) + b + c := by grind
theorem stHard : StHard := fun B => by
  have a : succKM B = matLaw.E fun A => keyLaw.E fun s => (distM B A (tOf A s)).Pr id := by
    unfold succKM
    rw [E_comm]
    refine E_congr _ fun A => ?_
    rw [E_comm]
    exact E_congr _ fun s => (distM_pr ..).symm
  have b : succSTM (solveM B) + succSIS sisWide (sisM B) = matLaw.E fun A => flatT.E fun t => (distM B A t).Pr id := by
    unfold succSTM succSIS
    rw [E_comm, ← E_add]
    refine E_congr _ fun A => ?_
    refine Eq.trans ?_ ((E_comm ..).trans (E_congr _ fun t => (distM_pr ..).symm))
    have c : (flatT.E fun t => (sisM B A t).Pr fun x => decide (x.Ok sisWide A t)) = (unifT Sb).E fun sb => flatT.E fun t =>
        ((((B sb A).via (feed (subL t)) none).bind fun r => match r.1 with | .inr x => .ret x | .inl _ => Prog.fail).out sysH).Pr
          fun x => decide (x.Ok sisWide A t) := by
      rw [E_comm]
      refine E_congr _ fun t => ?_
      unfold sisM Dist.Pr; exact E_bind ..
    rw [c, ← E_add]
    refine E_congr _ fun sb => ?_
    have h := flat_eq (B sb A) [] fun t x τ => ((checkM sb A t x).run (lazy (univ Y)) τ).E fun u => ind (id u.1)
    rw [← E_add]
    refine Eq.trans (E_congr _ fun t => ?_) (h.symm.trans (E_congr _ fun t => ?_))
    · rw [out_sys, out_sys, E_run_bind, E_run_bind]; unfold solveM; rw [E_run_bind, ← E_add]
      refine E_congr _ fun r => ?_
      cases r.1.1 with
      | inl x => simp only [run, E_pure, E_run_fail, Rat.add_zero]; rfl
      | inr x => simp only [run, E_pure, E_run_fail, Rat.zero_add, checkM, id]
    · rw [out_sys]; unfold shiftedM; rw [E_run_bind]
  unfold hardM advMLWE
  rw [← b, ← a]
  exact hard_ar

theorem hashAll_bud : ∀ l : List Bytes, Budget (fun _ => 1) (Lighter.Layer.hashAll l) l.length
  | [] => trivial
  | _ :: l => ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => bud_map (hashAll_bud l) _⟩
theorem playM_bud (sb M μ) : ∀ (l : List (Lighter.Pos × Lighter.Got)) live j τ, Budget (fun _ => 1) (playM srcH sb M μ live j l τ) (32 * l.length)
  | [], _, _, _ => trivial
  | (p, g) :: l, live, j, τ => fun d _ => by
    have b : ∀ w, Budget (fun _ => 1) (Lighter.Layer.hashAll (KL.pointsAt M μ w d)) 32 := fun w =>
      (hashAll_bud _).mono (by unfold Lighter.Layer.pointsAt Lighter.Layer.points; rw [List.length_map]; exact (LF.KL_fit.2 _ _).1)
    dsimp only
    split
    · exact budget_fail _ _
    · refine Budget.mono (n := 32 + 32 * l.length) (Budget.bind ?_ fun ys v _ => bud_map (playM_bud sb M μ l _ _ _) _)
        (by rw [List.length_cons]; omega)
      split
      · trivial
      · split <;> exact b _
theorem srv_bud (sb M cut ka D s) (q : CallS) : Budget (fun _ => 1) (srv srcH sb M cut ka D s q) (q.isHash + QM.Out.cP q) := by
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [srv]; split
      · trivial
      · exact bud_map (askH_bud x) _
    | key => trivial
    | convert V =>
      simp only [srv]; split
      · exact fun _ _ => trivial
      · trivial
    | sample row f xa void =>
      simp only [srv]; split
      · split
        · intro b _; dsimp only; split
          · exact budget_fail _ _
          · trivial
        · trivial
      · trivial
    | _ => exact fun _ _ => trivial
  | phase μ l =>
    simp only [srv]; split
    · split
      · refine bud_map ((playM_bud ..).mono ?_) _
        simp only [QM.Out.cP, List.length_zip]; omega
      · trivial
    · trivial
  | _ => exact fun _ _ => trivial
theorem costH1 : CostW CallS.isHash 1 0 :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _,
   fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
theorem liftB_isH {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget isH (liftB T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih => simp only [liftB]; exact ⟨h.1, fun a => by cases a with | inl y => exact ih y (h.2 y) | inr _ => exact budget_fail _ _⟩
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem funM_bud (H E ρ sd m n s) (q : Q2) : Budget isH (funM H E ρ sd m n s q) (q.isHash + 98 * q.isMsg) := by
  have g : ∀ t, Budget isH (liftB ((funW (E.xa ρ) ρ t n s.2.1 q).via (srvT H E ρ sd m srcH true t) s.2.2)) (q.isHash + 98 * q.isMsg) := fun t =>
    liftB_isH ((Budget.via (srv_bud _ _ _ _ _) ((funW_bud costH1 ..).add (QM.Out.funW_cP ..)) _).mono (by
      cases q <;> simp [costW, Q2.isHash, Q2.isMsg]))
  unfold funM
  split
  · refine ⟨Nat.zero_le _, fun a => ?_⟩
    cases a with
    | inl _ => exact budget_fail _ _
    | inr t => exact bud_map (g _) _
  · exact bud_map (g _) _
theorem endM_bud (H E ρ sd m t e o s) : Budget (fun _ => 1) (endM H E ρ sd m t e o s) 2 := by
  unfold endM
  split
  · exact bud_map (Budget.via (srv_bud _ _ _ _ _) ((upH_bud costH1 (mu_bud ..)).add (QM.Out.upH_zero _)) _) _
  · exact budget_fail _ _
theorem stAsks : StAsks := fun H n Q T a b h sb M t => by
  have x : Budget isH (koAllM H n Q T sb M) (a + 98 * b + 2) := fun j _ _ _ _ _ _ _ =>
    (Budget.via (funM_bud _ _ _ _ _ _) ((h j _).1.add ((h j _).2.scale 98)) _).bind fun _ => liftB_isH (endM_bud ..)
  refine ⟨(Budget.via (feed_bud _) x _).bind (m := 0) fun r => ?_, x⟩
  split
  · trivial
  · exact budget_fail _ _

end E2E.PM
