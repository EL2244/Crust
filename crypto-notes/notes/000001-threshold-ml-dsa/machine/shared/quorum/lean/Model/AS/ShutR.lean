import Model.AS.FitR
import Model.AR.EnV
import Model.SB.Main
/-! Entries, encrypted shares of the response and parts of parties that are not corrupted fit. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.AR E2E.AX E2E.AS.Ft
open E2E.SR.Ft (all_fst)
attribute [local irreducible] unifT sstepA
variable {K : Kem1} {α : Type} (St : AllSteps K) (hF : StmtFine)
include St

theorem rplay_v (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) (A : RAdvA K α) (ok : α → Setup → Sh K → Prop)
    (fin : EndA K α) (G : Setup → World → VSt → Prop) (ha : ∀ E, All (fun r => ok r.1 r.2.U r.2.σ) (simRun K cd U cap np nk cm false A E))
    (he : ∀ E V o s x σ z, RInv ⟨cd, V, cap, E, np, nk, cm, false, sm⟩ s x σ z → ok o V σ → ¬ G (wide V cap) z.w.1 z.w.2.1 → Never (fin E o V s)) :
    rplayA U cap np false BorneA A fin (boxLE K cd nk cm) ≤ playV (wide U cap) cap (simR K cd U cap np nk cm false A) G AD.engA := by
  rw [En.rplayA_eq cd U cap np nk cm false sm]
  refine E_mono _ fun E => Rat.le_trans ?_ (istA_le .one E cap (wide U cap) _ fun r => decide (G r.1.2.1 r.1.2.2 r.2))
  have a := En.val_le (c := ⟨cd, U, cap, E, np, nk, cm, false, sm⟩) (fin := fin E)
    (G := fun o b V z => ind (decide (ok o b.U b.σ → G (wide V cap) z.w.1 z.w.2.1))) St (fun _ _ _ _ => ind_nonneg _)
    (fun o b V z => En.stable_const (ind (decide (ok o b.U b.σ → G (wide V cap) z.w.1 z.w.2.1)))) (fun o a x b V z J _ => by
      rw [J.eq.1, J.eq.2.1]
      by_cases y : ok o a.U b.σ → G (wide a.U cap) z.w.1 z.w.2.1
      · rw [decide_eq_true y]; exact E_test_le_one _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
      · exact Rat.le_trans (SB.never_run (he E a.U o a.s x b.σ z J.inv (Classical.byContradiction fun n => y fun k => absurd k n)
          fun g => y fun _ => g) _ _) (ind_nonneg _)) (A E) (En.joint0 _ U)
  have b := stStage K U cap E _ (simRun K cd U cap np nk cm false A E) (fun o W w => ind (decide (ok o.1 o.2.U o.2.σ → G W w.1 w.2.1)))
    fun _ _ _ => ind_nonneg _
  have d := (all_fst (implSA cap) (ha E) ([], [])).E_le (istA cap E) (wide U cap, iw0 cap)
    (g := fun r => ind (decide (ok r.1.1.1 r.1.1.2.U r.1.1.2.σ → G r.2.1 r.2.2.1 r.2.2.2.1)))
    (g' := fun r => ind (decide (G r.2.1 r.2.2.1 r.2.2.2.1)))
    fun y t o => le_of_eq' (congrArg ind (decide_eq_decide.2 ⟨fun g => g o, fun g _ => g⟩))
  unfold simR simBy
  rw [E_run_map]
  refine Rat.le_trans a (Rat.le_trans (le_of_eq' ?_) (Rat.le_trans b d))
  exact E_map ..
include hF
attribute [local irreducible] playV rplayA
theorem fit_of : StmtFit K := fun cd U cap np nk cm nC sm hS A =>
  Rat.le_trans (rplay_v St cd U cap np nk cm sm _ (fun o _ σ => Told σ o) _ (fun U s v => ¬ Fine U s v)
    (fun E => all_told cd cap E np nk cm false (A E) _) fun _ _ _ _ _ _ _ H t y => decide_eq_false fun n => y fun g => n (rfit H t g.1 g.2.2))
    (hF (wide U cap) nC cap _ _ fun _ => hS _)
theorem encResp_of : StmtEncResp K := fun cd U cap np nk cm nC sm hS _ A =>
  Rat.le_trans (rplay_v St cd U cap np nk cm sm A (fun _ _ _ => True) _ (fun U s v => ¬ Fine U s v) (fun _ => All.triv _)
    fun _ _ _ _ _ _ _ H _ y => decide_eq_false fun n => y fun g => n (encResps_fit H g.2.1 g.2.2)) (hF (wide U cap) nC cap _ _ fun _ => hS _)
theorem part_of : StmtPart K := fun cd U cap np nk cm nC sm hS _ A _ h =>
  Rat.le_trans (rplay_v St cd U cap np nk cm sm _ (fun o V σ => Rows2 V σ o.1) _ (fun U s v => ¬ Fine U s v)
    (fun E => all_rows cd cap E np nk cm false (A E) _) fun E V o s _ _ _ H t y =>
      h E o V s (Classical.byContradiction fun n => y fun g => n (parts_fit H t g.2.1 g.2.2))) (hF (wide U cap) nC cap _ _ fun _ => hS _)

end E2E.AS
