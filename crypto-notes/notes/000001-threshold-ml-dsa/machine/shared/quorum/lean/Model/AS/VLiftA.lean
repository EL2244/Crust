import Model.AS.PDefs
import Model.AM.Hop
set_option exponentiation.threshold 400
/-! Hop E for events that read output, history and vault. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL E2E.AD E2E.AD.Lift
attribute [local irreducible] unifT Par.step lazy
variable {α σ : Type} {nC : Nat} (G : End) (E : Env) (cap : Caps)

theorem run_guardS (S : Sys VQA VAA) (T : Skel.Prog VQA VAA α) (h : VHA) (s : S.σ) (g : α → VHA → S.σ → Rat) :
    (T.run (guardA G E nC cap S).step (h, s)).E (fun r => g r.1 r.2.1 r.2.2) =
      ((T.via (guardP G E cap nC) h).run S.step s).E fun r => g r.1.1 r.1.2 r.2 := by
  induction T generalizing h s with
  | ret x => simp only [via, Prog.run, E_pure]
  | coin d k ih => simp only [via, Prog.run, E_bind]; exact E_congr _ fun b => ih b h s
  | ask q k ih =>
    simp only [via, Prog.run, E_bind, guardP]
    by_cases c : LegalA G E nC cap h q
    · have e : (guardA G E nC cap S).step (h, s) q = (S.step s q).map fun r => (r.1, ((q, r.1) :: h, r.2)) := if_pos c
      rw [e, if_pos c]
      refine (E_map _ _ _).trans ?_
      simp only [Prog.bind, Prog.run, E_bind]
      exact E_congr _ fun r => ih r.1 _ r.2
    · have e : (guardA G E nC cap S).step (h, s) q = .zero := if_neg c
      rw [e, if_neg c]
      simp only [Prog.fail, Prog.bind, Prog.run, E_bind, E_zero_dist]
theorem valS_out (S : Sys NQ EA) (W : α → VHA → VSt → Prop) (T : Skel.Prog VQA VAA α) : valS G E nC cap S W T =
    (((T.via (guardP G E cap nC) []).via (vaultA G E) .init).out (lowA S cap.run)).E fun r => ind (decide (W r.1.1 r.1.2 r.2)) := by
  unfold valS Pr
  rw [Prog.out, E_map, E_bind]
  refine ((E_map _ _ _).trans (E_map _ _ _)).trans (E_congr _ fun s => ?_)
  refine (run_guardS G E cap (vaultSysA G E S cap.run) T [] (.init, s) fun a h t => ind (decide (W a h t.1))).trans ?_
  exact (E_run_via (vaultA G E) (lowA S cap.run).step (T.via (guardP G E cap nC) []) .init s
    fun r : (α × VHA) × VSt × (lowA S cap.run).σ => ind (decide (W r.1.1 r.1.2 r.2.1))).symm
theorem cut_runS {g : (α × VHA) × VSt → Rat} (hg : ∀ r, 0 ≤ g r) (T : Skel.Prog VQA VAA α) (h s τ L) (i : Held h s L) :
    (((T.via (guardP G E cap nC) h).via (vaultA G E) s).run (lowSt stA) (τ, bare L)).E (fun r => g r.1) ≤
      (((T.via (guardP G E cap nC) h).via (vaultA G E) s).run (lowSt (stN nC)) (τ, L)).E fun r => g r.1 := by
  induction T generalizing h s τ L with
  | ret x => simp only [via, Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [via, Prog.run, E_bind]; exact E_mono _ fun b => ih b h s τ L i
  | ask q k ih =>
    rw [via, guardP]
    split
    · simp only [Prog.bind, via, E_run_bind]
      refine safe_le (fun _ => E_nonneg _ fun _ => hg _) (fun x τ L j => ?_) _ τ L (safe_vault ‹_› i)
      exact ih x.1 ((q, x.1) :: h) x.2 τ L j
    · simp only [Prog.fail, Prog.bind, via, Prog.run, E_bind, E_zero_dist]; exact Rat.le_refl
theorem out_low (a : σ) (st : Step σ NQ EA) (n : Nat) (T : Skel.Prog LQA LAA α) (g : α → Rat) :
    (T.out (lowA ⟨σ, .pure a, st⟩ n)).E g = (T.run (lowSt st) ([], List.replicate n a)).E fun r => g r.1 := by
  have e : (lowA ⟨σ, .pure a, st⟩ n).step = lowSt st := funext fun _ => funext fun q => by cases q <;> rfl
  rw [Prog.out, E_map, E_bind, ← e]
  exact (E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (iid_pure a n _)))
theorem liftS (S : Sys NQ EA) (h : SysClose (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) (engN nC) S) (W : α → VHA → VSt → Prop) (T : Skel.Prog VQA VAA α) :
    valS G E nC cap engA W T ≤ valS G E nC cap S W T + cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) := by
  have c := SysClose.par (PG.sysClose_refl (oracleH EA)) (PG.sysClose_ansR (h.vec cap.run))
  rw [Rat.zero_add] at c
  rw [valS_out, valS_out]
  refine Rat.le_trans ?_ (c _ _ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩)
  have := cut_runS (nC := nC) G E cap (g := fun r => ind (decide (W r.1.1 r.1.2 r.2))) (fun _ => ind_nonneg _) T [] .init []
    (List.replicate cap.run none) ⟨rfl, rfl, fun n N e z => by cases List.eq_of_mem_replicate (List.mem_of_getElem? z)⟩
  rw [bare, List.map_replicate] at this
  exact Rat.le_trans (le_of_eq' (out_low none stA _ _ _)) (Rat.le_trans this (le_of_eq' (out_low (none : NS) (stN nC) cap.run _
    fun r : (α × VHA) × VSt => ind (decide (W r.1.1 r.1.2 r.2))).symm))
theorem hopES (W : α → VHA → VSt → Prop) (T : Skel.Prog VQA VAA α) :
    valS G E nC cap engA W T ≤ valS G E nC cap (AB.engV AB.theX) W T + cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) :=
  liftS G E cap (AB.engV moves) (fun β U => by
    have := PE.SysClose.trans' (hopEA nC) (PE.SysDom.close toV) β U
    rwa [Rat.add_zero] at this) W T

end E2E.AS
