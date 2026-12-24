import Sylvanite.Proof.Math.Passwords.WebProbeDefs
import Sylvanite.Proof.Math.Passwords.ToolsRun
/-! A handle drawn at the seed is the cell of a name that was not used. -/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable {Leak α : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (S : Scheme Bytes H Leak) (hard)

private theorem low_hon (p : Hon S.CK S.St S.SK α) (l) :
    (Reads.hon p).sim (lowerC (M := M) S hard) l = alone (hon (p.sim (world S hard) l)) := by
  rw [Reads.hon, sim_subst, hon, alone, subst_subst, subst_sim]
  congr 1; funext q l
  rw [sim_ask, lowerC, hon, alone, subst_subst]

theorem cells_same (A : Adv M Leak _ _ Bool) : runP M (onCells shape S hard true A) = runP M (onCells shape S hard false A) := by
  simp only [runP_eq_runH, runH, onCells, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  simp only [run_map, run_sim, PMF.map_comp]
  suffices l : Lift Eq 0 _ _ by simpa [PMF.map_id] using Final.Lift.eq_of l (u := id) (v := id) fun _ _ e => e
  refine Lift.map_iff ((run_lift_zero (fun (x y : (((Watch × Box S.CK S.St) × (Bytes → Option Block)) × List Leak) ×
      M.σ × Log Bytes fun _ => Block) => x.1.1.1 = y.1.1.1 ∧ y.1.1.2 = (fun _ => none) ∧ x.1.2 = y.1.2 ∧ x.2.1 = y.2.1 ∧
      (∀ a, y.2.2.get a = (x.1.1.2 a).or (x.2.2.get a)) ∧ ∀ a ∉ x.1.1.1.1.used, y.2.2.get a = none) ?_ A
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩).mono (fun _ _ e => e.1) le_rfl)
  rintro (q | (⟨c, d, e⟩ | ⟨c, a, x⟩) | q) ⟨⟨⟨⟨w, s⟩, t⟩, l⟩, m, P⟩ ⟨⟨⟨_, _⟩, _⟩, _, P'⟩ ⟨rfl, rfl, rfl, rfl, g, u⟩ <;>
    dsimp only at g u <;> simp only [compose, cellsH, cellStep, run_map, PMF.map_comp]
  · erw [run_alone, run_alone]
    simp only [PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, g, u⟩
  · split
    · exact Lift.map_iff (Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, g, u⟩)
    have fin {Q Q' : Log Bytes fun _ => Block} (p : Hon S.CK S.St S.SK (Out × Box S.CK S.St))
        (g : ∀ a, Q'.get a = (t a).or (Q.get a)) (u : ∀ a ∉ e.name.toList ++ w.used, Q'.get a = none) :
        Lift (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ (∀ a, o'.2.2.get a = (t a).or (o.2.2.get a)) ∧
          ∀ a ∉ e.name.toList ++ w.used, o'.2.2.get a = none) 0
          (((Reads.hon p).sim (lowerC (M := M) S hard) l).run (prodH M.step (ro (unif fun _ => Block))) (m, Q))
          (((Reads.hon p).sim (lowerC (M := M) S hard) l).run (prodH M.step (ro (unif fun _ => Block))) (m, Q')) := by
      rw [low_hon, run_alone, run_alone]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, g, u⟩
    have u' : ∀ a ∉ e.name.toList ++ w.used, P'.get a = none := fun a h => u a fun z => h (List.mem_append_right _ z)
    simp only [sim_map, run_map, PMF.map_comp]
    refine Lift.map_iff (Lift.mono (Φ := fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ (∀ a, o'.2.2.get a = (t a).or (o.2.2.get a)) ∧
          ∀ a ∉ e.name.toList ++ w.used, o'.2.2.get a = none) ?_ ?_ le_rfl)
    swap
    · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, g, u⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, g, u⟩
    rcases z : e.tries with _ | a
    · exact fin _ g u'
    have na : a ∈ e.name.toList ++ w.used := by
      rcases e with (_ | _ | _) | _ | _ | _ | _ <;> cases z <;> simp [Event.name]
    simp only [Option.elim, sim_bind, run_bind, Reads.cell, sim_ask, lowerC, run_map, run_call, PMF.map_comp, PMF.bind_map]
    have ga := g a
    cases y : t a with
    | some x =>
      rw [y] at ga
      simp only [ro_of_some _ ga, PMF.pure_bind]
      erw [sim_pure, run_pure, PMF.pure_bind]
      exact fin _ g u'
    | none =>
      rw [y, Option.none_or] at ga
      simp only [sim_ask, lowerC, run_map, run_call, PMF.map_comp, PMF.bind_map]
      cases v : P.get a with
      | some x => rw [ro_of_some _ v, ro_of_some _ (ga.trans v), PMF.pure_bind, PMF.pure_bind]; exact fin _ g u'
      | none =>
        rw [ro_of_none _ v, ro_of_none _ (ga.trans v), PMF.bind_map, PMF.bind_map]
        refine Lift.bind_same _ fun x _ => fin _ (fun b => ?_) fun b h => ?_
        · by_cases h : b = a
          · subst h; simp [y]
          · rw [Log.get_cons_ne h, Log.get_cons_ne h, g]
        · rw [Log.get_cons_ne (fun z : b = a => h (z ▸ na)), u' b h]
  · cases s.ref c.key with
    | none => exact Lift.map_iff (Lift.pure ⟨trivial, rfl, rfl, rfl, rfl, g, u⟩)
    | some k =>
      dsimp only
      split
      · exact Lift.map_iff (Lift.pure ⟨trivial, rfl, rfl, rfl, rfl, g, u⟩)
      rename_i n
      have v := u a fun z => n (.inl z)
      simp only [if_true, Bool.false_eq_true, if_false, sim_map, sim_coin, Reads.cell, sim_ask, lowerC, run_map, run_call,
        run_coin, PMF.map_comp, ro_of_none _ v]
      refine Lift.of_map _ _ _ fun x _ => ⟨trivial, rfl, rfl, rfl, rfl, fun b => ?_, fun b h => ?_⟩ <;> dsimp only [Function.comp] at *
      · by_cases h : b = a
        · subst h; simp
        · rw [Log.get_cons_ne h, Function.update_of_ne h, g]
      · rw [Log.get_cons_ne (List.ne_of_not_mem_cons h), u b (List.not_mem_of_not_mem_cons h)]
  · exact Lift.map_iff (Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, g, u⟩)

end Sylvanite.Pw.Probe
