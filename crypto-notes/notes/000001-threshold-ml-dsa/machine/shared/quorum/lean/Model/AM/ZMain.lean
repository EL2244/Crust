import Model.AM.ZChain
set_option linter.unusedSectionVars false
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB E2E.AD.MR
open E2E.PE (mem_hon Inv step_le IsPass PMach)
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' view tab Par.step unifT amtE amtF hidK FitS KeysCons
variable {R₀ R : Par} {ω v : Om} {t : RunSt} {H : Id → Sec} {p : Bool}

theorem runs_par {m z} (h : R.Ok) (e : runs ((realM R₀).step ω) (R, t) m = some z) (T) : z.1.Ok ∧ z.1 = (finB (R, T) m).1 := by
  induction m generalizing R t T with
  | nil => cases e; exact ⟨h, rfl⟩
  | cons q m ih =>
    obtain ⟨u, e1, e2⟩ := runs_cons e
    obtain ⟨y | j, b⟩ := q
    · obtain ⟨_, _, rfl⟩ := real_act e1; exact ih h e2 T
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1; exact ih f.2 e2 _
theorem cNew_addC {i : Id} (hi : R.C i = false) (h : 128 ≤ i.val) : (R.addC i).cNew.length = R.cNew.length + 1 :=
  Nat.le_antisymm ((cNew_nodup _).length_le_of_subset (l₂ := i :: R.cNew) fun _ z =>
      (mem_cNew_addC.1 z).elim (List.mem_cons_of_mem _) fun y => y.1 ▸ List.mem_cons_self)
    ((List.nodup_cons.2 ⟨fun z => (by rw [(mem_cNew_iff.1 z).2] at hi; cases hi), cNew_nodup R⟩).length_le_of_subset fun _ z =>
      mem_cNew_addC.2 ((List.mem_cons.1 z).elim (fun y => .inr ⟨y, h⟩) .inl))
theorem hopE2R : StE2R := fun R h k => by
  refine PMach.dom_of_pr _ _ (pr_pad _ _ (fun l => (R.f - (finB (R, .init) l.reverse).1.cOld.length) +
    (R.f' - (finB (R, .init) l.reverse).1.cNew.length)) fun l => ?_)
  by_cases ex : ∃ ω, (realM R).Agrees ω l
  case neg => exact .inl (Dist.E_le_const _ (Dist.E_nonneg _ fun _ => ind_nonneg _) fun ω _ => by
    dsimp only; rw [decide_eq_false fun z => ex ⟨ω, z⟩, ind_false]; exact Dist.E_nonneg _ fun _ => ind_nonneg _)
  obtain ⟨ω0, a0⟩ := ex
  obtain ⟨z0, r0⟩ := (agrees_iff _ _ _).1 a0
  obtain ⟨ok, eF⟩ := runs_par h r0 .init
  rw [eF] at ok
  have pF := (finB_par (R, .init) l.reverse).2
  generalize hF : (finB (R, .init) l.reverse).1 = F at ok pF
  have fF : F.f = R.f ∧ F.f' = R.f' ∧ F.kind = .reshare := by rw [pF]; exact ⟨rfl, rfl, k⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := ok.N_ok fF.2.2
  have sc := ok.S_cor
  by_cases full : F.cOld.length = R.f ∧ F.cNew.length = R.f'
  case neg =>
    have : ∃ i, F.C i = false ∧ (F.addC i).cOld.length ≤ R.f ∧ (F.addC i).cNew.length ≤ R.f' ∧
        (F.addC i).cOld.length + (F.addC i).cNew.length = F.cOld.length + F.cNew.length + 1 := by
      by_cases c : F.cOld.length = R.f
      · obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) (PR.hon_len ok fF.2.2).2.1)
        have m := mem_hon.1 m
        exact ⟨i, m.2, by rw [cOld_addC_new (n3 i m.1), cNew_addC m.2 (n3 i m.1)]; omega⟩
      · have m := mem_hon.1 (PE.i0_mem ok)
        exact ⟨_, m.2, by rw [cNew_addC_old (ok.S_old _ m.1), cOld_addC m.2 (ok.S_old _ m.1)]; omega⟩
    obtain ⟨i, c1, c2, c3, c4⟩ := this
    refine .inr ⟨.inr i, fun ω s e => ?_, fun a => ?_⟩
    · have z := at_runs (realM R) ω l.reverse []
      rw [List.reverse_reverse, List.append_nil, e] at z
      have : Corruptible s.1 i := by
        rw [(runs_par h z.symm .init).2, hF]
        exact ⟨c1, ok.f_pos, ok.f_le, ok.S_sorted, ok.S_old, ok.S_len, show _ ≤ F.f by omega, ok.K_ok, ok.N_nil, ok.P_ok,
          fun _ => ⟨n1, n2, n3, n4, show _ ≤ F.f' by omega⟩⟩
      simp only [realM, if_pos this]; rfl
    · rw [List.reverse_cons, finB_append]
      cases a <;> simp only [finB, hF] <;> omega
  refine .inl ?_
  rw [← pr_fst (β := Raw)]
  have key : ∀ w : Om × Raw, (realM R).Agrees w.1 l → ∃ v s,
      runs ((idealZ R).step (v, w.2)) (some ⟨R, v, .init, none, none⟩) l.reverse = some (some s) ∧ endZ s = w.1 := fun w a => by
    obtain ⟨z, r⟩ := (agrees_iff _ _ _).1 a
    have e := (runs_par h r .init).2.trans hF
    obtain ⟨v, _, _, x⟩ := chainZ (p := false) (md := none) w.2 _ h k (PE.inv_st R _ []) ⟨fun _ => Nat.succ_pos _, rfl⟩ r
      (e ▸ full.1) (e ▸ full.2)
    exact ⟨v, x v none ⟨rfl, nofun⟩⟩
  refine PE.pr_le_of_inj (fun w => if a : (realM R).Agrees w.1 l then (choose (key w a), w.2) else w) (fun w a => ?_) fun w w' a a' e => ?_
  · rw [dif_pos a, agrees_iff]
    obtain ⟨s, s1, _⟩ := choose_spec (key w a)
    generalize choose (key w a) = v at s1
    cases x : l.reverse with
    | nil => exact ⟨_, rfl⟩
    | cons q m => rw [x] at s1; exact ⟨_, s1⟩
  · rw [dif_pos a, dif_pos a'] at e
    obtain ⟨s, s1, s2⟩ := choose_spec (key w a)
    obtain ⟨s', s1', s2'⟩ := choose_spec (key w' a')
    obtain ⟨x1, x2⟩ := Prod.mk.inj e
    rw [x1, x2, s1'] at s1
    cases s1
    exact Prod.ext (s2.symm.trans s2') x2
noncomputable def stZ : Step ZS RQ EA := fun s q => match q with
  | .inl x => (drawZ s x).bind fun u => match actZ s x u with | some r => .pure (.out r.1, r.2) | none => .zero
  | .inr i => if Corruptible s.R i then .pure (.opened (slice s.R.C i (corruptionZ s i).1), (corruptionZ s i).2) else .zero
theorem stZ_eq (s : ZS) (q : RQ) : stZ s q = match q with
    | .inl x => (drawZ s x).bind fun u => match actZ s x u with | some r => .pure (.out r.1, r.2) | none => .zero
    | .inr i => if Corruptible s.R i then .pure (.opened (slice s.R.C i (corruptionZ s i).1), (corruptionZ s i).2) else .zero := rfl
theorem actZ_indep {s : ZS} {y : RunIn} (n : ¬ s.First y) (u u' : Raw) : actZ s y u = actZ s y u' := by
  unfold actZ; split
  · rfl
  split
  · rename_i H m
    dsimp only
    split
    · rename_i e
      cases c : s.O with
      | none => exact absurd ⟨c, H, m, _, _, _, e⟩ n
      | some g => rfl
    · rfl
  · rfl
  · rfl
theorem actZ_some {s : ZS} {y u r} (e : actZ s y u = some r) (o : s.O.isSome ∨ s.First y) : r.2.O.isSome := by
  unfold actZ at e; split at e
  · cases e
  split at e
  · rename_i H m
    dsimp only at e
    split at e
    · generalize (if s.O.isSome then H else hidN s.R s.t u H) = H' at e
      split at e <;> cases e; rfl
    · rename_i np
      cases e
      refine o.resolve_right fun ⟨_, H', m', _, _, _, x⟩ => ?_
      rw [m] at m'; cases m'; exact np _ _ _ x
  all_goals
    rename_i m
    dsimp only at e
    split at e <;> cases e
    exact o.resolve_right fun ⟨_, _, m', _⟩ => by rw [m] at m'; cases m'
theorem corruptionZ_O (s : ZS) (i : Id) : (corruptionZ s i).2.O = s.O := by
  unfold corruptionZ; split
  · split <;> rfl
  · rfl
attribute [local irreducible] actZ corruptionZ
open Skel.Dist
variable {α : Type}
theorem stepD_Z (w : Om × Raw) (s : ZS) (q : RQ) : (idealZ R₀).stepD (w, some s) q = match q with
    | .inl y => (match actZ s y w.2 with | some r => .pure (.out r.1, w, some r.2) | none => .zero)
    | .inr i => if Corruptible s.R i then .pure (.opened (slice s.R.C i (corruptionZ s i).1), w, some (corruptionZ s i).2) else .zero := by
  cases q <;> simp only [PMach.stepD, idealZ, Option.getD_some]
  · cases actZ s _ w.2 <;> rfl
  · rename_i i; by_cases f : Corruptible s.R i <;> simp only [f, if_true, if_false]
theorem lazyZ_after (T : Skel.Prog RQ EA α) (G : α → Rat) (w) (s : ZS) (o : s.O.isSome) :
    (T.run (idealZ R₀).stepD (w, some s)).E (fun r => G r.1) = (T.run stZ s).E fun r => G r.1 := by
  induction T generalizing s with
  | ret x => simp only [Prog.run, E_pure]
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b s o
  | ask q k ih =>
    rw [Prog.run, Prog.run, stepD_Z, stZ_eq, E_bind, E_bind]
    cases q with
    | inl y =>
      have n : ¬ s.First y := fun z => by rw [z.1] at o; cases o
      simp only [drawZ, if_neg n, E_bind, E_pure, actZ_indep n _ w.2]
      cases e : actZ s y w.2 with
      | none => simp only [E_zero_dist]
      | some r => simp only [E_pure]; exact ih _ _ (actZ_some e (.inl o))
    | inr i => dsimp only; split <;> simp only [E_pure, E_zero_dist]; exact ih _ _ (corruptionZ_O s i ▸ o)
theorem lazyZ (T : Skel.Prog RQ EA α) (G : α → Rat) (ω : Om) (s : ZS) :
    (unifT Raw).E (fun u => (T.run (idealZ R₀).stepD ((ω, u), some s)).E fun r => G r.1) = (T.run stZ s).E fun r => G r.1 := by
  induction T generalizing s with
  | ret x => simp only [Prog.run, E_pure, E_const, PE.unifT_mass, Rat.one_mul]
  | coin d k ih => simp only [Prog.run, E_bind]; rw [E_comm]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    simp only [Prog.run, stepD_Z, E_bind]
    rw [stZ_eq]
    cases q with
    | inl y =>
      by_cases n : s.First y
      · simp only [drawZ, if_pos n, E_bind]
        refine E_congr _ fun u => ?_
        cases e : actZ s y u with
        | none => simp only [E_zero_dist]
        | some r => simp only [E_pure]; exact lazyZ_after _ _ _ _ (actZ_some e (.inr n))
      · simp only [drawZ, if_neg n, E_bind, E_pure]
        generalize (fun _ => (fun _ => 0, fun _ => 0) : Raw) = u0
        rw [E_congr _ fun u => by rw [actZ_indep n u u0]]
        cases actZ s y u0 with
        | none => simp only [E_zero_dist, E_zero]
        | some r => simp only [E_pure]; exact ih _ _
    | inr i => dsimp only; split <;> simp only [E_pure, E_zero_dist, E_zero]; exact ih _ _
/-- **E2 for a resharing.** -/
theorem hopE2Z (h : R.Ok) (k : R.kind = .reshare) (T : Skel.Prog RQ EA α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) :
    (T.out (realM R).sys).E g ≤ (unifT Om).E fun ω => (T.run stZ ⟨R, ω, .init, none, none⟩).E fun r => g r.1 := by
  have a := hopE2R R h k α T g hg
  have n : ∀ (T : Skel.Prog RQ EA α) w, (T.run (idealZ R).stepD (w, none)).E (fun r => g r.1) =
      (T.run (idealZ R).stepD (w, some ⟨R, w.1, .init, none, none⟩)).E fun r => g r.1 := fun T w => by
    induction T with
    | ret x => simp only [Prog.run, E_pure]
    | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ ih
    | ask q k _ => rfl
  have e : (T.out (idealZ R).sys).E g = (unifT (Om × Raw)).E fun w => (T.run (idealZ R).stepD (w, none)).E fun r => g r.1 := by
    simp only [Prog.out, PMach.sys, E_map, E_bind]; rfl
  rw [Rat.one_mul, e, PE.unifT_prod] at a
  exact Rat.le_trans a (le_of_eq' (E_congr _ fun ω => by simp only [n]; exact lazyZ T g ω _))

end E2E.AD
