import Model.SKC.LaFinal
import Model.PC.Join
import Model.PC.PMain
import Model.PC.VMain
import Model.PE.Main
import Model.PR.Main
import Model.PP.Main
set_option exponentiation.threshold 400
namespace E2E.SKC.W
open Skel Skel.Dist Skel.Prog Classical MM E2E.PB E2E.PC
open E2E.PA (Safe)

abbrev CL := (Cmd ⊕ Nat × Y) ⊕ TK
noncomputable def preFix (s : World) : Cmd → Option (Nat × Rid × Vec) | .reply t x => fixCall s t x | _ => none
noncomputable def ctrlY (U : Setup) (cap : Caps) (E : Env) (s : World × Lb) : CL → Prog XQ XA ((Ans ⊕ VB) × (World × Lb))
  | .inr c => askTie c fun v => .ret (.inr v, s)
  | .inl (.inr e) => if Fixed s.1 e.1 then Prog.fail else .ret (.inl (.out .quiet), (s.1, label s.2 e.1 e.2))
  | .inl (.inl q) => match preFix s.1 q with
    | some y => .ask (.fix y.1 (encO (s.2 y.1)) y.2.2) fun _ => (liftX (ctrl U cap E false s.1 q)).map fun r => (.inl r.1, (r.2, s.2))
    | none => (liftX (ctrl U cap E false s.1 q)).map fun r => (.inl r.1, (r.2, s.2))
theorem ctrlY_budget (U : Setup) (cap : Caps) (E : Env) (s : World × Lb) (q : CL) : Budget XQ.isTie (ctrlY U cap E s q) (isR q) := by
  rcases q with (q | e) | c
  · simp only [ctrlY, isR]; split
    · exact ⟨Nat.zero_le _, fun _ => (map_free _ _).mono (Nat.zero_le _)⟩
    · exact map_free _ _
  · simp only [ctrlY, isR]; split
    · exact fun b _ => b.elim
    · trivial
  · exact askTie_one c fun _ => trivial
theorem via_budgetY {α : Type} (U : Setup) (cap : Caps) (E : Env) (T : Prog CL (Ans ⊕ VB) α) (s : World × Lb) (n : Nat)
    (h : Budget isR T n) : Budget XQ.isTie (T.via (ctrlY U cap E) s) n := by
  induction T generalizing s n with
  | ret x => trivial
  | ask q k ih =>
    have := Budget.bind (ctrlY_budget U cap E s q) fun r => ih r.1 r.2 _ (h.2 r.1)
    have h1 := h.1
    exact this.mono (by omega)
  | coin d k ih => exact fun b hb => ih b s n (h b hb)

attribute [local irreducible] ctrl Consistent BadX Tied
abbrev SL := ((World × Lb) × TieTab) × TS
noncomputable def badL (U : Setup) (E : Env) (r : Unit × SL) : Rat :=
  ind (decide (Tied U r.2.1.1.1 r.2.1.1.2 r.2.1.2 ∧ ¬ Consistent U E r.2.1.1.1 r.2.2.1.2))
noncomputable def badY (cap : Caps) (r : Unit × ((World × Lb) × XS)) : Rat :=
  Skel.lsum (List.range cap.kg) fun j => ind (decide (BadX j r.2.2))
abbrev AY := Prog CL (Ans ⊕ VB) Unit

theorem drop_hist {α τ : Type} (E : Env) (st : Step τ LQ LA) (T : Prog VQ VA α) (h : VH) (v : VSt) (t : τ) (g : (α × VSt) × τ → Rat) :
    ((T.via (vault E) v).run st t).E g = ((T.via (vaultH E) (h, v)).run st t).E fun r => g ((r.1.1, r.1.2.2), r.2) := by
  induction T generalizing h v t with
  | ret a => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b h v t
  | ask q k ih => simp only [via, vaultH, E_run_bind, E_run_map]; exact E_congr _ fun r => ih _ _ _ _
theorem eq_runL (U : Setup) (cap : Caps) (E : Env) (A : AY) :
    (((A.via (ctrlL U cap E) (({}, fun _ => none), [])).via (vault E) .init).out (low engI cap.run)).Pr
      (fun r => decide (Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent U E r.1.2.1.1 r.2)) =
      (A.run (wrap (ctrlL U cap E) (trS E cap)) ((({}, fun _ => none), []), (([], .init), ([], List.replicate cap.run none)))).E
        (badL U E) := by
  have i0 : ∀ G : LS → Rat, (low engI cap.run).init.E G = G ([], List.replicate cap.run none) := fun G =>
    ((E_bind _ _ _).trans (E_pure _ _)).trans
      ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _))
  have d := drop_hist E (lowR cap.run) (A.via (ctrlL U cap E) (({}, fun _ => none), [])) [] .init ([], List.replicate cap.run none)
    fun r => ind (decide (Tied U r.1.1.2.1.1 r.1.1.2.1.2 r.1.1.2.2 ∧ ¬ Consistent U E r.1.1.2.1.1 r.1.2))
  have a := E_run_via (vaultH E) (lowR cap.run) (A.via (ctrlL U cap E) (({}, fun _ => none), [])) ([], .init)
    ([], List.replicate cap.run none) fun r : (Unit × ((World × Lb) × TieTab)) × TS => badL U E (r.1.1, (r.1.2, r.2))
  have b := E_run_via (ctrlL U cap E) (trS E cap) A (({}, fun _ => none), []) (([], .init), ([], List.replicate cap.run none)) (badL U E)
  exact ((E_map _ _ _).trans ((E_bind _ _ _).trans (i0 _))).trans (d.trans (a.trans b))
theorem le_boundY (U : Setup) (cap : Caps) (E : Env) (A : AY) (q : Nat) (hA : Budget isR A q) :
    (A.run (wrap (ctrlY U cap E) (xstep E cap)) (({}, fun _ => none), {})).E (badY cap) ≤ cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407) := by
  have a := E_run_via (ctrlY U cap E) (xstep E cap) A ({}, fun _ => none) {} (badY cap)
  have b := E_lsum ((A.via (ctrlY U cap E) ({}, fun _ => none)).run (xstep E cap) {}) (List.range cap.kg)
    fun j r => ind (decide (BadX j r.2))
  have c := Skel.lsum_le (u := List.range cap.kg) fun j _ => partP E cap j _ _ q (via_budgetY U cap E A ({}, fun _ => none) q hA)
  rw [Skel.lsum_const, List.length_range] at c
  exact Rat.le_trans (le_of_eq' (a.symm.trans b)) c

section
variable {U : Setup} {cap : Caps} {E : Env} {I : VH × G2 → Prop}
def RelL (U : Setup) (cap : Caps) (E : Env) (I : VH × G2 → Prop) (a : SL) (b : (World × Lb) × XS) : Prop :=
  a.1.1 = b.1 ∧ a.1.2 = b.2.tab ∧ RelX I a.2 b.2 ∧ PA.Inv U E b.1.1 b.2.h cap ∧ (WI U b.1.1 b.2.h [] (proj b.2) ∧ Wr b.1.1) ∧
    ∀ n r d a, b.2.frz n = some (r, d, a) → r = encO (b.1.2 n)
variable (hB : ∀ s, I s → Base E cap k0 (cap.kg + 1) s.1 s.2 ∧ s.2.s.lin = [] ∧ s.2.s.disks = [] ∧ Truth E s.1 s.2)
include hB

theorem end_L (a : SL) (b : (World × Lb) × XS) (hR : RelL U cap E I a b) : badL U E ((), a) ≤ badY cap ((), b) := by
  obtain ⟨⟨s, tab⟩, t⟩ := a
  obtain ⟨s', x⟩ := b
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR
  dsimp only at r1 r2 r3 r4 r5 r6
  subst r1 r2
  have nn : 0 ≤ badY cap ((), (s, x)) := Skel.lsum_nonneg fun _ _ => ind_nonneg _
  by_cases c : ∀ j, j < cap.kg → ¬ BadX j x
  · have ev : t.1.2 = x.g.s.v := r3.2.1.v
    have : badL U E ((), ((s, x.tab), t)) = 0 := by
      show ind (decide (Tied U s.1 s.2 x.tab ∧ ¬ Consistent U E s.1 t.1.2)) = 0
      rw [ev, decide_eq_false fun z => z.2 (consistent r4 (r5.1.pub r4) z.1 r6 (hB _ r3.2.2.1).2.2.2 r3.2.2.2 c r5.2)]; rfl
    rw [this]; exact nn
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 c
    obtain ⟨hj, hb⟩ := Classical.not_imp.1 hj
    have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (BadX j x))) (fun _ _ => ind_nonneg _)
      (List.mem_range.2 hj)
    simp only [decide_eq_true (Classical.not_not.1 hb)] at this
    exact Rat.le_trans (ind_le_one _) this

theorem step_L (hK : Keeps (gv E cap) I)
    (hS : ∀ s q τ r, I s → ((gv E cap s q).run lz τ).Supp r → ∀ n a, secAt s.2 n = some a → secAt r.1.2.2 n = some a)
    (a : SL) (b : (World × Lb) × XS) (c : CL) (hR : RelL U cap E I a b) (f : (Ans ⊕ VB) × SL → Rat)
    (f' : (Ans ⊕ VB) × ((World × Lb) × XS) → Rat) (hf : ∀ a t t', RelL U cap E I t t' → f (a, t) ≤ f' (a, t')) (f1 : ∀ r, f r ≤ 1)
    (f0 : ∀ r, 0 ≤ f' r) : (wrap (ctrlL U cap E) (trS E cap) a c).E f ≤ (wrap (ctrlY U cap E) (xstep E cap) b c).E f' := by
  obtain ⟨⟨⟨s, lb⟩, tab⟩, t⟩ := a
  obtain ⟨s', x⟩ := b
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR
  dsimp only at r1 r2 r3 r4 r5 r6
  subst r1 r2
  dsimp only at r4 r5 r6
  have eh : t.1.1 = x.h := r3.2.1.h
  have run1 : ∀ (q : Cmd) (x' : XS) (N : Nat → Prop), RelX I t x' → x'.h = x.h →
      Along (ctrl U cap E false s q) x.h (KW U [] (proj x')) → Seeds N (ctrl U cap E false s q) →
      (∀ n, N n → x'.frz n ≠ none) → (∀ n r d a, x'.frz n = some (r, d, a) → r = encO (lb n)) →
      ((ctrl U cap E false s q).run (trS E cap) t).E (fun r => f (.inl r.1.1, (((r.1.2, lb), x'.tab), r.2))) ≤
        (((liftX (ctrl U cap E false s q)).map fun r => ((Sum.inl r.1 : Ans ⊕ VB), (r.2, lb))).run (xstep E cap) x').E
          fun r => f' (r.1.1, (r.1.2, r.2)) := fun q x' N a1 a2 a3 a4 a5 a6 => by
    rw [E_run_map]
    refine prog_x hK hB hS _ t x' a1 (eh ▸ safe_and (PA.safe_ctrl false r4 q) (along_all a3 (wr_ctrl U cap E false r5.2 q))) a4 a5 _ _
      (fun _ => f1 _) (fun _ => f0 _) fun a t' u p r c1 c2 => hf _ _ _ ⟨rfl, c1.symm, r, ?_, ⟨?_, p.2.2⟩, c2 ▸ a6⟩
    · have e : t'.1.1 = u.h := r.2.1.h
      show PA.Inv U E a.2 u.h cap
      rw [← e]; exact p.1
    · have : proj u = proj x' := by unfold proj; rw [c2]
      show WI U a.2 u.h [] (proj u)
      have e : t'.1.1 = u.h := r.2.1.h
      rw [this, ← e]; exact p.2.1
  simp only [wrap, E_map]
  rcases c with (q | e) | c
  · simp only [ctrlL, ctrlB, ctrlY, E_run_map]
    cases h2 : preFix s q with
    | none =>
      have := plain_ok r4 r5.1 q fun _ _ e => by subst e; exact h2
      have z := run1 q x _ r3 rfl this.1 this.2 (fun _ c => c.elim) r6
      rw [E_run_map] at z; simp only [E_run_map]; exact z
    | some z =>
      obtain ⟨n, r, d⟩ := z
      obtain ⟨u, y, rfl⟩ : ∃ u y, q = .reply u y := by cases q <;> first | exact ⟨_, _, rfl⟩ | cases h2
      obtain ⟨⟨i, cs, pas⟩, b1, b2, b3, b4⟩ := fix_ok r4 r5.1 h2 (encO (lb n))
      obtain ⟨a, ha⟩ := (hB _ r3.2.2.1).2.2.2.passed n i cs _ (r4.1.par b1) b2 pas
      simp only [run, E_bind, xstep, E_pure]
      have ha : secAt x.g n = some a := ha
      rw [ha]
      by_cases c : x.frz n = none
      · rw [if_pos c]
        have pn : proj x n = none := by unfold proj; rw [c]; rfl
        rw [if_pos pn] at b4
        refine run1 _ { x with frz := upd x.frz n (some (encO (lb n), d, a)) } _ ⟨r3.1, r3.2.1, r3.2.2.1, fun m r' d' a' e => ?_,
          fun m i v e => ?_⟩ rfl ?_ b3 (fun m e => ?_) fun m r' d' a' e => ?_
        · by_cases z : m = n
          · subst z; have e : upd x.frz m _ m = _ := e
            rw [PA.upd_self] at e; cases e; exact ha
          · have e : upd x.frz n _ m = _ := e
            rw [PA.upd_ne _ _ z] at e; exact r3.2.2.2.1 m r' d' a' e
        · show upd x.frz n _ m ≠ none
          by_cases z : m = n
          · rw [z, PA.upd_self]; nofun
          · rw [PA.upd_ne _ _ z]; exact r3.2.2.2.2 m i v e
        · have : proj { x with frz := upd x.frz n (some (encO (lb n), d, a)) } = upd (proj x) n (some (encO (lb n), d)) :=
            funext fun m => by
              show (upd x.frz n _ m).map _ = _
              by_cases z : m = n
              · rw [z, PA.upd_self, PA.upd_self]; rfl
              · rw [PA.upd_ne _ _ z, PA.upd_ne _ _ z]; rfl
          rw [this]; exact b4
        · show upd x.frz n _ m ≠ none
          rw [e, PA.upd_self]; nofun
        · have e : upd x.frz n _ m = _ := e
          by_cases z : m = n
          · subst z; rw [PA.upd_self] at e; cases e; rfl
          · rw [PA.upd_ne _ _ z] at e; exact r6 m r' d' a' e
      · rw [if_neg c]
        have pn : proj x n ≠ none := by unfold proj; cases e : x.frz n <;> simp_all
        rw [if_neg pn] at b4
        exact run1 _ x _ r3 rfl b4 b3 (fun m e => e ▸ c) r6
  · simp only [ctrlL, ctrlB, ctrlY]
    split
    · rw [E_run_map, E_run_fail, E_run_fail]; exact Rat.le_refl
    · rename_i nf
      simp only [Prog.map, Prog.bind, run, E_pure]
      refine hf _ _ _ ⟨rfl, rfl, r3, r4, r5, fun n r d a z => ?_⟩
      have ne : n ≠ e.1 := fun q => nf (q ▸ ((r5.1.pub r4).fix n r d (by unfold proj; rw [z]; rfl)).1)
      rw [r6 n r d a z]
      show encO (lb n) = encO (label lb e.1 e.2 n)
      unfold label; split
      · rw [PA.upd_ne _ _ ne]
      · rfl
  · simp only [ctrlL, ctrlY, askTie, run, E_bind, E_pure, xstep, E_map]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, r3, r4, r5, r6⟩
end

theorem bound_L (U : Setup) (cap : Caps) (E : Env) (A : AY) (q : Nat) (hA : Budget isR A q) :
    (((A.via (ctrlL U cap E) (({}, fun _ => none), [])).via (vault E) .init).out (low engI cap.run)).Pr
      (fun r => decide (Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent U E r.1.2.1.1 r.2))
      ≤ cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407) := by
  obtain ⟨I, I0, hK, hB, hS⟩ := partV E cap
  have r0 : RelL U cap E I ((({}, fun _ => none), []), (([], .init), ([], List.replicate cap.run none))) (({}, fun _ => none), {}) :=
    ⟨rfl, rfl, ⟨⟨rfl, fun _ _ c => (nomatch c), fun _ _ _ ⟨_, _, _, c⟩ => (nomatch c), fun _ _ c => (nomatch c)⟩,
      ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩, I0, fun _ _ _ _ c => (nomatch c), fun _ _ _ c => (nomatch c)⟩, PA.inv_init,
      ⟨wi_init, Wr.init⟩, fun _ _ _ _ c => nomatch c⟩
  exact Rat.le_trans (le_of_eq' (eq_runL U cap E A)) (Rat.le_trans (run_sim1 (RelL U cap E I) (step_L hB hK hS) A _ _ r0
    (badL U E) (badY cap) (fun _ a b c => end_L hB a b c) (fun _ => ind_le_one _)
    fun _ => Skel.lsum_nonneg fun _ _ => ind_nonneg _) (le_boundY U cap E A q hA))

theorem _root_.E2E.SKC.hopL : StmtL := by
  intro U cap A qT hA
  have cl : SysClose (1 / 2 ^ 384) eng engI := PG.eng_close (PG.inv_pow_nonneg 384) (fun R ok hk => by
    cases h : R.kind with
    | batch => exact if p : R.pk then hopEP R ok p else hopEB R ok h p
    | keygen => exact hopEK R ok h
    | reshare => exact absurd h hk) hopER
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (cl.vec cap.run))
  rw [Rat.zero_add] at lo
  have nn : (0 : Rat) ≤ cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + qT / 2 ^ 407) :=
    Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384)) (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.add_nonneg (PG.inv_pow_nonneg 258) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))))
  refine E_le_const _ nn fun E _ => ?_
  refine Rat.le_trans (lo _ _ _ (test_ind _)) ?_
  rw [Rat.add_comm]
  exact Rat.add_le_add_left.mpr (bound_L U cap E (A E) qT (hA E))

end E2E.SKC.W
