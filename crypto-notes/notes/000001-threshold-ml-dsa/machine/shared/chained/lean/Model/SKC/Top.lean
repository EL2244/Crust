import Model.SKC.Fold
import Model.SK.Given
namespace E2E.SKC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SR
attribute [local irreducible] unifT
variable {K : Kem1}

noncomputable def runL (U : Setup) (cap : Caps) (E : Env) (B : Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit) :=
  (B.via (ctrlL U cap E) (({}, fun _ => none), [])).via (vault E) .init
noncomputable def badL (U : Setup) (E : Env) (r : (Unit × ((World × Lb) × TieTab)) × VSt) : Bool :=
  decide (Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent U E r.1.2.1.1 r.2)
theorem ext_ctrlL (c : Cx) (B : Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit) (s : World × Lb) (v : Fr.VS) (tt : TieTab)
    (f : Unit × ((World × Lb) × Fr.VS) × TieTab → Rat) : (B.run (ext (univ VB) (stB c)) ((s, v), tt)).E f =
      (B.run (Prog.wrap (ctrlL c.W c.cap c.E) (vst c.E c.cap (unifT Om))) ((s, tt), v)).E fun r => f (r.1, (r.2.1.1, r.2.2), r.2.1.2) := by
  induction B generalizing s v tt with
  | ret a => simp only [run, E_pure]
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b s v tt
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [run, E_bind, ext, stB, Prog.wrap, ctrlL, E_map, E_run_map]
      exact E_congr _ fun r : (Ans × World × Lb) × Fr.VS => ih (.inl r.1.1) r.1.2 r.2 tt
    | inr p =>
      simp only [run, E_bind, ext, Prog.wrap, ctrlL, E_map, E_pure]
      exact E_congr _ fun r => ih (.inr r.1) s v r.2
theorem lazy_eq (c : Cx) (B : Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit) :
    (B.run (Prog.wrap (ctrlL c.W c.cap c.E) (vst c.E c.cap (unifT Om))) ((({}, fun _ => none), []), (iw0 c.cap).2)).E
      (fun r => ind (badL c.W c.E ((r.1, r.2.1), r.2.2.1))) = ((runL c.W c.cap c.E B).out (low engL c.cap.run)).Pr (badL c.W c.E) := by
  have i0 : ∀ (n : Nat) (G : List LSt → Rat), (iid (Dist.pure (none : LSt)) n).E G = G (List.replicate n none) := fun n => by
    induction n with
    | zero => intro G; simp [iid]
    | succ n ih => intro G; simp only [iid, E_bind, E_pure, E_map, ih]; rfl
  have i2 : ∀ G : Fr.LS → Rat, (low engL c.cap.run).init.E G = G ([], List.replicate c.cap.run none) := fun G =>
    (E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (i0 _ _)))
  have a := E_run_via (vault c.E) (Fr.lst c.cap (unifT Om)) (B.via (ctrlL c.W c.cap c.E) (({}, fun _ => none), [])) .init
    ([], List.replicate c.cap.run none) fun r : (Unit × ((World × Lb) × TieTab)) × Fr.VS => ind (badL c.W c.E (r.1, r.2.1))
  have b := E_run_via (ctrlL c.W c.cap c.E) (vst c.E c.cap (unifT Om)) B (({}, fun _ => none), []) (iw0 c.cap).2
    fun r : Unit × ((World × Lb) × TieTab) × Fr.VS => ind (badL c.W c.E ((r.1, r.2.1), r.2.2.1))
  unfold Prog.out Dist.Pr runL
  rw [E_map, E_bind]
  exact ((i2 _).trans (a.trans b)).symm
theorem lazy_eng (U : Setup) (cap : Caps) (A : AdvL) : failL U cap A engL ≤ failL U cap A eng := by
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (Fr.engL_close.vec cap.run))
  rw [Rat.zero_add, Rat.mul_zero] at lo
  refine E_mono _ fun E => Rat.le_trans (lo _ _ _ (test_ind _)) (le_of_eq' (Rat.add_zero _))

theorem noGood_le (hL : StmtL) (hR : StmtRows) (hT : StmtLift K) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool)
    (small : np ≤ 2 ^ 120) (A : RAdv K Unit) {qR qM : Nat} (h1 : ∀ E, Budget RCmd.isRo (A E) qR) (h2 : ∀ E, Budget RCmd.isMsg (A E) qM) :
    rplay U cap np named (Borne U) A (rbroken U) (boxISys K cd nk cm true false) ≤
      cap.run * (1 / 2 ^ 249) + cap.kg * (1 / 2 ^ 147 + (qR + 49 * qM : Nat) / 2 ^ 407) := by
  let cx : Env → Cx := fun E => ⟨cd, U, cap, E, np, nk, cm, named, small⟩
  have ex : ∀ E, ∃ B : Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit, Budget isR B (qR + 49 * qM) ∧
      En.valL (cx E) (rbroken U E) (A E) {} ({}, {}) ≤ ((runL (wide U cap) cap E B).out (low engL cap.run)).Pr (badL (wide U cap) E) := fun E => by
    obtain ⟨B, b1, b2⟩ := mid_out (c := cx E) hT (A E) qR qM (h1 E) (h2 E) {} ({}, {}) ([], [])
    obtain ⟨B', c1, c2⟩ := hR _ _ _ B _ b1
    refine ⟨B', c1, Rat.le_trans (val_hi (cx E) (A E) {} ({}, {}) {} (En.z0 cap) (fun _ => none) (En.rinv0 _)
      ⟨⟨fun _ m => (nomatch m), fun _ _ _ _ _ m => nomatch m⟩, fun _ _ m => nomatch m⟩ Link.init fun _ => rfl) (Rat.le_trans (hi_mid (cx E) (A E) {} (En.z0 cap) _ []
        ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩) (Rat.le_trans (b2 (iw0 cap) _ [] fun _ => rfl) ?_))⟩
    refine Rat.le_trans (c2 _ (stB (cx E)) _ (pay1 (cx E))
      (fun r => ind (badL (wide U cap) E ((r.1, r.2.1.1, r.2.2), r.2.1.2.1))) (fun a t tb tb' g => ?_) (fun a t tb tt g => ?_)
      fun _ => ind_nonneg _) (le_of_eq' ((ext_ctrlL (cx E) B' _ _ _ _).trans (lazy_eq (cx E) B')))
    · unfold pay1 pay
      by_cases y : Tied1 (cx E).W t.1.1 t.1.2 (look tb) ∧ ¬ Consistent (cx E).W (cx E).E t.1.1 t.2.1
      · have y' : Tied1 (cx E).W t.1.1 t.1.2 (look tb') ∧ ¬ Consistent (cx E).W (cx E).E t.1.1 t.2.1 := ⟨y.1.mono g, y.2⟩
        dsimp only; rw [decide_eq_true y']; exact ind_le_one _
      · dsimp only; rw [decide_eq_false y]; exact ind_nonneg _
    · unfold pay1 pay badL
      by_cases y : Tied1 (cx E).W t.1.1 t.1.2 (look tb) ∧ ¬ Consistent (cx E).W (cx E).E t.1.1 t.2.1
      · have y' : Tied (wide U cap) t.1.1 t.1.2 tt ∧ ¬ Consistent (wide U cap) E t.1.1 t.2.1 := ⟨y.1.rows g, y.2⟩
        dsimp only; rw [decide_eq_true y']; exact ind_le_one _
      · dsimp only; rw [decide_eq_false y]; exact ind_nonneg _
  obtain ⟨B, hB⟩ := axiomOfChoice ex
  refine Rat.le_trans ?_ (Rat.le_trans (lazy_eng (wide U cap) cap B) (hL (wide U cap) cap B _ fun E => (hB E).1))
  unfold rplay rprog failL
  refine E_mono _ fun E => Rat.le_trans (le_of_eq' ?_) (hB E).2
  have i1 : ∀ F : SB K → Rat, (boxISys K cd nk cm true false).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact (i1 _).trans (E_run_bind ..)

end E2E.SKC
