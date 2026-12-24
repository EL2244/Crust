import Model.AS.Fold
import Model.SKC.Rows
/-! Reports and stored shares are sound, over the store. -/
namespace E2E.AS.Fo
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AX E2E.AL E2E.AR.En
open E2E.SKC (TP TK isR ext Lb Tied Tied1)
attribute [local irreducible] unifT
variable {K : Kem1}

noncomputable def badL (E : Env) (r : (Unit × (((Setup × World) × Lb) × TieTab)) × VSt) : Bool :=
  decide (Tied r.1.2.1.1.1 (standing r.1.2.1.1.1 r.1.2.1.1.2) r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent r.1.2.1.1.1 E r.1.2.1.1.2 r.2)
theorem ext_ctrlL (cap : Caps) (E : Env) (B : Prog ((CmdA ⊕ Nat × Y) ⊕ TK) (AnsA ⊕ VB) Unit) (s : (Setup × World) × Lb) (v : AR.Fr.VS)
    (tt : TieTab) (f : Unit × SB1 × TieTab → Rat) : (B.run (ext (univ VB) (stB cap E)) ((s, v), tt)).E f =
      ((B.via (ctrlL cap E) (s, tt)).run (vstA .one E cap) v).E fun r => f (r.1.1, (r.1.2.1, r.2), r.1.2.2) := by
  induction B generalizing s v tt with
  | ret a => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s v tt
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [via, run, E_bind, E_run_bind, ext, stB, Prog.wrap, ctrlL, E_map, E_run_map]
      exact E_congr _ fun r => ih (.inl r.1.1) r.1.2 r.2 tt
    | inr p =>
      simp only [via, run, E_bind, ext, Prog.bind, ctrlL, E_map]
      exact E_congr _ fun r => ih (.inr r.1) s v r.2
theorem ind_of {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : ind (decide p) ≤ ind (decide q) := by
  by_cases y : p
  · rw [decide_eq_true (h y)]; exact ind_le_one _
  · rw [decide_eq_false y]; exact ind_nonneg _
theorem pay_mono (E : Env) (a t) (tb tb' : Table TP Big) (g : ∀ p z, look tb p = some z → look tb' p = some z) :
    pay1 E (a, t, tb) ≤ pay1 E (a, t, tb') := by unfold pay1 pay; exact ind_of fun y => ⟨y.1.mono g, y.2⟩
theorem pay_rows (E : Env) (a) (t : SB1) (tb tt) (g : SKC.Rows tb tt) : pay1 E (a, t, tb) ≤ ind (badL E ((a, t.1, tt), t.2.1)) := by
  unfold pay1 pay badL; exact ind_of fun y => ⟨y.1.rows g, y.2⟩
attribute [local irreducible] pay1 badL valL hi mid in
theorem noGood_one (hT : StmtLift K) (St : AllSteps K) (c : Cx) (A : AT K) {qR qM : Nat} (h1 : Budget (RCmdA.cost RCmd.isRo 0) A qR)
    (h2 : Budget (RCmdA.cost RCmd.isMsg 1) A qM) : ∃ B : Prog ((CmdA ⊕ Nat × Y) ⊕ TK) (AnsA ⊕ VB) Unit, Budget isR B (qR + 86 * qM) ∧
      valL c (rbrokenA c.E) A { U := c.U } ({}, {}) ≤ (((B.via (ctrlL c.cap c.E) (((wide c.U c.cap, {}), fun _ => none), [])).via
        (vaultA .one c.E) .init).out (lowA AD.engA c.cap.run)).Pr (badL c.E) := by
  obtain ⟨B, b1, b2⟩ := mid_out hT c A qR qM h1 h2 { U := c.U } ([], [])
  obtain ⟨B', c1, c2⟩ := SKC.hopRows _ _ _ B _ b1
  have a1 := val_hi St A (fun _ => none) (joint0 c c.U) (Past.init c.U) fun _ => rfl
  have a2 := hi_mid c A { U := c.U } c.U (z0 c.cap) (fun _ => none) [] ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have a3 := b2 (wide c.U c.cap, iw0 c.cap) (fun _ => none) [] fun _ => rfl
  have a4 := c2 _ (stB c.cap c.E) (put1 (wide c.U c.cap, iw0 c.cap) fun _ => none) (pay1 c.E)
    (fun r => ind (badL c.E ((r.1, r.2.1.1, r.2.2), r.2.1.2.1))) (pay_mono c.E) (pay_rows c.E) fun _ => by unfold pay1; exact ind_nonneg _
  rw [ext_ctrlL] at a4
  exact ⟨B', c1, Rat.le_trans a1 (Rat.le_trans a2 (Rat.le_trans a3 (Rat.le_trans a4 (vstA_le .one c.E c.cap _ (badL c.E)))))⟩

theorem _root_.E2E.AS.noGoodA (hL : StmtL) (hT : StmtLift K) (St : AllSteps K) : StmtNoGood K := fun cd U cap np nk cm nC sm hU A _ qR qM _ hA => by
  obtain ⟨B, hB⟩ := axiomOfChoice fun E => noGood_one hT St ⟨cd, U, cap, E, np, nk, cm, false, sm⟩ (A E) (hA E).2.1 (hA E).2.2.1
  rw [rplayA_eq cd U cap np nk cm false sm]
  exact Rat.le_trans (E_mono _ fun E => (hB E).2) (hL (wide U cap) nC cap B _ (fun _ => hU _) fun E => (hB E).1)

end E2E.AS.Fo
