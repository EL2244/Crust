import Model.AS.PDefs
import Model.AS.LaWCorruption
import Model.AL.Main
import Model.PC.Sim
/-! From the parties on the true runs to the guard, for events that read the vault. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL E2E.AD
open E2E.PC (Along Wr)
variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {α : Type}

theorem safe_valS {T : Prog VQA VAA α} {P : α → VHA → Prop} (H : SafeA G E nC cap T [] P) (Ev : α → VSt → Prop)
    (W : α → VHA → VSt → Prop) (e : ∀ x h v, P x h → Ev x v → W x h v) :
    ((T.via (vaultA G E) .init).out (lowA engA cap.run)).Pr (fun r => decide (Ev r.1 r.2)) ≤ valS G E nC cap engA W T := by
  obtain ⟨I, h0, hI⟩ := hopA1A G E nC cap
  have a : ((T.via (vaultA G E) .init).out (lowA engA cap.run)).Pr (fun r => decide (Ev r.1 r.2)) =
      (vaultSysA G E engA cap.run).init.E fun s => (T.run (vaultSysA G E engA cap.run).step s).E fun r => ind (decide (Ev r.1 r.2.1)) := by
    refine ((E_map _ _ _).trans (E_bind _ _ _)).trans (Eq.trans (E_congr _ fun t => ?_) (E_map _ _ _).symm)
    exact E_run_via (vaultA G E) (lowA engA cap.run).step T .init t fun r => ind (decide (Ev r.1 r.2.1))
  rw [a]
  refine Rat.le_trans (E_mono_supp fun s hs => SafeA.run hI (guardA G E nC cap _).step (fun _ _ => rfl) T [] s (h0 s hs) H _
    (fun r => ind (decide (W r.1 r.2.1 r.2.2.1))) fun x h t p _ => ?_) (le_of_eq' (by simp only [valS, Pr, guardA, E_map]))
  by_cases y : Ev x t.1
  · rw [decide_eq_true (e x h t.1 p y)]; exact ind_le_one _
  · rw [decide_eq_false y]; exact ind_nonneg _
/-- A command keeps InvA, and what holds along it. -/
theorem safe_cmd {z : Setup × World} {g : VHA} (I : InvA E nC cap z g) (x : Cmd) {Q : World → VH → Prop}
    (b : Along (ctrl z.1 cap E false z.2 x) (flat g) fun r h => Q r.2 h) (c : Barred z.1 z.2 x → Q z.2 (flat g)) :
    SafeA G E nC cap (ctrlA cap E false z (.c x)) g fun r g' => InvA E nC cap r.2 g' ∧ r.2.1 = z.1 ∧ Q r.2.2 (flat g') := by
  have a : PA.Safe E cap (ctrl1 z.1 cap E false z.2 x) (flat g) fun r h => Q r.2 h := by
    unfold ctrl1; split
    · exact c ‹_›
    · exact (PC.safe_and (P.safe_ctrl false I.inv x) b).mono fun _ _ y => y.2
  have both : ∀ {T : Prog VQA VAA (AnsA × Setup × World)} {g P P'}, SafeA G E nC cap T g P → SafeA G E nC cap T g P' →
      SafeA G E nC cap T g fun x h => P x h ∧ P' x h := fun {T} => by
    induction T with
    | ret => exact And.intro
    | ask q k ih => exact fun a b => ⟨a.1, fun y hy => ih y (a.2 y hy) (b.2 y hy)⟩
    | coin d k ih => exact fun a b y hy => ih y (a y hy) (b y hy)
  exact both (safe_ctrlA false z g (.c x) I) ((safe_lift a (xs_ctrl false I.inv I.sets x)).bind fun r g' y => ⟨rfl, y.1⟩)
theorem along_triv (T : Prog VQ VA α) (h : VH) : Along T h fun _ _ => True := by
  induction T generalizing h with
  | ret => trivial
  | ask q k ih => exact fun a _ => ih a _
  | coin d k ih => exact fun b _ => ih b h
theorem safe_cor {z : Setup × World} {g : VHA} (I : InvA E nC cap z g) (D i) :
    SafeA G E nC cap (ctrlA cap E false z (.corrupt D i)) g fun r g' => InvA E nC cap r.2 g' ∧
      r.2 = (z.1.addOn D i, killed z.1 D i z.2) ∧ flat g' = remark (placesOf z.1 D i z.2) (flat g) :=
  have H := safe_ctrlA (G := G) false z g (.corrupt D i) I
  And.intro H.1 fun a ha => by
    cases a with
    | a => exact ha.elim
    | opened l d => exact ⟨H.2 _ ha, rfl, rfl⟩
theorem safe_wr (z : Setup × World) (g : VHA) (q : CmdA) (I : InvA E nC cap z g ∧ Wr z.2) :
    SafeA G E nC cap (ctrlA cap E false z q) g fun r g' => InvA E nC cap r.2 g' ∧ Wr r.2.2 := by
  cases q with
  | c x => exact (safe_cmd (Q := fun s _ => True ∧ Wr s) I.1 x (PC.along_all (along_triv _ _) (PC.wr_ctrl _ cap E false I.2 x))
      fun _ => ⟨trivial, I.2⟩).mono fun _ _ y => ⟨y.1, y.2.2.2⟩
  | corrupt D i => exact (safe_cor I.1 D i).mono fun _ _ y => ⟨y.1, by rw [y.2.1]; exact I.2⟩

end E2E.AS
