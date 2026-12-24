import AccountVoids.LiteralPrivacy
import AccountVoids.VoidCore
/-! Literal voids on the core: the designs, and what the transfer asks of them. The word type is read only to give names for the machine's books: on free terms the idle party's keys get names, and the zero key gets the public name adv 0. Build is still given 0 (LiteralVoids). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LiteralVoids
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Sort LedgerRules.Priv.TallyMatch List Classical
noncomputable def put (t : Term) {W} (d : W) : W := if h : Term = W then cast h t else d
noncomputable def keyN (P : Par) (s : Acct) {W} (x : W) : W := if h : ∃ j, HEq x (zk P s j) then put (nm s h.choose) x else x
noncomputable def idl (s : Acct) {W} (x : W) : Bool := decide (HEq x (Term.seed s.1))
/-- the recursive view and the node, paying voids on pk = 0 when a request names s -/
noncomputable abbrev LV (P : Par) (Hs : Hist) (em : Bool) (s : Acct) : Design := fun _ _ o => litV o P Hs em (put (.adv 0) (o.num 0)) (keyN P s) (idl s)
noncomputable abbrev LN (P : Par) (Hs : Hist) (em : Bool) (s : Acct) : Design := fun _ _ o => litN o P Hs em (put (.adv 0) (o.num 0)) (keyN P s) (idl s)
theorem put_eq (t d : Term) : put t d = t := dif_pos rfl
variable {P : Par} {s : Acct} {em : Bool} {a : List Acct} {C : List Role} {mde : Mode} {B adm : List Ev → Bool} {L : Leak}
theorem key_eq (p j) : keyN P s (zk P (p, 0) j) = if p = s.1 then nm s j else zk P (p, 0) j := by
  have i : ∀ {k}, HEq (zk P (p, 0) j) (zk P s k) → p = s.1 ∧ j = k := fun h => by
    have := eq_of_heq h; simp only [zk, PK.pk, ChainCircuits.pak, pakV, LedgerRules.ChainCircuits.key, symOps, Term.ofList, Term.h.injEq, Term.cons.injEq, Term.seed.injEq, Term.num.injEq, Int.natCast_inj] at this; tauto
  unfold keyN; split
  · next h => rw [put_eq, if_pos (i h.choose_spec).1, ← (i h.choose_spec).2]
  · next h => exact (if_neg fun e => h ⟨j, by subst e; rfl⟩).symm
theorem idl_eq (p) : idl s (Term.seed p) = decide (p = s.1) := by simp [idl]
theorem lits {Hs} (hv : P.vt = .empty) (h : ∀ lt, letI : TermBytesModel.Src := ⟨lt, s, P⟩
      (∃ _ : TermBytesModel.CM (litV TermBytesModel.Src.o P Hs em (.adv 0) (keyN P s) (idl s)) fun t => coreV t.o P em Hs (fun _ => 0) (arch t.o P Hs), TermBytesModel.Laws (litV TermBytesModel.Src.o P Hs em (.adv 0) (keyN P s) (idl s))) ∧
      ∃ _ : TermBytesModel.CM (litN TermBytesModel.Src.o P Hs em (.adv 0) (keyN P s) (idl s)) fun t => node P Hs em none t.W t.o, TermBytesModel.Laws (litN TermBytesModel.Src.o P Hs em (.adv 0) (keyN P s) (idl s))) :
    Lit P s (LV P Hs em s) (fun _ _ o => coreV o P em Hs (fun _ => 0) (arch o P Hs)) ∧ Lit P s (LN P Hs em s) (node P Hs em none) := by
  have k : ∀ p (x : Term), (if idl s (Term.seed p) then .seed p else x) = if p = s.1 then .seed p else x := fun p x => by simp only [idl_eq, decide_eq_true_eq]
  refine ⟨⟨fun lt => ?_, hv, fun _ _ => rfl, fun _ => key_eq, fun _ _ _ => k .., fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, ⟨fun lt => ?_, hv, fun _ _ => rfl, fun _ => key_eq, fun _ _ _ => k .., fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  · have := (h lt).1; rw [← put_eq (.adv 0) (.num 0)] at this; exact this
  · have := (h lt).2; rw [← put_eq (.adv 0) (.num 0)] at this; exact this
theorem of_fit {D' D ok g} (l : Lit P s D' D) (F : VoidMachine.Fit (VoidMachine.rule P s) D a C s ok mde B (VoidMachine.vq g s adm)) (j : ∀ o, (D Term o).joint = false) (m : ∀ x, B x = true → inPool g x = true)
    (o : ok = (fun _ => True) ∨ ok = ends) : Fit P D' D a C s ok mde B (VoidMachine.vq g s adm) := by
  have an := @Bool.and_eq_true_iff; have cl := fun x b => inPas_cls (an.1 (m x b)).1
  refine ⟨l, j, cl, fun l t => ?_, fun _ _ h => ?_, fun x b q => all_eq_true.2 fun e u => ?_, F.serv, F.q, F.vd, F.fl⟩
  · obtain ⟨m, x, y, z⟩ := push (P := P) (s := s) t; exact ⟨m, x, y, by rcases o with rfl | rfl; exact id; exact z⟩
  · rcases o with rfl | rfl; exact id; exact pull_ends h
  · have i := all_eq_true.1 (an.1 (an.1 (an.1 q).1).1).1 e u; have c := all_eq_true.1 (cl x b).1 e u
    cases e with
    | plan => exact (an.1 (an.1 i).1).1 | pressX => cases c | reveal x => cases x <;> exact i | _ => exact i
theorem all1 {D' D Q} (F : Fit P D' D a C s (fun _ => True) mde B Q) (h : AllAt D mde B L a C) : AllAt D' mde (fun x => B x && Q x) L a C :=
  let h := VoidMachine.all_o.1 h; VoidMachine.all_o.2 ⟨⟨priv_v F h.1.1, count_v F h.1.2⟩, whole_v F h.2⟩
theorem allQuad {D' D Q} (F : Fit P D' D a C s ends mde B Q) (h : QuadSorting.All D mde B L a C) : QuadSorting.All D' mde (fun x => B x && Q x) L a C := ⟨⟨priv_v F h.1.1, count_v F h.1.2⟩, whole_v F h.2⟩
theorem fits {two R} (d : Dials P two) [Lives P two R] (m : ∀ x, B x = true → inPool (dialOf P two R) x = true) :
    Fit P (LV P (hGap P two R) em s) (designV P two R em) a C s (fun _ => True) mde (cook em B) (VoidMachine.vq (dialOf P two R) s adm) ∧
    Fit P (LN P (hGap P two R) em s) (designN P two R em none) a C s (fun _ => True) mde (chain C (cook em B)) (VoidMachine.vq (dialOf P two R) s adm) :=
  have an := @Bool.and_eq_true_iff; have : TermBytesModel.Emp P := ⟨d.vt⟩; have l := lits d.vt fun lt => letI : TermBytesModel.Src := ⟨lt, s, P⟩; ⟨⟨_, TermBytesModel.lawsGap.1⟩, _, TermBytesModel.lawsGap.2⟩
  ⟨of_fit l.1 (VoidMachine.fits d m).1 (fun _ => rfl) (fun _ b => m _ (an.1 b).1) (.inl rfl), of_fit l.2 (VoidMachine.fits d m).2 (fun _ => rfl) (fun _ b => m _ (an.1 (an.1 b).1).1) (.inl rfl)⟩
theorem fitsQuad {two d0 m0 R} (h : P.QuadOk two false d0 m0 R) [Flo P (hQuad P two false d0 m0 R)] (m : ∀ x, B x = true → inPool (dialOf P two R) x = true) :
    Fit P (LV P (hQuad P two false d0 m0 R) em s) (QuadSorting.designQuadV P two d0 m0 R em) a C s ends mde (cook em B) (VoidMachine.vq (dialOf P two R) s adm) ∧
    Fit P (LN P (hQuad P two false d0 m0 R) em s) (QuadSorting.nodeQuad P two d0 m0 R em) a C s ends mde (chain C (cook em B)) (VoidMachine.vq (dialOf P two R) s adm) :=
  have an := @Bool.and_eq_true_iff; have : TermBytesModel.Emp P := ⟨h.live.vt⟩; have l := lits h.live.vt fun lt => letI : TermBytesModel.Src := ⟨lt, s, P⟩; ⟨⟨_, TermBytesModel.lawsQuad.1⟩, _, TermBytesModel.lawsQuad.2⟩
  ⟨of_fit l.1 (VoidMachine.fitsQuad h m).1 (fun _ => rfl) (fun _ b => m _ (an.1 b).1) (.inr rfl), of_fit l.2 (VoidMachine.fitsQuad h m).2 (fun _ => rfl) (fun _ b => m _ (an.1 (an.1 b).1).1) (.inr rfl)⟩
end LedgerRules.LiteralVoids
