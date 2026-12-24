import LedgerRules.PassivePrivacy
import LedgerRules.CoalitionNoVerdict
/-! Passive runs with pending lifts: packs may hold several anchors. -/
namespace LedgerRules.Criterion
open TwoOrders LedgerRules.ChainCircuits List PaymentKeys LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
variable (g : CoreLeakView.Dial)
/-- passive; no twin block, no body twice at a lift, inputs of a proof under its anchor (inWild); lifts in reach -/
def inPend (x : List Ev) : Bool := pasv x && noHk x && CoalitionObjects.inWild g x && x.zipIdx.all fun (e, i) =>
  verdict g (x.take i) (setOk e.req) == verdict g (x.take i) e.req
def clsP (y : List Ev) (r : Ev) : Prop := CoalitionObjects.inWild g y.reverse = true ∧ calmE r = true ∧ verdict g y.reverse (setOk r) = verdict g y.reverse r ∧
  match r with | .agg .. | .block .. => PostAnswers.actE (CoreLeakView.run g y.reverse) r = true ∧ CoalitionObjects.obW g y (CoreLeakView.run g y.reverse) r = true | _ => True
variable {g} {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
theorem verd_P (d : DialOk g P) (dl : ∀ lt, StrictTotal lt → Dials g lt P two R) : Verd (design P two R) accts roles (clsP g)
    fun y r => (kindE r == 8 || kindE r == 12) && verdict g y.reverse r == some (some true) := fun lt t ms u m v e r s a fr ⟨n1, n3, n4, n5⟩ => by
  obtain ⟨e', _, a', _, k⟩ := step_said s; cases a.symm.trans a'
  have h := CoalitionObjects.lvA d (dl lt t) r fr n1 s a; have k := k.kind
  cases e with
  | agg a0 b d e f c =>
    have : verdict g u.ev.reverse (.agg a0 b d e f c) = _ := h (by cases m <;> cases k; exact .inl ⟨_, _, _, _, rfl⟩) n5.1 (by cases e <;> exact n5.2) c rfl
    show c = (verdict g u.ev.reverse (.agg a0 b d e f false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.agg a0 b d e f false) from n4]; erw [this]; rfl
  | block a0 b d e f hon c =>
    cases hon; cases n3
    have z : verdict g u.ev.reverse (.block a0 b d e f true c) = verdict g u.ev.reverse (.block 0 b 0 e [] true c) := by
      simp only [verdict, CoreLeakView.lowerEv, CoreLeakView.put?, ite_true]; split <;> split <;> rfl
    have : verdict g u.ev.reverse (.block 0 b 0 e [] true c) = _ := z.symm.trans (h (by cases m <;> cases k; exact .inr ⟨_, _, rfl⟩) n5.1 n5.2 c rfl)
    show c = (verdict g u.ev.reverse (.block 0 b 0 e [] true false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.block 0 b 0 e [] true false) from n4]; erw [this]; rfl
  | absorb _ _ _ b => cases b <;> rfl
  | _ => rfl
theorem wild_suf : ∀ (z : List Ev) {x}, PostAnswers.actv g (z ++ x) = true ∧ CoalitionObjects.obw g (z ++ x) = true → PostAnswers.actv g x = true ∧ CoalitionObjects.obw g x = true
  | [], _, h => h | _ :: z, _, h => wild_suf z ⟨(Bool.and_eq_true_iff.1 h.1).2, (Bool.and_eq_true_iff.1 h.2).2⟩
theorem inP_of {x : List Ev} (h : inPend g x.reverse = true) : InA (clsP g) x := by
  simp only [inPend, CoalitionObjects.inWild, reverse_reverse, Bool.and_eq_true, all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rintro e y ⟨z, rfl⟩
  have m : e ∈ (z ++ e :: y).reverse := by simp
  have c := pasv_calm h1 e m
  have k := h4 (e, y.length) (mem_zipIdx_iff_getElem?.2 (by simp))
  rw [show (z ++ e :: y).reverse.take y.length = y.reverse by simp] at k
  obtain ⟨a, b⟩ := wild_suf z h3
  obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 a; obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 b
  refine ⟨c, all_eq_true.1 h2 e m, by simp only [CoalitionObjects.inWild, reverse_reverse, a2, b2, Bool.and_self], (req_calm e).1.trans c, k, ?_⟩
  cases e with
  | agg _ _ _ op => exact ⟨a1, by cases op <;> exact b1⟩
  | block _ _ _ _ _ hon => cases hon; cases c; exact ⟨rfl, Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 b1).1, rfl⟩⟩
  | absorb _ _ _ hon => cases hon <;> trivial
  | _ => trivial
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R) (mde : Mode) [Lives P two R]
include hP hv hl hw
theorem twins_P : Twins P two R (dialOf P two R) mde (inPend (dialOf P two R)) := by
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R
  have c : ∀ {x}, inPend (dialOf P two R) x = true → calm x = true ∧ noHk x = true ∧ pasv x = true := fun h => by
    simp only [inPend, Bool.and_eq_true] at h; exact ⟨all_eq_true.2 (pasv_calm h.1.1.1), h.1.1.2, h.1.1.1⟩
  have T := fun accts roles (p : KP P two R accts roles) (gd : p.good mde (inPend (dialOf P two R)) = true) =>
    twin_K hP hv hl (verd_P d dl) p (inP_of (Bool.and_eq_true_iff.1 gd).2) (fairAny (good_fair gd).1)
  refine ⟨fun _ => c, fun _ _ p r gd a => ?_, fun _ _ p gd => (T _ _ p gd).2 fun j x m => ?_, fun _ _ p gd => ?_⟩
  · have t := (T _ _ p gd).1 r a
    exact ⟨t.1, good_nm gd t.1 (t.2.1 _), t.2.2.2.1, fun j e h => (t.2.2.2.2 j e h).2⟩
  · have k := c (Bool.and_eq_true_iff.1 gd).2
    exact (((pkO_K (by rw [hv]; rfl) _ _ p k.1 k.2.1).2.2 j).2 x m).2
  · obtain ⟨f, b⟩ := Bool.and_eq_true_iff.1 gd
    have o := CoalitionObjects.obeys_wild d dl p (Bool.and_eq_true_iff.2 ⟨f, by simp only [inPend, Bool.and_eq_true] at b; exact b.1.2⟩)
    exact sim_run d p.ok (by simpa only [pasv, Play.x, all_reverse] using (c b).2.2) (good_fair gd).1
      fun a m b u v e r s => (o a m b u v e r s).imp_left fun h => by cases m <;> first | exact h | trivial
theorem pend_K (dc) : let g := dialOf P two R
    let Law B L := (PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L) ∧ Whole (design P two R) mde B L
    Law (inPend g) (leakK g) ∧ Law (fun x => inPend g x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => inPend g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  (twins_P R hP hv hl hw mde).three (dial_ok hP hv R) ⟨rfl, rfl, fun _ => rfl⟩ dc
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.pend_K
