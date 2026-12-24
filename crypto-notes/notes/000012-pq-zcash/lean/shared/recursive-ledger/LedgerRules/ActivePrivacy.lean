import LedgerRules.ActiveFrameClause
import LedgerRules.FairRunsFollow
import LedgerRules.PassivePrivacy
/-! The design against an active coalition (hostile keys, presses, answers, offers, forged and mixed blocks): the three clauses of PrivOn under the design's leak
    and under L0 with the anchor's block, on the class of plays of the reduction to L0. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
theorem rect_of {D accts C} (p : Play D accts C) (n : p.named = true) : PostAnswers.Rect accts p.w.ev := fun q m a u => by
  have : (symEnv accts C p.lt).accts.any (·.1 == q) = true := run_back (I := fun w => .reveal (.seed q) ∈ w.ev → _) nofun (fun _ w m v _ _ s i h => by
    obtain ⟨e, _, x, _, t⟩ := TwoOrders.step_said s; rw [x] at h
    refine (List.mem_cons.1 h).elim (fun z => ?_) i; subst z
    have k := t.kind; cases m <;> cases k; cases t; simpa [revOk] using (ite_none s).1) _ rfl p.ok m
  obtain ⟨b, x, y⟩ := List.any_eq_true.1 this
  exact beq_iff_eq.1 y ▸ List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 n).1 b x) a u)
/-- follows the ledger; strangers and helpers read packs that the coalition C has seen; offers are mined only -/
def inActive (g : CoreLeakView.Dial) (_ : List Acct) (C : List Role) (x : List Ev) : Bool :=
  CoalitionObjects.inAct g x && rigid C x.reverse && clean x.reverse
/-- the same for every coalition: strangers read mined packs -/
def inActive0 (g : CoreLeakView.Dial) (x : List Ev) : Bool :=
  CoalitionObjects.inAct g x && rigid [] x.reverse && clean x.reverse
theorem rigid_nil {C} : ∀ {x}, rigid [] x = true → rigid C x = true
  | [], _ => rfl
  | _ :: _, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun v m => ?_, rigid_nil b⟩
    obtain ⟨e, p, q⟩ := List.any_eq_true.1 (List.all_eq_true.1 a v m)
    exact List.any_eq_true.2 ⟨e, p, by cases e <;> first | exact q | simp [pubE] at q⟩
theorem activeBase {g x} (accts C) (h : inActive0 g x = true) : inActive g accts C x = true := by
  simp only [inActive0, inActive, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, rigid_nil h.1.2⟩, h.2⟩
variable {P : Par} {two : Bool} {R : Nat} {g : CoreLeakView.Dial} (d : DialOk g P) (dl : ∀ lt, StrictTotal lt → Dials g lt P two R) (hl : two = true → P.lag = 0) (mde : Mode)
def LawAt (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (accts : List Acct) (C : List Role) : Prop := PrivAt D mde B L accts C ∧ CountAt D mde B L accts C
include d dl hl
theorem law_act {accts C B Lk} (s : ∀ x, B x = true → inActive g accts C x = true)
    (hk : ∀ x y, B x = true → B y = true → LeakEq (Lk C x) (Lk C y) → x.map PostAnswers.hbit = y.map PostAnswers.hbit → HK g C x y) : LawAt (design P two R) mde B Lk accts C := by
  have h : ∀ p : KP P two R accts C, p.good mde B = true → Ac g p := fun p k => by
    obtain ⟨f, b⟩ := Bool.and_eq_true_iff.1 k
    have b := s _ b; simp only [inActive, Bool.and_eq_true, Play.x, List.reverse_reverse] at b
    have k := Bool.and_eq_true_iff.2 ⟨f, b.1.1⟩
    have c := And.intro (CoalitionObjects.fol_act d dl p k).pas (fair_any (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 f).1).1); have o := CoalitionObjects.obeys_act d dl p k
    refine ⟨c.imp_left (PostAnswers.actv_d g), o, fun x m y u v e r s => ?_, ⟨b.1.2, b.2⟩, rect_of p (Bool.and_eq_true_iff.1 f).2⟩
    obtain ⟨_, r', t⟩ := run_split (e ▸ p.ok :); cases r.symm.trans r'
    obtain ⟨_, s', t'⟩ := LedgerRules.run_cons t; cases s.symm.trans s'
    exact PostAnswers.more_nil (PostAnswers.pf_of d c (e ▸ o :) r t).1.sim.p rfl s (PostAnswers.back (run_ok (step_ok (run_inv r) s).inv t').1.le c).1
  have k := priv_act d hl (fun x b => by
    have b := s x b; simp only [inActive, CoalitionObjects.inAct, Bool.and_eq_true] at b
    exact List.reverse_reverse x ▸ actv_nd (PostAnswers.actv_d g b.1.1.1.1)) h hk
  exact ⟨k.1, count_act d hl h k.2⟩
theorem three_act (dc) {accts C B} (s : ∀ x, B x = true → inActive g accts C x = true) : LawAt (design P two R) mde B (leakK g) accts C ∧
    LawAt (design P two R) mde (fun x => B x && corBase g dc x) (leakC g dc) accts C ∧
    LawAt (design P two R) mde (fun x => B x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) accts C :=
  have o : DOk g := ⟨d.dial.2.1, d.dial.2.2.1, d.dial.2.2.2.2.2⟩
  have an := @Bool.and_eq_true_iff
  ⟨law_act d dl hl mde s fun _ _ _ _ l _ => kk_of_iso o l,
   law_act d dl hl mde (fun x b => s x (an.1 b).1) fun _ _ a b l h => hk_of_C o (an.1 a).2 (an.1 b).2 h l,
   law_act d dl hl mde (fun x b => s x (an.1 (an.1 b).1).1) fun _ _ a b l h => hk_of_A o (an.1 (an.1 a).1).2 (an.1 (an.1 b).1).2 h (an.1 a).2 (an.1 b).2 l⟩
omit d dl hl
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R) [Lives P two R]
include hP hv hl hw
/-- Active privacy. First for each set of accounts and each coalition; then the clauses of the privacy requirement. -/
theorem active_K (dc) : let g := dialOf P two R
    (∀ accts C, let Law B L := LawAt (design P two R) mde B L accts C
      Law (inActive g accts C) (leakK g) ∧ Law (fun x => inActive g accts C x && corBase g dc x) (leakC g dc) ∧
      Law (fun x => inActive g accts C x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc)) ∧
    let Law B L := PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L
    Law (inActive0 g) (leakK g) ∧ Law (fun x => inActive0 g x && corBase g dc x) (leakC g dc) ∧
      Law (fun x => inActive0 g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have t := fun accts C B => three_act (dial_ok (two := two) hP hv R) (dial_all hl hw R) hl mde dc (accts := accts) (C := C) (B := B)
  have z := fun a C => t a C _ fun _ => activeBase a C
  ⟨fun _ _ => t _ _ _ fun _ => id, ⟨fun a C => (z a C).1.1, fun a C => (z a C).1.2⟩, ⟨fun a C => (z a C).2.1.1, fun a C => (z a C).2.1.2⟩,
    fun a C => (z a C).2.2.1, fun a C => (z a C).2.2.2⟩
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.active_K
