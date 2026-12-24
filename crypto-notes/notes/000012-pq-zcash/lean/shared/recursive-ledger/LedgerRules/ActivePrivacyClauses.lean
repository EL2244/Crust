import LedgerRules.ActivePrivacy
import LedgerRules.CoalitionNoVerdict
import LedgerRules.DeliveryClassObeys
/-! The design against an active coalition (hostile keys, notes, presses, answers, offers, forged and mixed blocks): the three clauses of PrivOn under the design's leak
    and under L0 with the anchor's block, on the class of plays of the reduction to L0. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
/-- within F: strangers and helpers read packs that the coalition C has seen; offers are mined only -/
def pinned (F : List Ev → Bool) (_ : List Acct) (C : List Role) (x : List Ev) : Bool := F x && rigid C x.reverse && clean x.reverse
/-- the same for every coalition: strangers read mined packs -/
def pinned0 (F : List Ev → Bool) (x : List Ev) : Bool :=
  F x && rigid [] x.reverse && clean x.reverse
/-- the machine follows the ledger: proved from the requests (inWild), or with its verdicts tested (inAct; inDlv has deliveries) -/
def inLed (g : CoreLeakView.Dial) (x : List Ev) : Bool := CoalitionObjects.inWild g x || CoalitionObjects.inAct g x || DeliveryRuns.inDlv g x
theorem pinned_of {F x} (accts C) (h : pinned0 F x = true) : pinned F accts C x = true := by
  simp only [pinned0, pinned, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, rigid_nil h.1.2⟩, h.2⟩
/-- First for each set of accounts and each coalition; then the clauses of the privacy requirement. -/
def Active (D : Design) (mde : Mode) (g : CoreLeakView.Dial) (dc : AllowedLeakage.Decl) (F : List Ev → Bool) : Prop :=
  (∀ accts C, let Law B L := LawAt D mde B L accts C
    Law (pinned F accts C) (leakK g) ∧ Law (fun x => pinned F accts C x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => pinned F accts C x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc)) ∧
  let Law B L := PrivOn D mde B L ∧ Count D mde B L
  Law (pinned0 F) (leakK g) ∧ Law (fun x => pinned0 F x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => pinned0 F x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc)
variable {P : Par} {two : Bool}
section
variable {R : Nat} {g : CoreLeakView.Dial} {mde : Mode} {F : List Ev → Bool} (d : DialOk g P) (hl : two = true → P.lag = 0)
variable (P two R g mde F) in
def Follows : Prop := (∀ x, F x = true → PostAnswers.actd g x.reverse = true) ∧ ∀ accts C (p : KP P two R accts C), p.good mde F = true →
  PostAnswers.Obeys (symEnv accts C p.lt) g p.ms ∧ PostAnswers.Mores (symEnv accts C p.lt) g p.ms
theorem Follows.or {G} (a : Follows P two R g mde F) (b : Follows P two R g mde G) : Follows P two R g mde fun x => F x || G x :=
  ⟨fun x h => (Bool.or_eq_true_iff.1 h).elim (a.1 x) (b.1 x), fun _ _ p h => let ⟨f, h⟩ := Bool.and_eq_true_iff.1 h
    (Bool.or_eq_true_iff.1 h).elim (fun h => a.2 _ _ p (Bool.and_eq_true_iff.2 ⟨f, h⟩)) fun h => b.2 _ _ p (Bool.and_eq_true_iff.2 ⟨f, h⟩)⟩
include d
/-- without deliveries Obeys is enough -/
theorem follows_of (a : ∀ x, F x = true → PostAnswers.actv g x.reverse = true)
    (o : ∀ accts C (p : KP P two R accts C), p.good mde F = true → PostAnswers.Obeys (symEnv accts C p.lt) g p.ms) : Follows P two R g mde F := by
  refine ⟨fun x h => PostAnswers.actv_d g (a x h), fun _ _ p k => ⟨o _ _ p k, fun x m y u v e r s => ?_⟩⟩
  have c := And.intro (List.reverse_reverse p.w.ev ▸ a _ (Bool.and_eq_true_iff.1 k).2) (fair_any (good_fair k).1)
  obtain ⟨_, r', t⟩ := run_split (e ▸ p.ok :); cases r.symm.trans r'
  obtain ⟨_, s', t'⟩ := LedgerRules.run_cons t; cases s.symm.trans s'
  exact PostAnswers.more_nil (PostAnswers.pf_of d c (e ▸ o _ _ p k :) r t).1.sim.p rfl s (PostAnswers.back (run_ok (step_ok (run_inv r) s).inv t').1.le c).1
include hl
theorem Follows.law (f : Follows P two R g mde F) {accts C B Lk} (s : ∀ x, B x = true → pinned F accts C x = true)
    (hk : ∀ x y, B x = true → B y = true → LeakEq (Lk C x) (Lk C y) → x.map PostAnswers.hbit = y.map PostAnswers.hbit → HK g C x y) : LawAt (design P two R) mde B Lk accts C := by
  simp only [pinned, Bool.and_eq_true] at s
  have h : ∀ p : KP P two R accts C, p.good mde B = true → Ac g p := fun p k => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
    have b := s _ b; have o := f.2 _ _ p (Bool.and_eq_true_iff.2 ⟨a, b.1.1⟩); have c := f.1 _ b.1.1
    rw [Play.x, List.reverse_reverse] at b c
    exact ⟨⟨c, fair_any (good_fair k).1⟩, o.1, o.2, ⟨b.1.2, b.2⟩, rect_of p (good_fair k).2.2.1⟩
  have k := priv_act d hl (fun x b => List.reverse_reverse x ▸ actv_nd (f.1 x (s x b).1.1)) h hk
  exact ⟨k.1, count_act d hl h k.2⟩
theorem Follows.active (f : Follows P two R g mde F) (dc) : Active (design P two R) mde g dc F :=
  have o : DOk g := ⟨d.dial.2.1, d.dial.2.2.1, d.dial.2.2.2.2.2⟩
  have an := @Bool.and_eq_true_iff
  have t := fun accts C (B : List Ev → Bool) (s : ∀ x, B x = true → pinned F accts C x = true) => And.intro (f.law d hl s fun _ _ _ _ l _ => kk_of_iso o l) <| And.intro
    (f.law d hl (B := fun x => B x && corBase g dc x) (fun x b => s x (an.1 b).1) fun _ _ a b l h => hk_of_C o (an.1 a).2 (an.1 b).2 h l)
    (f.law d hl (B := fun x => B x && corBase g dc x && plain0 g dc x) (fun x b => s x (an.1 (an.1 b).1).1) fun _ _ a b l h =>
      hk_of_A o (an.1 (an.1 a).1).2 (an.1 (an.1 b).1).2 h (an.1 a).2 (an.1 b).2 l)
  have z := fun a C => t a C (pinned0 F) fun _ => pinned_of a C
  ⟨fun _ _ => t _ _ _ fun _ => id, ⟨fun a C => (z a C).1.1, fun a C => (z a C).1.2⟩, ⟨fun a C => (z a C).2.1.1, fun a C => (z a C).2.1.2⟩,
    fun a C => (z a C).2.2.1, fun a C => (z a C).2.2.2⟩
end
/-- Active privacy, deliveries included. -/
theorem led_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R mde dc) [Lives P two R] [Rich P] :
    Active (design P two R) mde (dialOf P two R) dc (inLed (dialOf P two R)) :=
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R
  have an := @Bool.and_eq_true_iff
  (Follows.or (.or (follows_of d (fun _ h => (an.1 h).1) fun _ _ => CoalitionObjects.obeys_wild d dl)
      (follows_of d (fun _ h => (an.1 (an.1 h).1).1) fun _ _ => CoalitionObjects.obeys_act d dl))
    ⟨fun _ h => (an.1 (an.1 (an.1 h).1).1).1, fun _ _ p h => (DeliveryRuns.fol_dlv d dl p h).imp_right (·.1)⟩).active d hl dc
/-- the part whose class reads no verdict of honest code -/
theorem wild_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R mde dc) [Lives P two R] :
    Active (design P two R) mde (dialOf P two R) dc (CoalitionObjects.inWild (dialOf P two R)) :=
  have d := dial_ok (two := two) hP hv R
  (follows_of d (fun _ h => (Bool.and_eq_true_iff.1 h).1) fun _ _ => CoalitionObjects.obeys_wild d (dial_all hl hw R)).active d hl dc
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.led_K
#print axioms LedgerRules.Criterion.wild_K
