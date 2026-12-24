import LedgerRules.ActiveFrameUnique
import LedgerRules.ActiveFairRuns
import LedgerRules.BuiltSlotPassive
import LedgerRules.ActivePrivacy
/-! The built history slot against an active coalition: the clauses of active privacy for orders with ends. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.PassiveSlot
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {D : Design} {ok : Ords} {mde : Mode} {A : List Ev → Bool} {L : Leak} {accts : List Acct} {roles : List Role}
theorem privXO_of' [Criterion.Keys D] (k : Keeps ok) (r : RerunO D ok) (s : ∀ p q : Play D accts roles, ok p.lt → ok q.lt → p.good mde A = true → q.good mde A = true →
    LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ S, BiU S ∧ (∀ y ∈ (p.seen 1).words.zip (q.seen 1).words, C2 S y.1 y.2) ∧
    DP (C2 S) (.list (p.w.view.take 1)) (.list (q.w.view.take 1))) (nd : ∀ x, A x = true → noDisk x = true) : PrivXO D ok mde A L accts roles := by
  intro p q kp kq gp gq l e
  have g : ∀ {p : Play D accts roles}, p.good mde A = true → (fair mde p.w && !taped p.w && p.named) = true ∧ A p.x = true := Bool.and_eq_true_iff.1
  obtain ⟨S, u, z, last⟩ := s p q kp kq gp gq l e
  have o := pull_ord2 (lt := p.lt) u; have t := pull_ord p.ord (back S); have kl := k _ S u kp
  generalize pull p.lt (back S) = lt at o t kl
  have ag : ∀ a b, Der (· ∈ (q.seen 1).words) a → Der (· ∈ (q.seen 1).words) b → lt a b = q.lt a b := fun a b x y => by
    have m : ∀ a, a ∈ (q.seen 1).words → Lf (C2 (flip (Z (p.seen 1) (q.seen 1)))) a :=
      fun a m => let ⟨b, _, k⟩ := (oeq_pr e).flip.left a m; ⟨b, .base k⟩
    obtain ⟨a', x⟩ := x.lift m; obtain ⟨b', y⟩ := y.lift m
    rw [← (oeq_iff.1 e).2.2 _ _ _ _ x.flip y.flip]
    exact (o _ _ _ _ (x.flip.mono fun a b => z (a, b)) (y.flip.mono fun a b => z (a, b))).symm
  obtain ⟨q', e1, e2, e3, e4, e5, -, e6⟩ := r accts roles q lt (nd _ (g gq).2) t kq kl fun a b x y => ag a b (der_of_known x) (der_of_known y)
  refine ⟨q', e1 ▸ kl, e2, (good_eq e3 (e5 _) e4).trans gq, e3, e1 ▸ oeq_of u o ?_⟩
  · have old : PR (C2 S) (p.seen 1) (q.seen 1) := pr_iff.2 ⟨e.1, z⟩
    simp only [Play.seen, e4, e1, List.drop_zero, e6 lt t] at old ag ⊢
    generalize p.w.view = v at old last; generalize q.w.view = v0 at old last ag
    cases old with | cons i old =>
    refine .cons i ?_
    cases v <;> cases v0 <;> cases last
    · exact .nil
    · next d v d0 v0 hd _ =>
      have := wire_congr (d := .list v0) fun a x b y => ag a b
        (.base (List.mem_append_right _ (by rw [← Criterion.wire_list]; exact mem_wire.2 x)))
        (.base (List.mem_append_right _ (by rw [← Criterion.wire_list]; exact mem_wire.2 y)))
      rw [Criterion.wire_list, Criterion.wire_list] at this
      exact .cons (wire_pr t o hd) (this ▸ old)
end LedgerRules.PassiveSlot
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.ChainCircuits LedgerRules.BuiltQuadSlot LedgerRules.PassiveSlot LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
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
variable [Dm] {P : Par} {two : Bool} {R : Nat} {g : CoreLeakView.Dial} (sx : P.QuadOk two false Dm.d Dm.m R) (d : DialOk g P)
  (dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials g lt P two R) (mde : Mode)
include sx d dl
theorem law_act {accts C B Lk} (s : ∀ x, B x = true → inActive g accts C x = true)
    (hk : ∀ x y, B x = true → B y = true → LeakEq (Lk C x) (Lk C y) → x.map PostAnswers.hbit = y.map PostAnswers.hbit → HK g C x y) :
    PrivAtO (dx P two R) ends mde B Lk accts C ∧ CountAtO (dx P two R) ends mde B Lk accts C := by
  have h : ∀ p : KP P two R accts C, ends p.lt → p.good mde B = true → Ac g p := fun p kp k => by
    obtain ⟨f, b⟩ := Bool.and_eq_true_iff.1 k
    have b := s _ b; simp only [inActive, Bool.and_eq_true, Play.x, List.reverse_reverse] at b
    have c := And.intro (MakerBlocks.fol_run d (dl _ p.ord kp) p.ok (good_fair k).1 b.1.1).pas (QuadFileSlot.fair_any (good_fair k).1); have o := MakerBlocks.obeys_run d (dl _ p.ord kp) p.ok (good_fair k).1 b.1.1
    refine ⟨c.imp_left (PostAnswers.actv_d g), o, fun x m y u v e r s => ?_, ⟨b.1.2, b.2⟩, rect_of p (good_fair k).2.2.1⟩
    obtain ⟨_, r', t⟩ := run_split (e ▸ p.ok :); cases r.symm.trans r'
    obtain ⟨_, s', t'⟩ := LedgerRules.run_cons t; cases s.symm.trans s'
    exact QuadFileSlot.HostPresses.more_nil (QuadFileSlot.HostPresses.pf_of d c (e ▸ o :) r t).1.sim.p rfl s (QuadFileSlot.HostPresses.back (run_ok (step_ok (run_inv r) s).inv t').1.le c).1
  have hl := (hQuad_start sx.start).1
  have rr : RerunO (dx P two R) ends := ends_eq ▸ rerun_H sx.ok sx.live.vt (hQuad_plaw sx.ok sx.start)
  have nd : ∀ x, B x = true → noDisk x = true := fun x b => by
    have b := s x b; simp only [inActive, CoalitionObjects.inAct, Bool.and_eq_true] at b
    exact List.reverse_reverse x ▸ actv_nd (PostAnswers.actv_d g b.1.1.1.1)
  have : Criterion.Keys (dx P two R) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
  have k : PrivXO (dx P two R) ends mde B Lk accts C := privXO_of' keeps_ends rr
    (fun p q kp kq a b l => static_act d hl (h p kp a) (h q kq b) (hk _ _ (Bool.and_eq_true_iff.1 a).2 (Bool.and_eq_true_iff.1 b).2 l)) nd
  refine ⟨k.at (privQuad sx).1 nd, fun p q kp kq a b l e => ?_⟩
  obtain ⟨r, x0, x1, x2, x3, x4⟩ := k p q kp kq a b l e
  refine ⟨fun _ => r.seen 0, fun _ _ => ⟨r, x0, x1, x2, congrArg _ x3, x4, rfl⟩, ?_⟩
  rintro _ _ ⟨x, a0, a1, a2, _, a3, rfl⟩ ⟨y, b0, b1, b2, _, b3, rfl⟩ _
  rw [unique_act d hl rr kp a0 (h p kp a) (h x a0 a2) a1 a3, unique_act d hl rr kp b0 (h p kp a) (h y b0 b2) b1 b3]
end LedgerRules.Criterion.ActiveSlot
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
/-- Active privacy for the slot hQuad with the tag unsplit (cv = false), orders with ends. The split tag of hB is not covered. -/
theorem activeQuad {P two d m R} (h : P.QuadOk two false d m R) [fl : Flo P (hQuad P two false d m R)] (mde dc) : let g := dialOf P two R; let D := designQuad P two false d m R
    (∀ accts C, let Law B L := PrivAtO D ends mde B L accts C ∧ CountAtO D ends mde B L accts C
      Law (ActiveSlot.inActive g accts C) (leakK g) ∧ Law (fun x => ActiveSlot.inActive g accts C x && corBase g dc x) (leakC g dc) ∧
      Law (fun x => ActiveSlot.inActive g accts C x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc)) ∧
    let Law B L := PrivOnO D ends mde B L ∧ CountO D ends mde B L
    Law (ActiveSlot.inActive0 g) (leakK g) ∧ Law (fun x => ActiveSlot.inActive0 g x && corBase g dc x) (leakC g dc) ∧
      Law (fun x => ActiveSlot.inActive0 g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) := by
  let _ : BuiltQuadSlot.Dm := ⟨d, m⟩
  have D := dial_ok (two := two) h.ok h.live.vt R
  have dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials (dialOf P two R) lt P two R := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | exact fl.life | repeat' constructor
  have o : DOk (dialOf P two R) := ⟨rfl, rfl, fun _ => rfl⟩
  have an := @Bool.and_eq_true_iff
  have t := fun accts C (B : List Ev → Bool) (s : ∀ x, B x = true → ActiveSlot.inActive (dialOf P two R) accts C x = true) => And.intro
    (ActiveSlot.law_act h D dl mde s (Lk := leakK _) fun _ _ _ _ l _ => kk_of_iso o l) (And.intro
    (ActiveSlot.law_act h D dl mde (B := fun x => B x && corBase _ dc x) (Lk := leakC _ dc) (fun x b => s x (an.1 b).1) fun _ _ a b l h => hk_of_C o (an.1 a).2 (an.1 b).2 h l)
    (ActiveSlot.law_act h D dl mde (B := fun x => B x && corBase _ dc x && plain0 _ dc x) (Lk := leakBaseAnd .ancBlock dc) (fun x b => s x (an.1 (an.1 b).1).1)
      fun _ _ a b l h => hk_of_A o (an.1 (an.1 a).1).2 (an.1 (an.1 b).1).2 h (an.1 a).2 (an.1 b).2 l))
  have z := fun a C => t a C _ fun _ => ActiveSlot.activeBase a C
  exact ⟨fun _ _ => t _ _ _ fun _ => id, ⟨fun a C => (z a C).1.1, fun a C => (z a C).1.2⟩, ⟨fun a C => (z a C).2.1.1, fun a C => (z a C).2.1.2⟩,
    fun a C => (z a C).2.2.1, fun a C => (z a C).2.2.2⟩
end LedgerRules.PassiveSlot
#print axioms LedgerRules.PassiveSlot.activeQuad
