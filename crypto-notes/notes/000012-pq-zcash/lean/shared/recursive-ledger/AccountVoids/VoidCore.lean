import AccountVoids.Voids
import AccountVoids.ConcreteSlotProgs
import LedgerRules.StandardPrivacy
import LedgerRules.ExtractDesigns
import LedgerRules.SilentAdversaryLaw
import LedgerRules.QuietSlotMachine
/-! VOIDS on the core: every honest class inside inPool passes to the cores whose hash reads the key of account s as 0. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.VoidMachine
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Sort LedgerRules.Priv.TallyMatch List
/-- the places of a payment key: in k = H(rcm, pk) with rcm ≠ 0; in Build's request digest (head: the first parameter word), change key and output keys -/
def rule (P : Par) (s : Acct) : Rule where
  mk t := if t = DomainTagNumber.k then fun n h _ => n == 2 && h != 2 else if t = DomainTagNumber.dig then fun n h i => h == 4 && (i == 5 || 9 ≤ i && (n - i) % 3 == 0) else fun _ _ _ => false
  z := (pak symOps box (.seed s.1) s.2).pk symOps P
  c := limbs P.branch P.pid P.win P.MAX
theorem rule_ok (P s) : (rule P s).Ok ∧ (rule P s).z.wf = true := by
  have k : ∀ a b t l, t ≠ DomainTagNumber.k → t ≠ DomainTagNumber.dig → F ((rule P s).ru a b) (.h t (.ofList l)) = .h t (.ofList (l.map (F ((rule P s).ru a b)))) := fun a b t l x y => by
    rw [F_h, Rule.ru, show (rule P s).mk t = _ from (if_neg x).trans (if_neg y), rho_off]
  refine ⟨⟨⟨_, _, rfl⟩, fun a b => ?_, rfl⟩, ?_⟩
  · show F ((rule P s).ru a b) ((pak symOps box (.seed s.1) s.2).pk symOps P) = (pak symOps box (.seed s.1) s.2).pk symOps P
    replace k := k a b; generalize (rule P s).ru a b = ρ at k
    simp only [PK.pk, u, PK.hd, owOf, ChainCircuits.pak, pakV, key, box, ChainCircuits.val, symOps]
    split <;> simp (disch := decide) only [k, map_cons, map_nil] <;> rfl
  · show Term.wf ((pak symOps box (.seed s.1) s.2).pk symOps P) = true
    simp only [PK.pk, u]; split <;> rfl
/-- every step of a stranger is taken, by the core and by the ledger (newest first) -/
def aggs (g : CoreLeakView.Dial) : List Ev → Bool
  | [] => true | e :: y => (match e with | .agg _ _ _ _ _ k => k && verdict g y.reverse e.req == some (some true) | _ => true) && aggs g y
/-- s is a name for the void: paid 0, never the change; its party does nothing and has no key to show but pk -/
def idle (s : Acct) (x : List Ev) : Bool := x.all fun
  | .plan _ p _ _ o _ _ chg .. => p != s.1 && chg != some s && o.all fun y => y.1 != some s || y.2.1 == 0
  | .credit b .. | .ask _ b .. | .reveal (.pak b) | .reveal (.host b) => b.1 != s.1 | .reveal (.seed p) => p != s.1 | _ => true
/-- the further test: the name's key is shown first, strangers' steps are taken; adm is free -/
def vq (g : CoreLeakView.Dial) (s : Acct) (adm : List Ev → Bool) (x : List Ev) : Bool := (idle s x && adm x && opens s x) && aggs g x.reverse
abbrev voided (g : CoreLeakView.Dial) (s : Acct) (adm B : List Ev → Bool) : List Ev → Bool := fun x => B x && vq g s adm x
variable {g : CoreLeakView.Dial} {s : Acct} {a : List Acct} {C : List Role} {mde : Mode} {B adm : List Ev → Bool} {L : Leak} {em : Bool}
theorem aggs_all : ∀ {x}, aggs g x = true → x.all aggE = true
  | [], _ => rfl | e :: _, h => by
    have h := Bool.and_eq_true_iff.1 h; refine Bool.and_eq_true_iff.2 ⟨?_, aggs_all h.2⟩
    cases e <;> first | rfl | exact (Bool.and_eq_true_iff.1 h.1).1
theorem suf {f : List Ev → Bool} (h : ∀ e y, f (e :: y) = true → f y = true) {x y} (s : y <:+ x) : f x = true → f y = true := by
  obtain ⟨z, rfl⟩ := s; induction z with | nil => exact id | cons _ _ i => exact i ∘ h _ _
theorem vq_q (x) (h : vq g s adm x = true) : x.all aggE = true ∧ opens s x = true := let h := Bool.and_eq_true_iff.1 h; ⟨all_reverse ▸ aggs_all h.2, (Bool.and_eq_true_iff.1 h.1).2⟩
theorem vd_of {D} {A} (u : Play D a C) (V : TwoOrders.VerdAt (D Term (symOps u.lt)) (symEnv a C u.lt) A fun y r => (TwoOrders.kindE r == 8 || TwoOrders.kindE r == 12) && verdict g y.reverse r == some (some true))
    {x v b t op l k y} (n : TwoOrders.InA A x) (q : vq g s adm x.reverse = true) (e : u.x = (.agg v b t op l k :: y).reverse) (sf : .agg v b t op l true :: y <:+ x) (f : fair .any u.w = true) : k = true := by
  have e := reverse_inj.1 e; have r := u.ok; rw [← reverse_reverse u.ms] at r
  have q := suf (fun _ _ h => (Bool.and_eq_true_iff.1 h).2) sf (reverse_reverse x ▸ (Bool.and_eq_true_iff.1 q).2)
  cases z : u.ms.reverse with
  | nil => rw [z] at r; rw [← Option.some.inj r] at e; cases e
  | cons m ms =>
    rw [z, TwoOrders.run_snoc] at r; obtain ⟨w, r, h⟩ := bind_some r; obtain ⟨_, _, c, _⟩ := TwoOrders.step_said h; cases e.symm.trans c
    exact (V _ _ _ _ _ r h e (TwoOrders.fair_le (step_ok (run_inv r) h).le f) (n _ _ sf).2.2).trans (Bool.and_eq_true_iff.1 q).1
theorem uncut_of {x v b t op l k y} (sf : .agg v b t op l true :: y <:+ x) (h : UnseenMerges.RefuseUnsorted.uncut em x.reverse = true) : UnseenMerges.RefuseUnsorted.uncut em (.agg v b t op l k :: y).reverse = true := by
  cases em; rfl
  simp only [UnseenMerges.RefuseUnsorted.uncut, reverse_reverse] at h ⊢; exact (suf (f := fun x => Cut.keeps (x.map Cut.sgE)) (fun _ _ h => (Bool.and_eq_true_iff.1 h).2) sf h :)
theorem dark_of {x v b t op l k y} (sf : .agg v b t op l true :: y <:+ x) (h : UnseenMerges.PoolPartsShown.dark C x.reverse = true) : UnseenMerges.PoolPartsShown.dark C (.agg v b t op l k :: y).reverse = true := by
  simp only [UnseenMerges.PoolPartsShown.dark, all_reverse] at h ⊢; exact (suf (f := UnseenMerges.PoolPartsShown.dark C) (fun _ _ h => (Bool.and_eq_true_iff.1 h).2) sf h :)
theorem all_o {D} : AllAt D mde B L a C ↔ (PrivAtO D (fun _ => True) mde B L a C ∧ CountAtO D (fun _ => True) mde B L a C) ∧ WholeAtO D (fun _ => True) mde B L a C := by
  simp only [AllAt, LawAt, PrivAt, PrivAtO, CountAt, CountAtO, UnseenMerges.PoolPartsShown.WholeAt, WholeAtO, LedgerRules.Fr, FrO, true_and, true_implies]
theorem all1 {P D Q} (F : Fit (rule P s) D a C s (fun _ => True) mde B Q) (h : AllAt D mde B L a C) : AllAt (void (rule P s) D) mde (fun x => B x && Q x) L a C :=
  let h := all_o.1 h; all_o.2 ⟨⟨priv_v F (rule_ok ..).2 h.1.1, count_v F h.1.2⟩, whole_v F h.2⟩
theorem allQuad {P D Q} (F : Fit (rule P s) D a C s ends mde B Q) (h : QuadSorting.All D mde B L a C) : QuadSorting.All (void (rule P s) D) mde (fun x => B x && Q x) L a C :=
  ⟨⟨priv_v F (rule_ok ..).2 h.1.1, count_v F h.1.2⟩, whole_v F h.2⟩
section
variable {P : Par} {two : Bool} {R : Nat} (d : Dials P two) [Lives P two R] (m : ∀ x, B x = true → inPool (dialOf P two R) x = true)
include d m
theorem fits : Fit (rule P s) (designV P two R em) a C s (fun _ => True) mde (cook em B) (vq (dialOf P two R) s adm) ∧
    Fit (rule P s) (designN P two R em none) a C s (fun _ => True) mde (chain C (cook em B)) (vq (dialOf P two R) s adm) := by
  have an := @Bool.and_eq_true_iff; have t := (twins_Q R d.ok d.vt d.lag d.win mde).sub m; have pr := TermBytes.progs d.vt two R
  have v : ∀ (u : Play (designV P two R em) a C) (x : List Ev) v b t op l k y, cook em B x.reverse = true → vq (dialOf P two R) s adm x.reverse = true → u.x = (.agg v b t op l k :: y).reverse →
      .agg v b t op l true :: y <:+ x → fair .any u.w = true → k = true := fun u x _ _ _ _ _ _ _ c q e sf f => by
    obtain ⟨w, p⟩ := (UnseenMerges.RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag a C).1 u (e ▸ uncut_of sf (an.1 c).2)
    exact vd_of w (verd_Q (dial_ok d.ok d.vt R) (dial_all d.lag d.win R) _ w.ord) (inQ_of (m _ (an.1 c).1)) q (p.ev.1 ▸ e) sf (p.ev.2.2 _ ▸ f)
  open LedgerRules.Law.MachineLibrary in
  exact ⟨⟨(rule_ok ..).1, pr.2.2.1 _, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun p => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok d.ok d.vt d.lag p.ord
      ((run_clean (dutyV ((knows_sym (accts := a) (roles := C) (lt := p.lt)).good.num _) (duty_word d.ok d.vt d.lag p.ord)) p.ok fun _ _ => trivial).nodes n m) x)⟩,
      fun _ => rfl, fun _ _ _ _ _ _ _ => id, vq_q, fun u x _ _ _ _ _ _ _ _ c q e => v u x _ _ _ _ _ _ _ c q (congrArg reverse e),
      fun q u _ _ g o e => ((Law.any_V em R a C mde d t q g).1 u e).1 ▸ o⟩,
    ⟨(rule_ok ..).1, pr.2.2.2 _ _, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun p => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok d.ok d.vt d.lag p.ord
      ((run_clean (dutyP ((knows_sym (accts := a) (roles := C) (lt := p.lt)).good.num _) (duty_word d.ok d.vt d.lag p.ord) none) p.ok fun _ _ => trivial).nodes n m) x)⟩,
      fun _ => rfl, fun _ _ _ _ _ _ _ => id, vq_q, fun u x _ _ _ _ _ _ _ _ c q e sf f => by
        have e : u.x = _ := congrArg reverse e
        obtain ⟨w, p⟩ := (UnseenMerges.NearestNode.sim (R := R) (em := em) d.ok d.vt d.lag a C).1 u (e ▸ an.2 ⟨dark_of sf (an.1 c).2, uncut_of sf (an.1 (an.1 c).1).2⟩)
        exact v w x _ _ _ _ _ _ _ (an.1 c).1 q (p.ev.1 ▸ e) sf (p.ev.2.2 _ ▸ f),
      fun q u _ _ g o e => ((Law.any_N em R a C mde d t q g).1 u e).1 ▸ o⟩⟩
end
theorem ends_f (lt lt') (f g : Term → Term) (ri : ∀ x, f (g x) = x) (n : ∀ k, f (.num k) = .num k) (l : ∀ x y, lt' (f x) (f y) = lt x y) (e : ends lt) : ends lt' := fun x => by
  have z : ∀ k, x ≠ .num k → g x ≠ .num k := fun k h q => h (by rw [← ri x, q, n])
  exact ⟨fun h => ((congr (congrArg lt' (n _)) (ri x)).symm.trans (l ..)).trans ((e (g x)).1 (z _ h)), fun h => ((congr (congrArg lt' (ri x)) (n _)).symm.trans (l ..)).trans ((e (g x)).2 (z _ h))⟩
open LedgerRules.Priv.DeliverySim in
theorem fitsQuad {P : Par} {two d0 m0 R} (h : P.QuadOk two false d0 m0 R) [fl : Flo P (hQuad P two false d0 m0 R)] (m : ∀ x, B x = true → inPool (dialOf P two R) x = true) :
    Fit (rule P s) (QuadSorting.designQuadV P two d0 m0 R em) a C s ends mde (cook em B) (vq (dialOf P two R) s adm) ∧
    Fit (rule P s) (QuadSorting.nodeQuad P two d0 m0 R em) a C s ends mde (chain C (cook em B)) (vq (dialOf P two R) s adm) := by
  have an := @Bool.and_eq_true_iff; have pr := TermBytes.progsQuad h.live.vt two false d0 m0 R
  let _ : BuiltQuadSlot.Dm := ⟨d0, m0⟩
  have dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials (dialOf P two R) lt P two R := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : 2 ^ 24 ≤ life (QuadFileSlot.cD lt P two R) := fl.life; have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | repeat' constructor
  have t : Law.EndedOrderLaw.Tw P (hQuad P two false d0 m0 R) mde B := Criterion.PlanWorlds.twQuad h (dial_ok h.ok h.live.vt R) dl (fun x b => (an.1 (m x b)).1) fun x b => .inr (an.1 (m x b)).2
  have l := hQuad_plaw h.ok h.start
  have d : Law.EndedOrderLaw.Dl P (hQuad P two false d0 m0 R) := ⟨h.ok, h.live.vt, l, TwoOrders.BlindTight.TagSlotCore.llQuad ..⟩
  have sd := fun lt (t : StrictTotal lt) => l.sound (symOps lt) (Safe.ord_of t) (numInj_sym _)
  have v : ∀ (u : Play (QuadSorting.designQuadV P two d0 m0 R em) a C) (x : List Ev) v b t op l k y, ends u.lt → cook em B x.reverse = true → vq (dialOf P two R) s adm x.reverse = true → u.x = (.agg v b t op l k :: y).reverse →
      .agg v b t op l true :: y <:+ x → fair .any u.w = true → k = true := fun u x _ _ _ _ _ _ _ k c q e sf f => by
    obtain ⟨w, p⟩ := (PlanWorlds.WireOrder.RefusingCore.sim (em := em) h.ok h.live.vt l a C).1 u (e ▸ uncut_of sf (an.1 c).2)
    exact vd_of w (PlanWorlds.verd_at (c := QuadFileSlot.cD w.lt P two R) (A := P.pend = false) fun _ _ _ _ _ => QuadFileSlot.verdict_pub (dial_ok h.ok h.live.vt R) (dl _ w.ord (p.lt ▸ k)))
      (fun e y z => let k := inQ_of (m _ (an.1 c).1) e y z; ⟨k.1, k.2.1, k.2.2.1, .inr k.2.2.2⟩) q (p.ev.1 ▸ e) sf (p.ev.2.2 _ ▸ f)
  open LedgerRules.Law.EndedOrderLaw in
  exact ⟨⟨(rule_ok ..).1, pr.2.1 _, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun p => ⟨fun _ _ _ => rfl, fun n m x => Law.MachineLibrary.rs_own (store_ok h.ok h.live.vt sd p.ord
      ((run_clean (dutyV ((knows_sym (accts := a) (roles := C) (lt := p.lt)).good.num _) (duty_word h.ok h.live.vt sd p.ord)) p.ok fun _ _ => trivial).nodes n m) x)⟩,
      fun _ => rfl, ends_f, vq_q, fun u x _ _ _ _ _ _ _ k c q e => v u x _ _ _ _ _ _ _ k c q (congrArg reverse e),
      fun q u k k' g o e => ((any_V em a C mde d t q g k).1 u e k').1 ▸ o⟩,
    ⟨(rule_ok ..).1, pr.2.2 _ _, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun p => ⟨fun _ _ _ => rfl, fun n m x => Law.MachineLibrary.rs_own (store_ok h.ok h.live.vt sd p.ord
      ((run_clean (dutyP ((knows_sym (accts := a) (roles := C) (lt := p.lt)).good.num _) (duty_word h.ok h.live.vt sd p.ord) none) p.ok fun _ _ => trivial).nodes n m) x)⟩,
      fun _ => rfl, ends_f, vq_q, fun u x _ _ _ _ _ _ _ k c q e sf f => by
        have e : u.x = _ := congrArg reverse e
        obtain ⟨w, p⟩ := (PlanWorlds.WireOrder.NodeModel.sim (em := em) h.ok h.live.vt l a C).1 u (e ▸ an.2 ⟨dark_of sf (an.1 c).2, uncut_of sf (an.1 (an.1 c).1).2⟩)
        exact v w x _ _ _ _ _ _ _ (p.lt ▸ k) (an.1 c).1 q (p.ev.1 ▸ e) sf (p.ev.2.2 _ ▸ f),
      fun q u k k' g o e => ((any_N em a C mde d t q g k).1 u e k').1 ▸ o⟩⟩
end LedgerRules.VoidMachine
