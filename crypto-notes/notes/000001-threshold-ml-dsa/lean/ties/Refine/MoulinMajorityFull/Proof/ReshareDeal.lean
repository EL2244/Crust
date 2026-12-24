import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.DealBase
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.ReshareLoops
import Refine.MoulinMajorityFull.Proof.ReshareSums
open MoulinMajority
open moulin_majority_full.link.received moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Check (Lands)
variable {G : Setup} [X : MoulinMajority.Rust.Ext] (t : MoulinMajority.Task G) (i : Party G)

def dealSent : Outgoing G (PartyState G) := { body := fun o => dealBody t i o }
def commitSent : Outgoing G (PartyState G) := { echo := t.parties ∪ t.receivers, step := .commit }
def reshareKept : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .checkCoin => cut (16, 32) (t.plan.points t i o false) | .blind => skip (16, 32) (t.plan.points t i o false)
  | .keyMask => t.plan.points t i o true
  | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
def reshareDealFlow : PreCommit G (PrepResult G) := .send (dealSent t i) fun _ _ => .send (commitSent t) fun _ _ => .done (reshareKept t)

omit X in
theorem party_reshare_split (hnew : t.receivers ≠ ∅) : t.plan.party t i = .send {} fun _ _ => reshareDealFlow t i := by
  unfold Plan.party reshareDealFlow
  have hk : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl hnew
  simp only [hnew, hk, ne_eq, not_true_eq_false, if_false]
  rfl

omit X in
theorem meets_round_pair {L T β : Type} {S : Type} {p : Role G S} {line : L → Line} {X : Tables}
    {R : core.result.Result T End → L → Last β × S → Prop} {c s σ l Q}
    (h : Lands p line X c s σ l Q) {k : Broadcast G → (Party G → Vals) → PreCommit G β}
    {K : core.result.Result Received End → L → Result (core.result.Result T End × L)}
    (hok : ∀ d L' r l σ', Q d L' r l σ' → Meets X line endKind (K (.Ok d) L') ((earlyP p (k r l)).run σ') (line L') R)
    (herr : ∀ e L', K (.Err e) L' = ok (.Err e, L')) :
    Meets X line endKind (do let (r, L₁) ← c; K r L₁) ((earlyP p (.send s k)).run σ) l R := by
  have e : (do let (r, L₁) ← c; K r L₁) = c >>= uncurry K := by
    have : (fun x : core.result.Result Received End × L => match x with | (r, L₁) => K r L₁) = uncurry K := by
      funext x; rcases x; rfl
    rw [← this]
  rw [e]
  exact Check.meets_round h hok herr

structure ReshareDeal (At : ℕ → link.Link → Here G → Prop) (Pts : dealt.Points → Here G → Prop)
    (parts : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)) : Prop where
  send : ∀ x H, At 0 x H → ∃ ds own data fs, deals = ok ds ∧ ds.send x = ok (own, data) ∧
    (∃ d, Array.index_usize ds 1#usize = ok d ∧
      engine.deal.Deal.totals field.Fp.Insts.Moulin_majority_fullFieldScalar d x (alloc.vec.Vec.deref own.2.1) = ok parts.1 ∧
      engine.deal.Deal.totals field.Fq.Insts.Moulin_majority_fullFieldScalar d x (alloc.vec.Vec.deref own.2.2) = ok parts.2) ∧
    dealt.Deals.fields ds x.quorum.val = ok fs ∧
    Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs data) (dealSent t i) H x.line fun ld x' _ _ H' =>
      At 1 x' H' ∧ ∃ pts, ds.take_at x' own ld 0#usize = ok pts ∧ Pts pts H'
  drop : ∀ x H, At 1 x H → ∃ x', x.drop_run_keys = ok x' ∧ x'.line = x.line ∧ At 2 x' H
  commit : ∀ x H, At 2 x H → ∃ fs, dealt = ok fs ∧
    Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs (vecOne (alloc.vec.Vec.new U8))) (commitSent t) H x.line
      fun _ x' _ _ H' => At 3 x' H' ∧ ∀ pts, Pts pts H → Pts pts H'

theorem resharing_deal_meets {At : ℕ → link.Link → Here G → Prop} {Pts : dealt.Points → Here G → Prop}
    {parts : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)}
    (D : ReshareDeal t i At Pts parts) {x : link.Link} {H : Here G} (h0 : At 0 x H) :
    Meets X.toTables (·.line) endKind (deal x) ((earlyP (partyRole X.K) (reshareDealFlow t i)).run H) x.line
      fun r x' v => ∃ pts, r = .Ok (pts, parts) ∧ v.1 = .done (reshareKept t) ∧ At 3 x' v.2 ∧ Pts pts v.2 := by
  obtain ⟨ds, own, data, fs, hds, hsend, ⟨d, hd, htp, htq⟩, hfs, hL2⟩ := D.send x H h0
  rcases own with ⟨⟨a1, a2⟩, ⟨s, s1⟩⟩
  unfold deal
  simp only at htp htq
  simp only [hds, hsend, hd, bind_tc_ok, Std.uncurry_apply_pair, secret.Secret.Insts.CoreOpsDerefDeref.deref, htp, htq,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, hfs]
  refine meets_round_pair hL2 ?_ ?_
  · rintro ld x1 r l H1 ⟨h1, pts, htake, hp⟩
    obtain ⟨x2, hdrop, hline, h2⟩ := D.drop x1 H1 h1
    obtain ⟨fs3, hf3, hL3⟩ := D.commit x2 H1 h2
    simp only [Check.branch_ok, bind_tc_ok, htake, core.mem.drop, hdrop, hf3, Std.lift]
    unfold vecOne at hL3
    rw [← hline]
    refine meets_round_pair hL3 ?_ ?_
    · rintro _ x3 _ _ H3 ⟨h3, hpt⟩
      simp only [Check.branch_ok, bind_tc_ok]
      exact Check.meets_done ⟨pts, rfl, rfl, h3, hpt pts hp⟩
    · intro e L'
      simp [Check.branch_err, Check.residual_err]
  · intro e L'
    simp [Check.branch_err, Check.residual_err]
end Refine.MoulinMajorityFull
