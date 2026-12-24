import Refine.MoulinMajorityFull.Proof.ReplayCodeFind
import Refine.MoulinMajorityFull.Proof.ReplayCodeLog
open _root_.Rust MoulinMajority
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {A : replay.Log} {L : Log G} {B : replay.Inquiry} {I : Inquiry G}

theorem log_open_spec (h : QuorumFits c t) (e : LogIs c t A L) (fields : Slice wire.Field) {fs : List (_root_.MoulinMajority.Field G)} (few : L.sent.length < 32)
    (deal : L.sent.length = 1 → List.Forall₂ (Stands t 1 false) fields.val fs ∧ List.Forall₂ (Tabled t []) fields.val fs) :
    A.open fields ⦃ A' => LogIs c t A' (L.open fs) ∧ (t.slots ≠ 0 → A'.fields.val = fields.val) ⦄ :=
  Rc.log_open h e fields few deal
theorem log_sent_spec (e : LogIs c t A L) (some' : L.sent ≠ []) {p} (hp : At t p j) (y : Array U8 64#usize) :
    replay.Log.impl.sent A p y ⦃ A' => LogIs c t A' (L.note j (bytes y.val)) ∧ A'.fields = A.fields ⦄ :=
  Rc.log_sent e some' hp y
theorem log_landed_spec [Rust.Ext] (h : QuorumFits c t) (e : LogIs c t A L) (few : L.commons.length < 32) {F : coordinator.Round} {M : Round G}
    (fl : RoundIs c t F M) (full : M.Full t) (word : M.b.Worded t) (fs : t.slots ≠ 0 → A.fields = F.fields) (at' : M.b.n = L.commons.length)
    {y rs n} (hr : F.replies n = ok (.Ok (y, rs))) (told : Option Usize) (ht : told.map (·.val) = M.b.told) :
    A.received y told rs.deref ⦃ A' => LogIs c t A' (L.landed (M.b.cargo t M.m) M.b.told
      fun j => if t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ t.parties then some (M.b.own t M.m j fun f => !(f matches .echo ..)) else none) ⦄ :=
  Rc.log_landed h e few fs at' (Code.deref_val rs ▸ replied_of h fl full word hr) told ht
theorem inquiry_new_spec [Rust.Ext] (h : QuorumFits c t) (e : LogIs c t A L) (w : L.Whole t) : replay.Inquiry.new A ⦃ B => InquiryIs c t B { log := L } ⦄ :=
  Rc.inquiry_new h e w
theorem inquiry_owing_spec (h : QuorumFits c t) (e : InquiryIs c t B I) : B.owing ⦃ r => Rust.nats r.val = (I.owing t).map t.partyList.idxOf ⦄ :=
  Rc.inquiry_owing h e
theorem inquiry_take_spec (h : QuorumFits c t) (e : InquiryIs c t B I) {p} (hp : At t p j) (d : Slice U8) :
    B.take p d ⦃ r B' => match I.take t j (bytes d.val) with
      | none => r = .Err .NoRun ∧ B' = B
      | some I' => r = .Ok () ∧ InquiryIs c t B' I' ⦄ :=
  Rc.inquiry_take h e hp d
variable [X : Rust.Ext] {K : Kem}
theorem inquiry_finding_ref (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) :
    Ref X.toTables (replay.Inquiry.finding replay.InTurn.Insts.Moulin_majority_fullReplaySides B ()) (I.finding t K)
      fun y z => toldOf y = z ∧ z.silent = [] :=
  Rc.finding_ref law h e
end Refine.MoulinMajorityFull.Coordinator
