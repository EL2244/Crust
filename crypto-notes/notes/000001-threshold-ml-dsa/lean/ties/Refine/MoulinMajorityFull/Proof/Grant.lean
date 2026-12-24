import Refine.MoulinMajorityFull.Proof.GrantMap
import Refine.MoulinMajorityFull.Proof.KeyShareOrder
import Refine.MoulinMajorityFull.Proof.KeyShareReport
/-! # The calls of Approvals in resharing/approval.rs, against the model -/
open Common Refine.MoulinMajorityFull.Words
open Rust moulin_majority_full.key_share moulin_majority_full.resharing
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code Shared.Games Refine.MoulinMajorityFull.Grant Classical
open moulin_majority_full.resharing.approval (Approvals Joining)
open Refine.MoulinMajorityFull.Words (keyBytes)

/-- The committee r holds the bytes d, which have the form that Committee::read tests. -/
def HeldAs (r : Committee) (d : Bytes) : Prop := bytes r.val = d ∧ CommitteeFits d
/-- The value j of a new party's approval holds q: the old and the new committee, and the public key, whose seed ρ and
packed vector t are the bytes of q.key. -/
structure JoinIs (X : Tables) (j : Joining) (q : JoinQ) : Prop where
  old : HeldAs j.old q.old
  new : HeldAs j.new q.new
  key : ∃ rho T, KeyIs X j.key.val rho T ∧ List.ofFn rho ++ packT T = q.key
/-- The approvals of the code hold q: the map old for a party of the old committee, and the map new for a party of the new
one. -/
structure ApprovalsIs (X : Tables) (a : Approvals) (q : ApprovalsQ) : Prop where
  old : MapIs HeldAs a.old q.old
  new : MapIs (JoinIs X) a.new q.new
def GrantAdded (X : Tables) (q : ApprovalsQ) (o : Option ApprovalsQ) (r : Bool × Approvals) : Prop :=
  r.1 = o.isSome ∧ ApprovalsIs X r.2 (o.getD q)
theorem JoinIs.keyOf {X j q} (h : JoinIs X j q) : ∃ k ∈ MoulinMajorityFull.keyOf q.key, KeyIs X j.key.val k.1 k.2 :=
  let ⟨rho, T, k, e⟩ := h.key
  ⟨(rho, T), e ▸ keyOf_eq rho T, k⟩

theorem joining_clone (j : Joining) : Joining.Insts.CoreCloneClone.clone j = ok j := by
  simp [Joining.Insts.CoreCloneClone.clone, committee_clone, alloc.sync.Arc.Insts.CoreCloneClone.clone]
theorem approvals_default (X : Tables) : Approvals.Insts.CoreDefaultDefault.default ⦃ a => ApprovalsIs X a {} ⦄ := by
  simp only [Approvals.Insts.CoreDefaultDefault.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok]
  exact ⟨.empty, .empty⟩
theorem Grant.pair_eq (t : task.Task) : ∃ o, approval.pair t = ok o ∧ o.map digs = ApprovalsQ.pairOf (asked t) := by
  obtain ⟨_, _, _, _, x, y, _⟩ := t
  cases x <;> cases y <;> simp [approval.pair, ApprovalsQ.pairOf, asked, digs] <;> exact ⟨rfl, rfl⟩
theorem Grant.dig_eq (a b : Array U8 64#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [Code.array_eq]; simp only [fixed_inj a.property b.property, bytes_inj]
theorem Grant.read_bind {β : Type} (b : Slice U8) {f : Option Committee → Result β} {post : β → Prop}
    (no : ¬ CommitteeFits (bytes b.val) → f none ⦃ post ⦄) (yes : ∀ r, HeldAs r (bytes b.val) → f (some r) ⦃ post ⦄) :
    (Committee.read b >>= f) ⦃ post ⦄ := by
  refine spec_bind (committee_read_spec b) fun o ho => ?_
  split at ho <;> rcases o with _ | r
  · cases ho
  · exact yes r ⟨congrArg bytes (Option.some.inj ho), ‹_›⟩
  · exact no ‹_›
  · cases ho

section
variable {X : Tables} {a : Approvals} {q : ApprovalsQ} (h : ApprovalsIs X a q)
include h
theorem approvals_left_spec (x y : Array U8 64#usize) : a.left x y ⦃ r =>
    nats r.val = [runsAt q.old (_root_.Rust.fixed 64 x.val, _root_.Rust.fixed 64 y.val), runsAt q.new (_root_.Rust.fixed 64 x.val, _root_.Rust.fixed 64 y.val)] ⦄ := by
  unfold Approvals.left
  refine spec_bind (runs_of_spec h.old _) fun i hi => spec_bind (runs_of_spec h.new _) fun j hj => (spec_ok _).2 ?_
  simp [Array.make, nats, hi, hj, digs]
theorem reshared_to_spec (t : task.Task) : a.reshared_to t ⦃ o => Option.Rel HeldAs o (q.resharedTo (asked t)) ⦄ := by
  obtain ⟨o, e, ho⟩ := pair_eq t
  rw [Approvals.reshared_to, ApprovalsQ.resharedTo, e, bind_tc_ok, ← ho]
  rcases o with _ | k
  · exact attempt_none rfl ((spec_ok _).2 .none)
  refine attempt_some (spec_bind (get_spec h.old k) fun o ho => ?_)
  rw [Option.map_some, Option.bind_some]
  generalize q.old (digs k) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 .none)
  | @some x y r => exact attempt_some (by obtain ⟨x, _⟩ := x; simpa [committee_clone] using r.1)
theorem approvals_joined_spec (t : task.Task) : a.joined t ⦃ o => Option.Rel (JoinIs X) o (q.joined (asked t)) ⦄ := by
  obtain ⟨o, e, ho⟩ := pair_eq t
  rw [Approvals.joined, ApprovalsQ.joined, e, bind_tc_ok, ← ho]
  rcases o with _ | k
  · exact attempt_none rfl ((spec_ok _).2 .none)
  refine attempt_some (spec_bind (get_spec h.new k) fun o ho => ?_)
  rw [Option.map_some, Option.bind_some]
  generalize q.new (digs k) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 .none)
  | @some x y r => exact attempt_some (by obtain ⟨x, _⟩ := x; simpa [joining_clone] using r.1)
theorem approvals_runs_spec (t : task.Task) (new : Bool) : a.runs t new ⦃ n => n.val = q.runs (asked t) new ⦄ := by
  obtain ⟨o, e, ho⟩ := pair_eq t
  rw [Approvals.runs, ApprovalsQ.runs, e, bind_tc_ok, ← ho]
  rcases o with _ | k
  · exact (spec_ok _).2 rfl
  cases new
  · exact runs_of_spec h.old k
  · exact runs_of_spec h.new k
theorem approvals_spend_spec (t : task.Task) (new : Bool) : a.spend t new ⦃ a' => ApprovalsIs X a' (q.spend (asked t) new) ⦄ := by
  obtain ⟨o, e, ho⟩ := pair_eq t
  rw [Approvals.spend, ApprovalsQ.spend, e, bind_tc_ok, ← ho]
  rcases o with _ | k
  · exact (spec_ok _).2 h
  cases new
  · exact spec_bind (spend_spec h.old k) fun m hm => (spec_ok _).2 ⟨by convert hm; simp, h.new⟩
  · exact spec_bind (spend_spec h.new k) fun m hm => (spec_ok _).2 ⟨h.old, by convert hm; simp⟩
end

variable [X : MoulinMajority.Rust.Ext] {a : Approvals} {q : ApprovalsQ}
theorem Grant.hash_dig (r : Committee) {d : Bytes} (e : bytes r.val = d) :
    r.hash ⦃ y => _root_.Rust.fixed 64 y.val = fix 64 (committeeHash X.toTables d) ⦄ :=
  spec_mono (committee_hash_spec r) fun _ hy => congrArg (fix 64) (hy.trans (e ▸ rfl))
theorem approvals_reshare_spec (h : ApprovalsIs X.toTables a q) (x : Array U8 64#usize) (new : Slice U8) (runs : U64) :
    a.reshare x new runs ⦃ r => GrantAdded X.toTables q (q.reshare X.toTables (_root_.Rust.fixed 64 x.val) (bytes new.val) runs.val) r ⦄ := by
  unfold Approvals.reshare ApprovalsQ.reshare
  refine read_bind new (fun no => ?_) fun r hr => ?_
  · rw [if_neg fun c => no c.1]
    exact (spec_ok _).2 ⟨rfl, h⟩
  dsimp only
  split
  · next z => rw [if_neg fun c => c.2 (by rw [z]; rfl)]; exact (spec_ok _).2 ⟨rfl, h⟩
  next z =>
  rw [if_pos ⟨hr.2, fun c => z (UScalar.eq_of_val_eq c)⟩]
  refine spec_bind (hash_dig r hr.1) fun y hy => spec_bind (add_spec h.old (x, y) hr runs) fun m hm => (spec_ok _).2 ⟨rfl, ?_, h.new⟩
  rwa [digs, hy] at hm
theorem Grant.same_file_spec {j : Joining} {jq : JoinQ} (hj : JoinIs X.toTables j jq) {r : Committee} {d : Bytes} (hr : bytes r.val = d)
    {k : fips.PublicKey} {y : MoulinMajority.Approvals.Report} (hk : KeyIs X.toTables k y.rho y.t) :
    approval.same_file j r k ⦃ b => b = true ↔ jq.Same X.toTables d y ⦄ := by
  obtain ⟨rho, T, kj, ej⟩ := hj.key
  unfold approval.same_file JoinQ.Same committeeHash
  refine spec_bind (committee_hash_spec _) fun a ha => spec_bind (committee_hash_spec _) fun b hb => ?_
  rw [dig_eq, bind_tc_ok, ha, hb, hj.old.1, hr]
  split
  swap
  · next no => exact (spec_ok _).2 (iff_of_false (by simp) fun c => no (decide_eq_true c.1))
  next yes =>
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (key_hash_spec kj) fun c hc => spec_bind (key_hash_spec hk) fun e he => ?_
  rw [dig_eq, hc, he, spec_ok, decide_eq_true_iff, and_iff_right (of_decide_eq_true yes)]
  refine ⟨fun s => ⟨⟨[], [], rho, T, []⟩, ej, s⟩, fun ⟨z, ez, s⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := keyBytes_inj (ez.trans ej.symm)
  exact s
theorem approvals_join_spec (h : ApprovalsIs X.toTables a q) (report old new : Slice U8) (runs : U64) :
    a.join report old new runs ⦃ r => GrantAdded X.toTables q (q.join X.toTables (bytes report.val) (bytes old.val) (bytes new.val) runs.val) r ⦄ := by
  have stay : GrantAdded X.toTables q none (false, a) := ⟨rfl, h⟩
  unfold Approvals.join ApprovalsQ.join
  refine read_bind old (fun no => ?_) fun r hr => read_bind new (fun no => ?_) fun s hs => ?_
  · rw [if_neg fun c => no c.1]
    exact (spec_ok _).2 stay
  · rw [if_neg fun c => no c.2.1]
    exact (spec_ok _).2 stay
  dsimp only
  split
  swap
  · next z => rw [if_neg fun c => z (by have := c.2.2.1; scalar_tac)]; exact (spec_ok _).2 stay
  next z =>
  refine spec_bind (committee_title_spec (hr.1 ▸ hr.2)) fun t ht => spec_bind (committee_title_spec (hs.1 ▸ hs.2)) fun u hu => ?_
  rw [dig_eq, bind_tc_ok, ht, hu, hr.1, hs.1]
  split
  swap
  · next no => rw [if_neg fun c => no (decide_eq_true c.2.2.2)]; exact (spec_ok _).2 stay
  next yes =>
  rw [if_pos ⟨hr.2, hs.2, by scalar_tac, of_decide_eq_true yes⟩]
  refine spec_bind (report_on_spec r report) fun o ho => ?_
  rw [hr.1] at ho
  generalize reportOn X.toTables (bytes old.val) (bytes report.val) = y at ho ⊢
  cases ho with
  | none => exact (spec_ok _).2 stay
  | @some p y hp =>
  refine spec_bind (hash_dig s hs.1) fun n hn => spec_bind (get_spec h.new (p.«name», n)) fun o ho => ?_
  have ek : digs (p.«name», n) = (fix 64 y.«name», fix 64 (committeeHash X.toTables (bytes new.val))) := by
    rw [digs, hn, _root_.Rust.fixed, hp.called]
  have adds : (do
      let k ← alloc.sync.Arc.new p.key
      let m ← approval.add a.new (p.«name», n) ({ old := r, new := s, key := k } : Joining) runs
      ok (true, ({ a with new := m } : Approvals))) ⦃ r => GrantAdded X.toTables q
        (some { q with new := added q.new (digs (p.«name», n)) ⟨bytes old.val, bytes new.val, keyBytes y⟩ runs.val }) r ⦄ := by
    rw [alloc.sync.Arc.new, bind_tc_ok]
    exact spec_bind (add_spec h.new _ ⟨hr, hs, _, _, hp.key, rfl⟩ runs) fun m hm => (spec_ok _).2 ⟨rfl, h.old, hm⟩
  rw [Option.bind_some, ← ek]
  generalize q.new (digs (p.«name», n)) = e at ho ⊢
  cases ho with
  | none => rw [if_pos (by simp)]; exact adds
  | @some x e he =>
  obtain ⟨j, i⟩ := x
  have ei : i.val = e.2 := he.2
  show (if i = 0#u64 then _ else _ : Result _) ⦃ _ ⦄
  split
  · next c => rw [if_pos (by simp [← ei, c])]; exact adds
  next c =>
  refine spec_bind (same_file_spec he.1 hr.1 hp.key) fun b hb => ?_
  split
  · next yes => rw [if_pos (by simp [hb.1 yes])]; exact adds
  · next no =>
    rw [if_neg fun d => (d e rfl).elim (fun z => c (UScalar.eq_of_val_eq (ei.trans z))) fun s => no (hb.2 s)]
    exact (spec_ok _).2 stay
theorem in_order_spec (t : task.Task) {old new : Committee} (ho : CommitteeFits (bytes old.val)) (hn : CommitteeFits (bytes new.val))
    {k : fips.PublicKey} {rho : Shared.Gauss.Key} {T : Vec 6 Fq} (hk : KeyIs X.toTables k rho T) :
    approval.in_order t old new k ⦃ r => r = inOrder X.toTables (asked t) (bytes old.val) (bytes new.val) (rho, T) ⦄ := by
  unfold approval.in_order
  refine spec_bind (precedes_spec ho hn) fun d hd => ?_
  have fail : ∀ {p : Prop} [Decidable p], ¬ p → (ok false : Result Bool) ⦃ r => r = decide p ⦄ :=
    fun c => (spec_ok _).2 (decide_eq_false c).symm
  have zero : (asked t).attempts = 0 ↔ t.attempts = 0#u8 := Fin.ext_iff.trans (UScalar.eq_equiv t.attempts 0#u8).symm
  unfold inOrder
  split
  swap
  · next no => exact fail fun e => no (hd.2 ⟨e.1, e.2.1⟩)
  next yes =>
  split
  swap
  · next no => exact fail fun e => no (zero.1 e.2.2.1)
  next z =>
  refine spec_bind (key_hash_spec hk) fun y hy => spec_mono (task_names_spec t y) fun r hr => Bool.eq_iff_iff.2 ?_
  rw [hr, hy, decide_eq_true_iff]
  exact ⟨fun e => ⟨(hd.1 yes).1, (hd.1 yes).2, zero.2 z, e⟩, fun e => e.2.2.2⟩
end Refine.MoulinMajorityFull
