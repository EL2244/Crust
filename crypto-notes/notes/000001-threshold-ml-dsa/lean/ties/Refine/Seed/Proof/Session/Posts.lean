import Refine.Seed.Proof.Session.Inv
import Refine.Seed.Proof.Session.Dealing
import Refine.Seed.Proof.Session.Given

/-! # The posts of a delivery, and what a step assumes and gives -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

/-! ## The posts of a delivery -/

/-- A post as the value that the inbox holds. -/
def msgOf (b : List U8) (p : log.Post) : Log.Message :=
  ⟨dig p.id, p.parts.val.map dig, spanOf b p.body, spanOf b p.signature, p.part.map (spanOf b), p.twice⟩

/-- The code's posts ps are the inbox x of the delivery b, under this run, step and ring. -/
structure Reads (H : Calls) (st : setup.Setup) (run : Dig) (step : ℕ) (keys : setup.Keyring) (b : Slice U8)
    (ps : List log.Post) (x : F → Option Log.Message) : Prop where
  rise : ps.Pairwise (·.sender.val < ·.sender.val)
  range : ∀ p ∈ ps, 1 ≤ p.sender.val ∧ p.sender.val ≤ st.n.val
  within : ∀ p ∈ ps, Within b.val p.body ∧ Within b.val p.signature ∧ ∀ s ∈ p.part, Within b.val s
  inbox : ∀ j y, x j = some y ↔ ∃ p ∈ ps, pt p.sender = j ∧ y = msgOf b.val p
  shape : ∀ p ∈ ps, let y := msgOf b.val p
    (y.id = H.post run p.sender.val ([step, y.parts.length] ++ y.parts.flatMap Log.bytesOf ++ y.body) ∧
      (y.parts.length = 0 ∨ y.parts.length = st.n.val)) ∨ (y.parts = [0] ∧ y.body = [])
  signed : ∀ p ∈ ps, Log.signedBy H.toCalls keys p.sender.val Log.context (Log.bytesOf (dig p.id)) (spanOf b.val p.signature)

/-- Each part that came has the digest that its post names for this reader. -/
def Fits (H : Calls) (me : ℕ) (x : F → Option Log.Message) : Prop :=
  ∀ j, ∀ y ∈ x j, ∀ c ∈ y.part, y.parts[me - 1]? = some (H.part c)

theorem span_eq (b : List U8) (s : log.Span) : Log.within (nats b) (Log.range s) = spanOf b s := by
  simp [Log.within, Log.range, spanOf, nats, List.map_take, List.map_drop]
theorem span_slice (b : List U8) (s : log.Span) : nats (List.slice s.«from».val s.«to».val b) = spanOf b s := by
  rw [spanOf, List.slice, List.drop_take]
theorem span_lt (b : List U8) (s : log.Span) : ∀ x ∈ spanOf b s, x < 256 := nats_lt _
theorem span_length {b : List U8} {s : log.Span} (h : Within b s) : (spanOf b s).length = s.«to».val - s.«from».val := by
  have := h.2
  simp [spanOf]; omega

/-- The bytes of a range, as the code cuts them. -/
theorem cut_span (b : Slice U8) (s : log.Span) (h : Within b.val s) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := s.«from», «end» := s.«to» }
      ⦃ r => nats r.val = spanOf b.val s ⦄ := by
  obtain ⟨h1, h2⟩ := h
  step as ⟨r, e1, e2⟩
  rw [e1, span_slice]

section
variable {H : Calls} {st : setup.Setup} {run : Dig} {step : ℕ} {keys : setup.Keyring} {b : Slice U8} {ps : List log.Post}
  {x : F → Option Log.Message} (h : Reads H st run step keys b ps x) (hn : st.n.val ≤ 128)
include h hn

theorem Reads.pt_val {p : log.Post} (hp : p ∈ ps) : (pt p.sender).val = p.sender.val :=
  val_cast (by have := h.range p hp; omega)
theorem Reads.party {p : log.Post} (hp : p ∈ ps) : pt p.sender ∈ (model st).committee () := by
  rw [mem_committee hn, h.pt_val hn hp]; exact h.range p hp
theorem Reads.length : ps.length ≤ st.n.val := by
  have nd : (ps.map (·.sender.val)).Nodup := (List.pairwise_map.2 h.rise).imp ne_of_lt
  have := (List.subperm_of_subset nd (l₂ := List.range' 1 st.n.val) fun j hj => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
    have := h.range p hp
    rw [List.mem_range'_1]; omega).length_le
  simpa using this
theorem Reads.inj {p q : log.Post} (hp : p ∈ ps) (hq : q ∈ ps) (e : pt p.sender = pt q.sender) : p = q := by
  have e' : p.sender.val = q.sender.val := by rw [← h.pt_val hn hp, ← h.pt_val hn hq, e]
  exact List.inj_on_of_nodup_map (f := fun p : log.Post => p.sender.val) ((List.pairwise_map.2 h.rise).imp ne_of_lt) hp hq e'
theorem Reads.at {p : log.Post} (hp : p ∈ ps) : x (pt p.sender) = some (msgOf b.val p) := (h.inbox _ _).2 ⟨p, hp, rfl, rfl⟩
theorem Reads.rises : Rises (ps.map fun p => pt p.sender) := by
  rw [Rises, List.pairwise_map]
  exact h.rise.imp_of_mem fun hp hq c => by rwa [h.pt_val hn hp, h.pt_val hn hq]

/-- What a rising list of parties reads from the inbox, post by post. -/
theorem Reads.present {α : Type} {l : List F} (hl : Rises l) (g : F → Log.Message → Option α) :
    present l (fun j => (x j).bind (g j)) = ps.filterMap fun p =>
      if pt p.sender ∈ l then (g (pt p.sender) (msgOf b.val p)).map (pt p.sender, ·) else none := by
  refine present_ext hl ?_ fun y => ?_
  · refine (h.rises hn).sublist ?_
    clear h
    induction ps with
    | nil => exact .slnil
    | cons p ps ih =>
      rw [List.filterMap_cons]
      split
      · exact ih.cons _
      · rename_i y e
        split_ifs at e
        obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ih.cons₂ _
  · simp only [List.mem_filterMap, Option.bind_eq_some_iff, h.inbox, Option.ite_none_right_eq_some, Option.map_eq_some_iff]
    constructor
    · rintro ⟨p, hp, c, a, e, rfl⟩; exact ⟨c, _, ⟨p, hp, rfl, rfl⟩, e⟩
    · rintro ⟨c, _, ⟨p, hp, e, rfl⟩, e'⟩; exact ⟨p, hp, e ▸ c, y.2, e ▸ e', by rw [e]⟩

/-- The post that log::by finds is the one that the inbox holds. -/
theorem Reads.by_spec [varve.Ext] (s : Slice log.Post) (hs : s.val = ps) (j : U16) (hj : j.val < 3329) :
    log.by s j ⦃ r => match r with
      | none => x (pt j) = none
      | some i => ∃ hi : i.val < ps.length, ps[i.val].sender = j ∧ x (pt j) = some (msgOf b.val ps[i.val]) ⦄ := by
  refine spec_mono (log_claim.2.1.2.2.2.2.1 s j) fun r hr => ?_
  rw [hs] at hr
  cases r with
  | none =>
    rw [Option.eq_none_iff_forall_ne_some]
    intro y hy
    obtain ⟨p, hp, e, -⟩ := (h.inbox _ _).1 hy
    have : p.sender = j := UScalar.eq_of_val_eq (by rw [← h.pt_val hn hp, e]; exact val_cast hj)
    exact List.idxOf?_eq_none_iff.1 hr.symm (List.mem_map.2 ⟨p, hp, this⟩)
  | some i =>
    obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 hr.symm
    have lt' : i.val < ps.length := by simpa using lt
    rw [List.getElem_map] at e
    exact ⟨lt', e, e ▸ h.at hn (List.getElem_mem _)⟩
end

/-- What log::read gives, as an inbox. -/
theorem reads_of {H : Calls} {st : setup.Setup} {run : Dig} {step me : ℕ} {keys : setup.Keyring} {b : Slice U8}
    {ps : List log.Post} (e : Log.posts H.toCalls st.n.val keys run step me (nats b.val) = some (ps.map Log.posted))
    (hn : st.n.val ≤ 128)
    (hw : ∀ p ∈ ps, Within b.val p.body ∧ Within b.val p.signature ∧ ∀ s ∈ p.part, Within b.val s) :
    let x := Log.inbox (nats b.val) (ps.map Log.posted)
    Reads H st run step keys b ps x ∧
      (Fits H me x ∨ ∃ j, ∃ y ∈ x j, y.part.isSome ∧ Log.Clash H.toCalls run j.val (nats b.val) y.id) := by
  intro x
  obtain ⟨a1, a2, a3⟩ := log_claim.2.2.2.1 H.toCalls _ keys run step me _ (nats_lt b.val) _ e
  have at' : ∀ p ∈ ps, x (pt p.sender) = some (msgOf b.val p) := fun p hp => by
    have := (a2 _ (List.mem_map_of_mem hp)).2.2.2
    simp only [Log.posted, span_eq, Option.map_map, Function.comp_def] at this
    exact this
  have pv : ∀ p ∈ ps, (pt p.sender).val = p.sender.val := fun p hp =>
    val_cast (by have := (a2 _ (List.mem_map_of_mem hp)).2.2.1; exact this.trans (by norm_num))
  refine ⟨⟨by simpa [List.pairwise_map, Log.posted] using a1, fun p hp => ?_, hw, fun j y => ⟨fun hy => ?_, ?_⟩,
    fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
  · have := a2 _ (List.mem_map_of_mem hp); exact ⟨this.1, this.2.1⟩
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hq)
    have : pt p.sender = j := by have := List.find?_some hq; exact of_decide_eq_true this
    exact ⟨p, hp, this, Option.some.inj (hy.symm.trans (this ▸ at' p hp))⟩
  · rintro ⟨p, hp, rfl, rfl⟩; exact at' p hp
  · have := (a3 _ _ (at' p hp)).2.2.1
    rw [pv p hp] at this
    exact this.imp id fun k => ⟨k.1, k.2.1⟩
  · have := (a3 _ _ (at' p hp)).2.2.2.1
    rwa [pv p hp] at this
  · by_contra c
    rw [not_or] at c
    exact c.1 fun j y hy z hz => ((a3 j y hy).2.2.2.2.1 z hz).resolve_right fun k => c.2 ⟨j, y, hy, by simp [Option.mem_def.1 hz], k⟩

/-! ## What a step assumes and gives -/

/-- The premises of a round. -/
structure World [varve.Ext] (H : Calls) (st : setup.Setup) (π : Process) (id : setup.Identity) (signer : ext.SigningKey)
    (m : Member (model st) (types st)) (r : session.Member) : Prop where
  calls : CallsAre H
  laws : Laws H
  ready : Ready H st π id
  keys : ∃ vk, phaseKeys H st π = some (signer, vk)
  inv : Inv H st π m
  holds : Holds H st π m r

/-- The keys that a round signs with are expanded keys. -/
theorem World.signing [varve.Ext] {H st π id signer m r} (w : World H st π id signer m r) :
    Log.SigningOk id.signing ∧ Log.SigningOk signer := by
  refine ⟨w.ready.2.2.2.2.2.2.2.2, ?_⟩
  obtain ⟨vk, h⟩ := w.keys
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  have := w.laws.2.2.2.2.1 _ _ ha
  split at h
  · cases h; exact this
  · obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact this

/-- The claim of a round on the inbox x. -/
def Outcome (H : Calls) (st : setup.Setup) (π : Process) (id : setup.Identity) (signer : ext.SigningKey)
    (m : Member (model st) (types st)) (r : session.Member) (x : F → Option Log.Message)
    (o : core.result.Result (alloc.vec.Vec U8) Abort × session.Member) : Prop :=
  match next H st π m x with
  | none => o = (.Err (refusal H st π m x), if number m.last = 3 ∨ number m.last = 4 then
      { r with dealt := none, held := alloc.vec.Vec.new _ } else r)
  | some (m', y) => Holds H st π m' o.2 ∧
      Log.outcome octets o.1 = (reply H st π m' id.signing signer y).elim (.inr .Signing) .inl

theorem frames_length (parts : List (List ℕ)) (B : ℕ) (h : ∀ p ∈ parts, p.length ≤ B) :
    (parts.flatMap Log.frame).length ≤ parts.length * (4 + B) := by
  induction parts with
  | nil => simp
  | cons p l ih =>
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := h p List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, Log.frame, List.length_cons, List.length_nil, Nat.succ_mul] at *
    omega

theorem step8 (s : session.Step) : (IScalar.hcast .U8 (read_discriminant s : Isize)).val = stepNumber (some s) := by
  cases s <;> simp [read_discriminant, session.Step.read_discriminant, stepNumber, IScalar.hcast_val_eq]
theorem step16 (s : session.Step) : (IScalar.hcast .U16 (read_discriminant s : Isize)).val = stepNumber (some s) := by
  cases s <;> simp [read_discriminant, session.Step.read_discriminant, stepNumber, IScalar.hcast_val_eq]
theorem step_eq (s t : session.Step) : session.Step.Insts.CoreCmpPartialEqStep.eq s t = ok (decide (s = t)) := by
  cases s <;> cases t <;>
    simp [session.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, session.Step.read_discriminant]

/-- A post: the member notes the step and the context, and seals the body and the parts. -/
theorem post_spec [varve.Ext] {H : Calls} (hH : CallsAre H) (hL : Laws H) (big : 2 ^ 63 ≤ Usize.max)
    (r : session.Member) (id : setup.Identity) (step : session.Step) (ctx : Std.Array U8 48#usize) (body : Slice U8)
    (parts : Slice (alloc.vec.Vec U8)) (signer : ext.SigningKey) (hi : Log.SigningOk id.signing)
    (hg : Log.SigningOk signer) (ho : r.hedge.owner.val < 256)
    (hs : step ≠ .Join → step ≠ .Show → r.signer = some signer) (hb : body.val.length ≤ 2 ^ 50)
    (hp : parts.val.length ≤ 128) (hq : ∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) :
    session.Member.post r id step ctx body parts ⦃ o => o.2 = { r with last := some step, context := ctx } ∧
      let n := stepNumber (some step)
      Log.outcome octets o.1 = (Log.written H.toCalls (if n = 1 ∨ n = 10 then id.signing else signer) r.me.val (dig ctx) n
        (nats body.val) (parts.val.map octets)
        (H.drawKey (sourceOf r.hedge).1 (sourceOf r.hedge).2.1 (sourceOf r.hedge).2.2 9 n)).elim (.inr .Signing) .inl ⦄ := by
  have sl : ∀ k (s : U8) rnd, Log.SigningOk k → log.seal k r.me ctx s body parts rnd ⦃ o => Log.outcome octets o =
      (Log.written H.toCalls k r.me.val (dig ctx) s.val (nats body.val) (parts.val.map octets) (key rnd)).elim
        (.inr .Signing) .inl ⦄ := fun k s rnd hk => by
    refine ((log_claim.2.1.2.1 H.toCalls (CallsAre.log_is hH)).2 ctx r.me s body parts (by
      simp only [Slice.length]; omega)).2 k rnd hk fun x hx => ?_
    obtain ⟨sig, h1, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := hL.2.2.2.1 _ _ _ _ _ h1
    have := frames_length (Log.strings parts) (2 ^ 50) fun p hp => by
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp; simpa using hq q hq'
    have l : (Log.strings parts).length = parts.val.length := List.length_map _
    have : ((Log.strings parts).flatMap fun p => Log.bytesOf (H.part p)).length = parts.val.length * 48 := by
      rw [List.length_flatMap]; simp [bytesOf_length, l]
    simp only [Log.replyOf, Log.headOf, Log.frame, List.length_append, List.length_cons, List.length_nil, Rust.nats_length] at *
    nlinarith
  unfold session.Member.post
  simp only [step_eq]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (source_key_spec H hH r.hedge 9#u8 _ ho) ?_; rintro rnd hr
  rw [step16] at hr
  split
  · rename_i c
    (try dsimp only); refine spec_bind (sl _ _ _ hi) ?_; rintro o h
    exact ret ⟨rfl, by rw [h, hr, step8, of_decide_eq_true c]; rfl⟩
  split
  · rename_i c
    (try dsimp only); refine spec_bind (sl _ _ _ hi) ?_; rintro o h
    exact ret ⟨rfl, by rw [h, hr, step8, of_decide_eq_true c]; rfl⟩
  rename_i c d
  have := hs (by simpa using c) (by simpa using d)
  split
  · simp_all
  · rename_i k e
    obtain rfl : k = signer := Option.some.inj (e.symm.trans this)
    (try dsimp only); refine spec_bind (sl _ _ _ hg) ?_; rintro o h
    exact ret ⟨rfl, by rw [h, hr, step8, if_neg (by cases step <;> simp_all [stepNumber])]; rfl⟩

end Refine.Seed.Session.Proof
