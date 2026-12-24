import Refine.Nunatak.Proof.Total.Oracles
/-! # What the calls of a party need of the engine, and what they keep -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

abbrev Sid64 := Std.Array U8 64#usize
/-- The keys hold two pieces and the matrix. -/
def KeysOk (k : nunatak.engine.Keys) : Prop := k.party.val < 3 ∧ (∃ A, IsMat k.a A) ∧
  ∀ J < 3, J ≠ k.party.val → ∃ s, IsPair (k.s1.val[J]!).val (k.s2.val[J]!).val s
/-- The roundings of a plan's old nonces. -/
def OldOk (plan : nunatak.engine.Plan) (old : List (alloc.vec.Vec U8)) : Prop := old.length = plan.old.val.length ∧
  ∀ g ∈ old, ∃ G : Vec 5 (ZMod 8), Rust.Below 8 g.val G
/-- Live plan sid s: s is a signer of the batch of this plan and name. Now plan: the hashes
are those of a batch of this plan. -/
structure EngineOk [nunatak.Ext] (Now : nunatak.engine.Plan → Prop)
    (Live : nunatak.engine.Plan → Sid64 → nunatak.engine.Signer → Prop) : Prop where
  dealer : ∀ keys (rq : Slice U8), KeysOk keys → Short rq → nunatak.engine.dealer keys rq ⦃ o =>
    ∀ one two, o = .Ok (one, two) → one.val.length + two.val.length < 2 ^ 40 ⦄
  first : ∀ keys plan (n1 n2 : Std.Array U8 32#usize) (rq : Slice U8) sid (old : alloc.vec.Vec (alloc.vec.Vec U8))
    (one two : Slice U8), Now plan → plan.roles.first = keys.party → KeysOk keys → IsRequest (bytes keys.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.val) →
    nunatak.hash.sid rq = ok sid → OldOk plan old.val → Short one → Short two →
    nunatak.engine.open_first keys rq old one two ⦃ o => ∀ s m, o = .Ok (s, m) → Live plan sid s ⦄
  second : ∀ keys plan (n1 n2 : Std.Array U8 32#usize) (rq : Slice U8) sid (old : alloc.vec.Vec (alloc.vec.Vec U8))
    (msg : Slice U8), Now plan → plan.roles.second = keys.party → KeysOk keys → IsRequest (bytes keys.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.val) →
    nunatak.hash.sid rq = ok sid → OldOk plan old.val → Short msg →
    nunatak.engine.open_second keys plan n1 n2 old msg ⦃ o => ∀ s m, o = .Ok (s, m) → Live plan sid s ⦄
  exchange : ∀ plan sid s (msg : Slice U8), Now plan → Live plan sid s → Short msg →
    nunatak.engine.Signer.exchange s msg ⦃ o s' => ∀ m, o = .Ok m → Live plan sid s' ⦄
  prepared : ∀ plan sid s, Now plan → Live plan sid s → nunatak.engine.Signer.finished s = ok true →
    nunatak.engine.Signer.prepared s ⦃ r => ∃ y, r = .Ok y ∧ Keepable y ∧ y.plan = plan ∧ y.sid = sid ∧
      y.tags.val.length < 2 ^ 30 ⦄
  named : ∀ plan sid s, Live plan sid s → s.sid = sid
  awaits : ∀ plan sid s, Live plan sid s → nunatak.engine.Signer.awaits_reply s ⦃ r =>
    nunatak.engine.Signer.finished s = ok !r ⦄

variable [nunatak.Ext] (Live : nunatak.engine.Plan → Sid64 → nunatak.engine.Signer → Prop)
/-- The batch in work, where S holds the names of the batches kept so far. -/
def Working (S : List Bytes) (x : nunatak.party.Party) : Prop := match x.preparing with
  | none => True
  | some (.Begun plan _) => PlanOk plan ∧ plan.roles.first = x.number
  | some (.Asked plan rq) => PlanOk plan ∧ plan.roles.first = x.number ∧ ∃ n1 n2 : Std.Array U8 32#usize,
      IsRequest (bytes x.public.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.val)
  | some (.Joined plan _ _) => PlanOk plan ∧ plan.roles.second = x.number
  | some (.Running plan s) => PlanOk plan ∧ (plan.roles.first = x.number ∨ plan.roles.second = x.number) ∧
      ∃ sid, Live plan sid s ∧ x.seen.val.getLast? = some sid ∧ bytes sid.val ∉ S
/-- Each nonce and attempt of the model belongs to one of its batches, which has at most 64 of each. -/
def Own (M : Names) : Prop := (∀ y ∈ M.nonces, y.1.1 ∈ M.batches ∧ y.1.2 < 64) ∧ (∀ id ∈ M.attempts, id.1 ∈ M.batches) ∧
  M.nonces.length ≤ 64 * M.batches.length ∧ M.attempts.length ≤ 64 * M.batches.length
/-- The marks of signing have notes and a state of the model, whose batches have the names S. -/
def Marked' (S : List Bytes) (x : nunatak.party.Party) : Prop :=
  ∃ K p N st, Tracks oraclesOf K p x N st ∧ Own N.names ∧ N.names.batches = S
/-- **The invariant.** -/
def Good (x : nunatak.party.Party) : Prop := ∃ S, Marked' S x ∧ x.seen.val.Nodup ∧
  (∀ s ∈ S, s ∈ x.seen.val.map fun a => bytes a.val) ∧ Working Live S x

end Refine.Nunatak
