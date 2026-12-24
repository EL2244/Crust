import Refine.MoulinMajorityFull.Proof.CoordinatorCode
/-! # The calls of the code against the calls of the model

CallsRef and CodeRef say, call by call, that the translated Session and ReadyBatch give what the model gives, for the
calls that drive makes. Each line has the form Ref, which speaks only where the model gives a value and asks no Bad
point. The calls of Plan are not among them. -/
open MoulinMajority MoulinMajority.ByteBlame
open MoulinMajority moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {i j : _root_.MoulinMajority.Party G}
variable (ρ : Rels)

/-- The session s holds a coordinator that stands for the model's session h, in a batch on the task t. Its places are old
parties, and form an initial part of the parties of t that begins with those that send now. -/
def SessionIs {Out : Type} (t : _root_.MoulinMajority.Task G) (s : signer.session.Session Out) (h : Session G) : Prop := h.whole = t ∧ ∃ A, s.coordinator = some A ∧ CoordinatorIs ρ A h ∧
  (∃ P, h.t.partyList <+: P ∧ P <+: t.partyList ∧ s.places.val.map pointOf = P.map G.point) ∧ ∀ x ∈ s.places.val, x matches .Old _
/-- The ready batch r holds a coordinator that stands for h, in a batch on the task t, and lists the parties of the
present task of h. -/
def BatchIs (t : _root_.MoulinMajority.Task G) (r : signer.session.ReadyBatch) (h : Session G) : Prop := h.whole = t ∧ CoordinatorIs ρ r.coordinator h ∧ Rust.nats r.parties.val = h.t.partyList.map G.point
variable (X : Tables)
/-- On states that S relates, each call of the code returns what the call of the model gives and keeps S, for indices
below 256 and messages below 2^60 bytes. advance gives outcomes that O relates, and keeps S only while it gives no
outcome. -/
structure CallsRef {σ τ α β : Type} (C : Calls Result σ α) (M : Calls Mo τ β) (S : σ → τ → Prop) (O : α → β → Prop) : Prop where
  take : ∀ s h x d, S s h → x < 256 → d.length < 2 ^ 60 → Ref X (C.take s x d) (M.take h x d) fun a b => a.1 = b.1 ∧ S a.2 b.2
  complaint : ∀ s h x d, S s h → x < 256 → d.length < 2 ^ 60 → Ref X (C.complaint s x d) (M.complaint h x d) fun a b => a.1 = b.1 ∧ S a.2 b.2
  disclosure : ∀ s h x d, S s h → x < 256 → d.length < 2 ^ 60 → Ref X (C.disclosure s x d) (M.disclosure h x d) fun a b => a.1 = b.1 ∧ S a.2 b.2
  asks : ∀ s h, S s h → Ref X (C.asks s) (M.asks h) Eq
  owing : ∀ s h, S s h → Ref X (C.owing s) (M.owing h) Eq
  finding : ∀ s h late, S s h → Ref X (C.finding s late) (M.finding h late) fun a b => a.1 = b.1 ∧ S a.2 b.2
  advance : ∀ s h, S s h → Ref X (C.advance s) (M.advance h) fun a b => Option.Rel (Option.Rel O) a.1 b.1 ∧ ((∀ o, a.1 ≠ some (some o)) → S a.2 b.2)
/-- The calls on batches, ready batches and signing sessions meet those of the model for one key. A batch opens at a
well-formed kit, on a rising set whose task passes Task.Ok, files that pass Filed, salts of 64 bytes and a number of
attempts that the cap on the dealing does not cut; the model tests none of these. A signing session opens on at most
32 attempts and a message below 2^60 bytes. -/
structure CodeRef (X : Rust.Ext) (k : Kit G) (j₀ : _root_.MoulinMajority.Party G) (key : KeyInfo) : Prop where
  run : ∀ t, CallsRef X.toTables (code j₀).run (model (G := G) k.K key).run (SessionIs ρ t) (BatchIs ρ t)
  signs : ∀ t, CallsRef X.toTables (code j₀).signs (model (G := G) k.K key).signs (SessionIs ρ t) Eq
  batch : ∀ (a : ByteBlame.CorruptReply G) files S (K : Size) i nu dr, a.key = key → let t : _root_.MoulinMajority.Task G := .batch (List.toFinset S) key K
    k.Ok → Road.Batch t → t.partyList.head? = some i → t.partyList = S → Filed k.K.key a files (X.hashed "cohort" [files.1]) → ¬ (4 < K.attempts ∧ 2 ^ 24 < dealBytes t i) →
    nu.length = 64 → dr.length = 64 → Ref X.toTables ((code j₀).batch files.1 files.2 (S.map G.point) K (nu, dr))
      ((model (G := G) k.K key).batch files.1 files.2 (S.map G.point) K (nu, dr)) (Option.Rel fun a b => SessionIs ρ t a.1 b.1 ∧ a.2 = b.2)
  attempts : ∀ t r h, BatchIs ρ t r h → Ref X.toTables ((code j₀).attempts r) ((model (G := G) k.K key).attempts h) Eq
  opens : ∀ t r h n m, BatchIs ρ t r h → n ≤ 32 → m.length < 2 ^ 60 → Ref X.toTables ((code j₀).opens r n m) ((model (G := G) k.K key).opens h n m)
    fun a b => Option.Rel (fun a b => SessionIs ρ t a.1 b.1 ∧ a.2 = b.2) a.1 b.1 ∧ BatchIs ρ t a.2 b.2
  complaint : ∀ t r h x d, BatchIs ρ t r h → x < 256 → d.length < 2 ^ 60 →
    Ref X.toTables ((code j₀).complaint r x d) ((model (G := G) k.K key).complaint h x d) fun a b => a.1 = b.1 ∧ BatchIs ρ t a.2 b.2
/-- Under the premises of CodedOnCode, CodeRef holds for each key, for some relations on attempts and jobs. -/
def CodeRefs : Prop := ∀ (G : Setup) (k : Kit G) (X : Rust.Ext) (j₀ : _root_.MoulinMajority.Party G) key, k.Ok → System.Platform.numBits = 64 →
  (∀ pk, X.valid pk = true ↔ k.K.key pk) → ring.HeldLaws X → ∃ ρ, CodeRef ρ X k j₀ key
end Refine.MoulinMajorityFull.Coordinator
