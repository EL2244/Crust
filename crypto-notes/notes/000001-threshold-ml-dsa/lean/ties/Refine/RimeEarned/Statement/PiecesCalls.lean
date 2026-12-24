import Refine.RimeEarned.Statement.Pieces
import Refine.RimeEarned.Statement.Signer
import Rust.RimeEarnedPieces.Funs
/-! # The claims on the calls for keys on replicated pieces

Each claim says that the call returns on all incoming bytes, and it fixes the whole result: the value, the next state and the kind
of a refusal. A signer is read by IsSigner. Enrolments that are written have under 2^31 bytes. Runs, searches, tallies and relays have private fields, so the claims say that relations exist which the first
calls set up and each step keeps. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped rime_earned.pieces
namespace Refine.RimeEarned.Pieces
variable [rime_earned.Ext] (φ : Fns)

/-- Enrolments, descriptions, CheckRecord and Load. The signer that Load gives forms the rests and shares of section 6. -/
structure RecordClaims : Prop where
  enrol : ∀ s, describe.enrol s ⦃ (Gives Same · (enrol φ (bytes s.val))) ⦄
  written : ∀ x ρ (e : Slice (alloc.vec.Vec U8)), IsRow x ρ → (owned e.val).flatten.length < 2 ^ 31 →
    describe.describe x e ⦃ (Same · (if ∀ k ∈ owned e.val, k.length = 4160 then written φ ρ (owned e.val) else [])) ⦄
  check : ∀ (d record : Slice U8) view₁ (signatures : Slice U8), pieces.record.group d record view₁ signatures ⦃ (Gives IsGroup · (do
    (← describe φ (bytes d.val)).check φ (bytes record.val) (bytes view₁.val) (bytes signatures.val))) ⦄
  load : ∀ s (d store signatures : Slice U8), load.load s d store signatures
    ⦃ (Gives IsSigner · (load φ (bytes s.val) (bytes d.val) (bytes store.val) (bytes signatures.val))) ⦄

structure Runs where
  (run : keygen.KeyGen → Run → Prop) (search : keygen.Search → Search → Prop) (tally : check.Tally → Tally → Prop)
  (relay : keygen.Relay → Board → Prop)
/-- An entry that waits shows the mark of its run and round, and then gives the run and the entry. -/
def Runs.pending (R : Runs) (x : keygen.Pending) (y : Run × Fips204.Bytes) : Prop :=
  keygen.Pending.mark x ⦃ (bytes ·.val = y.1.mark φ) ⦄ ∧ keygen.Pending.release x ⦃ u m => R.run u y.1 ∧ Same m y.2 ⦄
def IsCertified (x : keygen.Certified) (z : Certified) : Prop :=
  keygen.Certified.impl.gid x ⦃ (bytes ·.val = z.gid) ⦄ ∧ keygen.Certified.impl.mark x ⦃ (bytes ·.val = z.mark) ⦄ ∧
  keygen.Certified.impl.store x ⦃ (bytes ·.val = z.store) ⦄ ∧ keygen.Certified.release x ⦃ (Same · z.message) ⦄
def Runs.next (R : Runs) : keygen.Next → Next → Prop
  | .Round x, .round u b => R.pending φ x (u, b)
  | .Check x, .check s => R.search x s
  | .Certified x, .certified z => IsCertified x z
  | .Back x e, .back u w => R.run x u ∧ why e = w
  | _, _ => False
/-- The parts of the guard of a run, with the record r of its row. It reads neither run, the opening and the last body nor the
description (but for did and the row), the kept entries, the record, kid and the values of a search beside its run.
The end of the check takes its verdict from the search's own copy of the row. The layout is the crate's own. -/
def guardParts (x : keygen.KeyGen) (r : Fips204.Bytes) : List Fips204.Bytes :=
  [bytes x.seed.val, le 2 x.i.val, le 1 x.run.round.val, bytes x.pledge.val, bytes x.run.d.did.val,
    bytes x.run.view.val, bytes x.run.first.val, bytes x.run.fourth.val, bytes x.run.salt.val, bytes x.run.rho.val, r,
    x.run.holders.val.flatMap (le 8 ·.val) ++ x.held.val.flatMap (le 8 ·.val), bytes x.pairs.val, bytes x.seeds.val]
/-- Key generation. A tally with the label of the search is a part of that search. The guard passes on what calls made, so the
step of the specification has no such test, and three claims read it on any values in memory, where its digest returns, which is shown for short lists. -/
structure RunClaims (R : Runs) : Prop where
  start : ∀ s (d : Slice U8) fresh, keygen.KeyGen.start s d fresh
    ⦃ (Gives (R.pending φ) · (Run.start φ (bytes s.val) (bytes d.val) (bytes fresh.val))) ⦄
  reply : ∀ x u (b : Slice U8), R.run x u → keygen.KeyGen.reply x b ⦃ (Gives (R.next φ) · (u.reply φ (bytes b.val))) ⦄
  length : ∀ x u, R.run x u → keygen.KeyGen.reply_len x ⦃ (·.val = (u.t.d.parties.map (u.t.bodyLen · + 4627)).sum) ⦄
  /-- The claim on replies also holds after a change in memory of the value from which a run draws, or of its opening or last body
  at the same length, so the own body can fail (V4) or (V5) before it leaves and before the next reply is read. -/
  upset : ∀ x u z, R.run x u → R.run { x with root := z } { u with run := bytes z.val }
  reopened : ∀ x u z, R.run x u → z.length = x.opening.length → R.run { x with opening := z } { u with opening := bytes z.val }
  remade : ∀ x u z, R.run x u → z.length = x.mine.length → R.run { x with mine := z } { u with mine := bytes z.val }
  guardRefuses : ∀ (x : keygen.KeyGen) b k, x.waiting = ok k → k ≠ x.guard → x.reply b = ok (.Err .Fault)
  searchRefuses : ∀ (x : keygen.Search) v k, x.run.waiting = ok k → k ≠ x.run.guard → x.finish v = ok (.Err .Fault)
  guardReads : ∀ (x : keygen.KeyGen) r, x.run.d.row.record = ok r → r.length ≤ 2 ^ 10 → x.pairs.length ≤ 2 ^ 10 →
    x.seeds.length ≤ 2 ^ 20 → x.run.holders.length ≤ 2 ^ 16 → x.held.length ≤ 2 ^ 16 →
    x.waiting ⦃ (bytes ·.val = φ.H "guard" (guardParts x (bytes r.val)) 32) ⦄
  samples : ∀ x s, R.search x s → keygen.Search.samples x ⦃ (·.val = s.g.ρ.nc) ⦄
  part : ∀ x s (a e : U64), R.search x s → keygen.Search.part x a e ⦃ (R.tally · (s.part a.val e.val)) ⦄
  finish : ∀ x s (v : alloc.vec.Vec check.Tally) l, R.search x s → List.Forall₂ R.tally v.val l →
    (∀ t ∈ l, t.s.label φ = s.label φ → t.s = s) → keygen.Search.finish x v ⦃ (Gives IsCertified · (s.finish φ l)) ⦄
  new : ∀ d : Slice U8, keygen.Relay.new d ⦃ (Gives R.relay · (Board.start φ <$> describe φ (bytes d.val))) ⦄
  takes : ∀ x t (j : U16) (b : Slice U8), R.relay x t → keygen.Relay.takes x j b ⦃ r => r = true ↔ t.Takes φ j.val (bytes b.val) ⦄
  /-- A refusal leaves the relay as it was. -/
  round : ∀ x t (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    Gives (fun out z => Same out z.1 ∧ R.relay x' z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → R.relay x' t ⦄
  published : ∀ x t (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.finish x v ⦃ (Gives (fun p z =>
    (bytes p.record.val, bytes p.first.val, bytes p.signatures.val) = z) · (t.finish φ (owned v.val))) ⦄

omit [rime_earned.Ext] in
/-- Enrolments, descriptions, CheckRecord and Load, with what a loaded key forms. -/
def Loads : Prop := ∀ [rime_earned.Ext] φ, Computes φ → RecordClaims φ
omit [rime_earned.Ext] in
/-- Key generation with the key check, for a party and for the relay. -/
def Generates : Prop := ∀ [rime_earned.Ext] φ, Computes φ → ∃ R, RunClaims φ R
end Refine.RimeEarned.Pieces
