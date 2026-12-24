import Refine.RimeEarned.Statement.Calls
import Refine.RimeEarned.Statement.Guards
/-! # The six steps run the test Paired

The claims hold on any values in memory, with no relation to a load. The test reads neither the rest and the share that a state
keeps nor the samplers, and on a fixed set it does not read the piece. A change of the signer's own number or gid after Commit fails (C0)
first and gives a plain refusal, and so does Commit under the true name after a change of gid. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Result Rust rime_earned
/-- On any row in memory, take a key whose test fails. The inner call of Commit gives a fault, and Commit under the name of this key
gives no reply where it returns. On a state that the crate's test (C0) passes, Open, Refine, Reveal, Sign and, if the credit covers the
request, Respond return for the account of the state, end it with a fault and leave the process as it was. -/
def TestedFirst : Prop := ∀ [rime_earned.Ext] (y : process.Process) x b, x.sound = ok false →
  (∀ seat account fresh stamp, session.commit_step x seat account fresh stamp b = ok (.Err .Fault)) ∧
  (∀ account fresh gid r y', pack.digest_at b 1#usize = ok gid → y.signer gid = ok (some x) →
    session.Process.commit y account fresh b = ok (r, y') → ∃ e, r = .Err e) ∧
  (∀ (u : session.Committed) f set, u.name.fits y wire.OPEN b = ok (.Ok x) → u.open y u.name.account f set b = ok (.Err (.Ended .Fault), y)) ∧
  (∀ (u : session.Opened) f, u.d.name.fits y wire.REFINE b = ok (.Ok x) → u.refine y u.d.name.account f b = ok (.Err (.Ended .Fault))) ∧
  (∀ (u : session.Refined) gid ctx msg, u.d.name.fits y wire.REVEAL b = ok (.Ok x) →
    u.reveal y u.d.name.account gid ctx msg b = ok (.Err (.Ended .Fault))) ∧
  (∀ u : session.Revealed, u.r.d.name.fits y wire.SIGN b = ok (.Ok x) → u.sign y u.r.d.name.account b = ok (.Err (.Ended .Fault))) ∧
  ∀ (u : session.Flagged) n, u.name.fits y wire.RESPOND b = ok (.Ok x) → session.asked b = ok n →
    y.covers u.name.gid u.name.account n = ok true → u.respond y u.name.account b = ok (.Err (.Ended .Fault), y)
/-- On any process in memory, take a state under a key whose test fails. Where Reveal, Sign or Respond returns, it ends the
state for its own account, but for the wait of Respond on a short credit, and gives it back to any other. Respond leaves the
process with its credits as it was. -/
def TestedLater : Prop := ∀ [rime_earned.Ext] (y : process.Process) x, x.sound = ok false → ∀ account b,
  (∀ (u : session.Refined) gid ctx msg r, y.signer u.d.name.gid = ok (some x) → u.reveal y account gid ctx msg b = ok r →
    if account = u.d.name.account then ∃ e, r = .Err (.Ended e) else r = .Err (.Stranger u)) ∧
  (∀ (u : session.Revealed) r, y.signer u.r.d.name.gid = ok (some x) → u.sign y account b = ok r →
    if account = u.r.d.name.account then ∃ e, r = .Err (.Ended e) else r = .Err (.Stranger u)) ∧
  ∀ (u : session.Flagged) r y', y.signer u.name.gid = ok (some x) → u.respond y account b = ok (r, y') → y' = y ∧
    if account = u.name.account then ∃ n c, session.asked b = ok n ∧ y.covers u.name.gid account n = ok c ∧
      if c then ∃ e, r = .Err (.Ended e) else ∃ v w, wire.wait b = ok v ∧ w.val = v.val ∧ r = .Err (.Wait u w)
    else r = .Err (.Stranger u)
/-- Under a key whose test fails, the call that writes responses, where it returns, gives a fault and appends nothing, on a row of any
kind and also where a mask is short. That this test comes after the keys of pairs are read, and that Reveal and Sign run the test a
second time after they have read these keys, is not stated. -/
def Faults : Prop := ∀ [rime_earned.Ext] (x : signer.Signer), x.sound = ok false →
  ∀ set mirror vw share ready list out r out', respond.put_responses x set mirror vw share ready list out = ok (r, out') →
    r = .Err .Fault ∧ out' = out
/-- What the test reads, where its digests return, which is shown for short lists (on small groups, for a party below 32). With the secret of a fixed set it passes just if the row has that kind too and the short digest, whose parts FixedHeld lists, is the kept one. On replicated pieces it passes just if the signer's number is that of its values and the kept short digest
is the one on gid, the number, all pair keys and the record of the row. On small groups it passes just if number and gid are those
of the store, the own key is the digest of the pair keys, and held, whose parts Guards lists, is the seal. With another number or
(on small groups) gid it fails whatever the digests do. -/
structure PairedClaims [rime_earned.Ext] (φ : Fns) : Prop where
  fixedTest : ∀ (g : group.Group) j x k, fixed_set.recover.brief g j x.key = ok k →
    signer.Signer.sound ⟨g, j, .Fixed x⟩ ⦃ (· = true ↔ g.row.kind = .Fixed ∧ k = x.short) ⦄
  fixedKind : ∀ (g : group.Group) j x, g.row.kind ≠ .Fixed → signer.Signer.sound ⟨g, j, .Fixed x⟩ = ok false
  piecesTest : ∀ (x : pieces.shares.Shares) g j k, x.brief g = ok k →
    signer.Signer.sound ⟨g, j, .Pieces x⟩ ⦃ (· = true ↔ j = x.i ∧ k = x.short) ⦄
  piecesNamed : ∀ (x : pieces.shares.Shares) g j, j ≠ x.i → signer.Signer.sound ⟨g, j, .Pieces x⟩ = ok false
  piecesRead : ∀ (x : pieces.shares.Shares) (g : group.Group) r, x.pairs.length ≤ 2 ^ 10 → g.row.record = ok r → r.length ≤ 2 ^ 10 →
    x.brief g ⦃ (bytes ·.val = φ.H "paired" [bytes g.gid.val, le 2 x.i.val, bytes x.pairs.val, bytes r.val] 32) ⦄
  groupsTest : ∀ (x : groups.store.Store) (g : group.Group) (j : U16) o k, groups.store.own_key x.gid x.i x.body = ok o → x.held g.row = ok k →
    signer.Signer.sound ⟨g, j, .Groups x⟩ ⦃ (· = true ↔ j.val = x.i.val ∧ g.gid = x.gid ∧ o = x.own ∧ k = x.seal) ⦄
  groupsNamed : ∀ (x : groups.store.Store) (g : group.Group) (j : U16), j.val ≠ x.i.val ∨ g.gid ≠ x.gid →
    signer.Signer.sound ⟨g, j, .Groups x⟩ = ok false
  groupsRead : ∀ gid (i : Usize) (v : groups.store.Body), i.val < 32 → v.pairs.length ≤ 2 ^ 10 → groups.store.own_key gid i v
    ⦃ (bytes ·.val = φ.H "own" [bytes gid.val, le 2 i.val, (v.pairs.val.eraseIdx i.val).flatMap (bytes ·.val)] 32) ⦄
/-- The steps run the test, and what it reads. -/
def Paired : Prop := TestedFirst ∧ TestedLater ∧ Faults ∧ ∀ [rime_earned.Ext] φ, Computes φ → PairedClaims φ
end Refine.RimeEarned
