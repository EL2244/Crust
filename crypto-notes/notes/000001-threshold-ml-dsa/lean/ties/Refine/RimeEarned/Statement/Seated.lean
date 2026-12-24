import Refine.RimeEarned.Statement.Calls
/-! # The steps after Open test the set of their state -/
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Result Rust rime_earned
/-- At a row, take a key of one of its parties and a set that is not the complement of its second copy, names a place at N or
above, does not hold T parties or lacks the own party. Let the test Paired return. On a state with this set and copy that the crate's test (C0) passes, Refine, Reveal, Sign and, if the credit covers the request, Respond
return for the account of the state and end it with a fault. The row in memory is one of those listed. That the sample host then
ends is not stated. Respond leaves the process as it was. -/
def Seated : Prop := ∀ [rime_earned.Ext] (x : signer.Signer) (ρ : Row) (set mirror : U64), IsRow x.g.row ρ →
  ρ.base ≤ x.i.val ∧ x.i.val < ρ.base + ρ.N → ¬(set.val + mirror.val = 2 ^ 64 - 1 ∧ ρ.Quorum set.val ∧ x.i.val ∈ ρ.members set.val) → ∀ (y : process.Process) b v,
  x.sound = ok v →
  (∀ (u : session.Opened) f, u.set = set → u.mirror = mirror → u.d.name.fits y wire.REFINE b = ok (.Ok x) →
    u.refine y u.d.name.account f b = ok (.Err (.Ended .Fault))) ∧
  (∀ (u : session.Refined) gid ctx msg, u.set = set → u.mirror = mirror → u.d.name.fits y wire.REVEAL b = ok (.Ok x) →
    u.reveal y u.d.name.account gid ctx msg b = ok (.Err (.Ended .Fault))) ∧
  (∀ u : session.Revealed, u.r.set = set → u.r.mirror = mirror → u.r.d.name.fits y wire.SIGN b = ok (.Ok x) →
    u.sign y u.r.d.name.account b = ok (.Err (.Ended .Fault))) ∧
  ∀ (u : session.Flagged) n, u.set = set → u.mirror = mirror → u.name.fits y wire.RESPOND b = ok (.Ok x) → session.asked b = ok n →
    y.covers u.name.gid u.name.account n = ok true → u.respond y u.name.account b = ok (.Err (.Ended .Fault), y)
/-- At a row with masks, take a key of one of its parties, a set and a second copy such that the set with the own party is not the
complement of the copy, and a list that names a flagged attempt. Where the call that writes responses returns, it gives a fault and
appends nothing. That the test reads the parties whose masks were added, and that Respond hands on the copy of its state, is not stated. -/
def Masked : Prop := ∀ [rime_earned.Ext] (x : signer.Signer) (ρ : Row) (set mirror : U64), IsRow x.g.row ρ → ρ.kind ≠ .fixed →
  ρ.base ≤ x.i.val ∧ x.i.val < ρ.base + ρ.N → (set.val ||| 2 ^ (x.i.val - ρ.base)) + mirror.val ≠ 2 ^ 64 - 1 →
  ∀ vw share (ready : Slice (Option session.Ready)) (list : Slice Usize) out r out', (∃ j ∈ list.val, ∃ u, ready.val[j.val]? = some (some u)) →
    respond.put_responses x set mirror vw share ready list out = ok (r, out') → r = .Err .Fault ∧ out' = out
end Refine.RimeEarned
