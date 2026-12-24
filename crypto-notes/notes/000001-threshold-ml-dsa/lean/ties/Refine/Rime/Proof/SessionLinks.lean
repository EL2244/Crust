import Refine.Rime.Proof.Sets
import Refine.Rime.Proof.Wipe
import Refine.Rime.Proof.Accept
import Refine.Rime.Proof.Steer
import Refine.Rime.Proof.Frame
import Refine.Rime.Proof.Pack
import Refine.Rime.Proof.Sample
import Refine.Rime.Statement.Calls
import Refine.Rime.Proof.SessionModel
import Refine.Rime.Proof.SessionBytes
/-! # The states of a session as values of the model -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust rime Rime.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- What the steps of a session read of a group. -/
structure Keyed (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsRow y.row ρ
  gid : dig y.gid = g.gid
  matrix : IsMat y.a g.A
  tr : bytes y.tr.val = take 64 (fipsAt O g.pk.encode)
  table : IsTable y.steer g.A g.key
  nonce : ∃ s, y.nonce.val = [s] ∧ Refine.Gauss.IsShape s (32 * ρ.V, 1) (ρ.V, 1) 5 6
  trials : ∃ t, y.trials.val = [t] ∧ TrialsAre t ρ.Z
/-- What they read of a signer. -/
structure Ready (O : Oracles φ κ) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  keyed : Keyed O x.g g
  party : IsParty x.share.i a.i
  root : key x.share.key = a.rootKey
  pair : ∀ (j : Fin ρ.n) (b : U16), IsParty b j → j ≠ a.i → share.Share.pair x.share b ⦃ k => key k = a.pairKeys j ⦄
  scaled : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.scaled x.share x.g.row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄
  rest : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.rest x.share x.g.row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄

variable (g : Group (G φ κ)) (a : Held (G φ κ))
def Owns (o : session.Owner) : Prop := dig o.gid = g.gid ∧ IsParty o.i a.i
def IsOffer (o : session.Offer) (hd : Dig) : Prop := Owns g a o.owner ∧ dig o.hd = hd
/-- The nonces of all attempts. -/
def AreNonces (l : List arith.Pair) (y : Fin ρ.K → Option Pair) : Prop :=
  l.length = ρ.K ∧ ∀ k : Fin ρ.K, ∃ x, l[k.val]? = some x ∧ IsPair (2 ^ 21) x ((y k).getD 0)
structure Commits (c : session.Committed) (hd : Dig) (v : Masked.Values ρ) : Prop where
  (owner : Owns g a c.owner) (hd : dig c.hd = hd) (token : dig c.tk = v.token)
  (nonces : AreNonces c.nonces.val v.nonce) (sd : seed c.sd = v.sd) (commit : dig c.cm = v.commit)
structure IsCommitted (c : session.Committed) (hd : Dig) (v : Masked.Values ρ) : Prop extends Commits g a c hd v where
  plain : c.handles.val = []
def IsPending (q : session.Pending) (v : Masked.Values ρ) : Masked.Req ρ (φ.world κ) → Prop
  | .reveal hd S cms sum ctx msg => IsCommitted g a q.c hd v ∧ a.i ∈ S.1 ∧ IsSet q.signers S.1 ∧
    bytes q.cms.val = members S.1 (cms ·) ∧ bytes q.sum.val = wraps sum ∧ bytes q.ctx.val = ctx ∧ bytes q.msg.val = msg ∧
    ctx.length < 256 ∧ cms a.i = v.commit ∧ 66 + ctx.length + msg.length ≤ Usize.max
  | _ => False
structure Reveals (r : session.Revealed) (hd : Dig) (z : Masked.Values ρ × Masked.Session ρ (φ.world κ)) : Prop where
  (c : Commits g a r.c hd z.1) (mem : a.i ∈ z.2.S.1) (set : IsSet r.s z.2.S.1) (mu : bytes r.mu.val = z.2.mu)
  (ssid : dig r.ssid = z.2.ssid) (cms : bytes r.cms.val = members z.2.S.1 (z.2.commits ·)) (sum : bytes r.sum.val = wraps z.2.sum)
structure IsRevealed (r : session.Revealed) (hd : Dig) (z : Masked.Values ρ × Masked.Session ρ (φ.world κ)) : Prop
    extends Reveals g a r hd z where
  plain : r.c.handles.val = []
/-- The state that waits for Respond holds the picks, the label and the bits of the responses y. -/
def IsFlagged (O : Oracles φ κ) (g : Group (G φ κ)) (a : Held (G φ κ)) (f : session.Flagged) (hd : Dig) (y : Fin ρ.K → Option (Vec 5 Fq)) : Prop :=
  Owns g a f.owner ∧ dig f.hd = hd ∧ ∃ (S : SignerSet (G φ κ)) (v : Masked.Values ρ) (mu : Bytes) (W p : _), a.i ∈ S.1 ∧ IsSet f.s S.1 ∧
    ArePicks g f.picks.val mu W p ∧ AreNonces f.nonces.val v.nonce ∧ y = answersBy O a S (dig f.lb) v p ∧
    f.bits.val.length = ρ.K ∧ ∀ k : Fin ρ.K, (f.bits.val[k.val]!).val = (y k).isSome.toNat
/-- The streams that the seeds of the listed parties give. -/
def ArePads (O : Oracles φ κ) (pads : List (alloc.vec.Vec U8)) (l : List (Fin ρ.n)) (sd : Fin ρ.n → Seed) : Prop :=
  owned pads = l.map fun j => first (O.shake256 (inputMasked (W' := φ.world κ) pre (.commit g.gid j (sd j)))) (64 + 1920 * ρ.K)
end Rime.Tie
