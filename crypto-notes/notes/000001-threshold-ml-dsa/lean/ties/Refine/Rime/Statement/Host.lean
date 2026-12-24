import Refine.Rime.Statement.Calls
import Rust.RimeHost.Funs
/-! # The calls that carry duties of a host

But for Places, the claims on host.rs and on the frames of link.rs hold for all groups, signers and sessions that the types allow. They say what each call returns, from
the bytes, or from the call that it wraps if that call returns. The games call start and repair_key, and only the game of Refine/RimeOpen/Statement/Framed.lean passes framed replies, so
no other bound counts the hash of a frame, and none speaks of a host that keeps the duties of the crate's README by these calls. No claim says that a
frame shows its sender: each party that knows the key's name can form each frame. Where two heads are equal, a reply to one request passes
for the other. Refine/RimeOpen/Statement/Face.lean has the claims on the public calls of the open form. Of the face of the clear form
(clear_link.rs), only recover and the call that forms a head are translated, so no claim says which step and bytes its calls give it. -/
noncomputable section
namespace Rime.Tie.Host
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed

def code : host.Step → ℕ
  | .Offer => 1 | .Commit => 2 | .Reveal => 3 | .Sign => 4 | .Respond => 5 | .Pair => 6 | .Attest => 7 | .Accuse => 8
/-- The input of SHAKE256 for the head of a reply: the key's name, the party, the step and the request. -/
def named (gid : Dig) (l : ℕ) (step : host.Step) (q : Bytes) : Bytes := frame "rime/keygen/reply" [gid.bytes, le16 l, le16 (code step), q]
/-- The head of a reply is 64 bytes of that hash. -/
def head {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (gid : Dig) (l : ℕ) (step : host.Step) (q : Bytes) : Bytes :=
  first (O.shake256 (named gid l step q)) 64
/-- **Frames.** Signers of both forms make the head on their key's name and their number, and framed puts it before a value. The entry
that a coordinator keeps for a request is answered by the strings that hold a value behind the head, fits these and the empty string, and gives the bytes
after the head. An empty request awaits nothing. The inputs differ if the key's name, the party, the step or the request differs. -/
def Frames : Prop := (∀ [rime.Ext] (φ : Fns) (ρ : Row) (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O → ∀ step (q : Slice U8), Room q.length →
    (∀ x, open_link.OpenSigner.head x step q ⦃ a => bytes a.val = head O (dig x.x.g.gid) x.x.share.i.val step (bytes q.val) ⦄) ∧
    (∀ x, clear_link.ClearSigner.head x step q ⦃ a => bytes a.val = head O (dig x.x.c.g.gid) x.x.share.i.val step (bytes q.val) ⦄) ∧
    ∀ gid l, link.Asked.new gid l step q ⦃ a => ∀ b : Slice U8,
      let under := q.val ≠ [] ∧ 64 < b.length ∧ head O (dig gid) l.val step (bytes q.val) <+: bytes b.val
      link.Asked.answers a b ⦃ u => u = true ↔ under ⦄ ∧ link.Asked.fits a b ⦃ u => u = true ↔ b.val = [] ∨ under ⦄ ∧
        link.Asked.value a b ⦃ v => v.val = if q.val = [] then [] else b.val.drop 64 ⦄ ⦄) ∧
  (∀ [rime.Ext] a (m : alloc.vec.Vec U8), Room m.length → link.framed a m ⦃ r => r.val = a.val ++ m.val ⦄) ∧
  ∀ gid l step q gid' l' step' q', l < 2 ^ 16 → l' < 2 ^ 16 → q.length < 2 ^ 63 → named gid l step q = named gid' l' step' q' →
    gid = gid' ∧ l = l' ∧ step = step' ∧ q = q'
/-- **The request for two signers** is that of pair_request. The session changes only where the value own is empty and the result is
Abort::Nobody, and then by the call silent on the signer own. -/
def Notes : Prop := ∀ [rime.Ext] x y (own : U16) (b c : Slice U8) r, judge.OpenSession.pair_request x y own b c = ok r →
  host.OpenSession.request_pair x y own b c ⦃ r' x' => r' = r ∧
    if c.val = [] ∧ r = .Err .Nobody then ∃ q : U16, q.val = 2 ^ (own.val - 1) ∧ judge.OpenSession.silent x q = ok x' else x' = x ⦄
/-- **Expected values.** A run starts only at the place that the caller expects, and a key for a repair leaves only under the expected
name. The terms of a row are its fields, and description_row gives the row that the crate's reader of descriptions finds. The signer and the
coordinator of the open form take no key of another form, and the signer of the clear form recovers as the signer inside it. -/
def Expects : Prop := ∀ [rime.Ext],
  (∀ place s d f r, keygen.KeyGen.start s d f = ok r → host.KeyGen.start_at place s d f ⦃ r' => r' = match r with
    | .Ok z => if z.1.i = place then .Ok z else .Err .Refused | .Err e => .Err e ⦄) ∧
  (∀ gid s d c p r, repair.repair_key s d c p = ok r → host.repair_key_for gid s d c p ⦃ r' => r' = match r with
    | .Ok z => if z.1 = gid then .Ok z.2 else .Err .Refused | .Err e => .Err e ⦄) ∧
  (∀ r, host.Row.threshold r = ok r.t ∧ host.Row.parties r = ok r.n ∧ host.Row.options r = ok (r.suite, r.bound, r.wanted)) ∧
  (∀ d r, describe.Description.read d = ok r → host.description_row d ⦃ r' => r' = match r with | .Ok z => .Ok z.row | .Err e => .Err e ⦄) ∧
  (∀ s d b r, session.Signer.recover s d b = ok r → open_link.OpenSigner.recover s d b ⦃ r' => r' = match r with
    | .Ok x => if params.Row.form x.g.row = ok .Open then .Ok ⟨x⟩ else .Err .Refused | .Err e => .Err e ⦄) ∧
  (∀ (y : group.Group) order, params.Row.form y.row ≠ ok .Open → open_link.OpenCoordinator.new y order ⦃ r => Refuses r .refused ⦄) ∧
  ∀ s d b r, clear.ClearSigner.recover s d b = ok r → clear_link.ClearSigner.recover s d b ⦃ r' => r' = match r with
    | .Ok x => .Ok ⟨x⟩ | .Err e => .Err e ⦄
variable [Form]
/-- **The place of a run.** In the suites of Refines, description_row gives T, N, the suite and the options of the description. If it lists the key of
the seed for the party i, start_at gives the result of start at the place i, and no run at another place. -/
def Places : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O →
  ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    host.description_row d ⦃ r => Gives r fun z => z.t.val = ρ.t ∧ z.n.val = ρ.n ∧ z.attempts.val = ρ.K ∧ z.suite = suiteName ρ ∧ z.bound = Form.bound ∧
      z.wanted = decide (Form.mode = .wanted) ⦄ ∧
    ∀ s fresh i, Lists O p i (key s) →
    ∀ place : U16, host.KeyGen.start_at place s d fresh ⦃ r => if place.val = number i then keygen.KeyGen.start s d fresh = ok r
      else Refuses r .refused ∨ Refuses r .nobody ⦄
end Rime.Tie.Host
