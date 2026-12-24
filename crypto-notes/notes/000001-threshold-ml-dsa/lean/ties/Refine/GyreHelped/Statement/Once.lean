import Refine.GyreHelped.Statement.Signer
/-! # Each name once at a signer, and each group once at a sender

The game on the code takes each hand-off under a new name. One signer of the crate gives new names: a nonce hashes a count, a
hand-off strikes the nonce that it names, and the label hashes the request with that nonce (`Once`). This holds across restarts at
any count that is not below the one that the signer shows. So the caller stores the count before a nonce leaves the process, and
runs one `Signer` on a key at a time. With a count that lags by one, or with two signers on one key, a repeated seed lets one name be
stored twice (`Witness.restart`). A restart here keeps the key. In the crate it loads the stored key, which comes back as it was stored
(`Statement/Store`), and no claim joins the two. All calls of a run get one public value.

New names do not make new attempts: a signer takes one group under two labels if it is given MACs for both (`Witness.two_names`),
and two challenges on one attempt give the key. One label for a group rests on the senders. Each sends a group at most once, and
the senders of two requests have an honest one in common (`SendsOnce`). It also needs at most `h` corrupt helpers, MACs that cannot be
forged, no clash of labels, and one `Sender` for a batch at each helper (`Sender.new` clears all marks, so a helper that restarts drops
its batch). No claim here states these. In the model it is `Engine.OneLabel`.

No bound on forgery rests on these claims: the games of this tie have no nonce, take, restart, close or forget, and no term for the clashes below. At the
crate's own hashes the claims need the premise of `RealPlays`. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- A call that changes a signer (`close` and `forget_nonce` among them), or a restart on the same key at the count `n`, or at the one that the signer shows if it is higher. -/
inductive Call
  | nonce (seed : Array U8 32#usize) | take (b : Slice U8) | round1 (msg b : Slice U8) | round2 (b : Slice U8) | round3 (b : Slice U8)
  | restart (n : U64) | close (l : Array U8 64#usize) (g t : U32) | forget (v : Array U8 64#usize)
/-- The incoming bytes are fewer than `2^32`. -/
def Call.Fits : Call → Prop
  | .nonce _ | .restart _ | .close .. | .forget _ => True
  | .take b | .round1 _ b | .round2 b | .round3 b => Small b.val
/-- The round `i` and the name in its request `b` (the first 72 bytes), if the round answers. -/
def said (i : ℕ) (b : Slice U8) : core.result.Result (alloc.vec.Vec U8) Abort → List (ℕ × Bytes)
  | .Ok _ => [(i, (bytes b.val).take 72)]
  | .Err _ => []
/-- The translated call: the signer after it, and what it answered. -/
def Call.code [Ext] (p : key.Public) (x : sign.Signer) : Call → Result (sign.Signer × List (ℕ × Bytes))
  | .nonce seed => do let r ← x.nonce seed; ok (r.2, [])
  | .take b => do let r ← x.take p b; ok (r.2, [])
  | .round1 msg b => do let r ← x.round1 p msg b; ok (r.2, said 1 b r.1)
  | .round2 b => do let r ← x.round2 p b; ok (r.2, said 2 b r.1)
  | .round3 b => do let r ← x.round3 p b; ok (r.2, said 3 b r.1)
  | .restart n => do let m ← sign.Signer.impl.issued x; let y ← sign.Signer.resume x.key (if m < n then n else m); ok (y, [])
  | .close l g t => do let r ← x.close l g t; ok (r.2, [])
  | .forget v => do let r ← x.forget_nonce v; ok (r.2, [])
/-- The name in a record of the crate. -/
def nameOf (a : sign.Attempt) : Array U8 64#usize × U32 × U32 := (a.share.label, a.share.group, a.share.lane)
/-- The calls in turn: the signer after them, the names of all records that were added to its list, and all answers. -/
def play [Ext] (p : key.Public) : sign.Signer → List Call →
    Result (sign.Signer × List (Array U8 64#usize × U32 × U32) × List (ℕ × Bytes))
  | x, [] => ok (x, [], [])
  | x, c :: l => do
    let y ← c.code p x
    let r ← play p y.1 l
    ok (r.1, (y.1.attempts.val.drop x.attempts.val.length).map nameOf ++ r.2.1, y.2 ++ r.2.2)

variable (O : Oracles) {P : Setting}
/-- The step of the specification. -/
def Signer.step (s : Signer P) : Call → Signer P
  | .nonce seed => (s.issue O (bytes seed.val)).2
  | .take b => (s.take O (bytes b.val)).2
  | .round1 msg b => (s.round1 O (bytes msg.val) (bytes b.val)).2
  | .round2 b => (s.round2 O (bytes b.val)).2
  | .round3 b => (s.round3 O (bytes b.val)).2
  | .restart n => { s with nonces := [], held := [], issued := max s.issued n.val }
  | .close l g t => { s with held := s.held.eraseIdx (s.place (fixed 64 l.val, .ofNat _ g.val, .ofNat _ t.val)) }
  | .forget v => { s with nonces := s.nonces.erase (bytes v.val) }
/-- Before each call the signer holds fewer than `2^32` nonces and attempts. -/
def Signer.Room : Signer P → List Call → Prop
  | _, [] => True
  | s, c :: l => (Small s.nonces ∧ Small s.held) ∧ (s.step O c).Room l
/-- The label and the parts that a call hashes for a nonce that it gives out, or for the label of a hand-off that it accepts. -/
def Signer.input (s : Signer P) : Call → Option (Bytes × List Bytes)
  | .nonce seed => (s.issue O (bytes seed.val)).1.toOption.map fun _ =>
      (label "signer-nonce", [s.key.holder s.key.me, le 4 s.key.me, bytes seed.val, le 8 s.issued])
  | .take b => (s.take O (bytes b.val)).1.toOption.bind fun _ =>
      (read (takeBytes P.k) (bytes b.val)).map fun x => (label "label", [P.kid, x.1.2.1, x.1.1.bytes, x.1.2.2.1])
  | _ => none
/-- These inputs along a run. -/
def Signer.inputs : Signer P → List Call → List (Bytes × List Bytes)
  | _, [] => []
  | s, c :: l => (s.input O c).toList ++ (s.step O c).inputs l
/-- The digest takes one value at two distinct inputs of the list under one label. -/
def Clashes (l : List (Bytes × List Bytes)) : Prop := ∃ x ∈ l, ∃ y ∈ l, x.1 = y.1 ∧ x.2 ≠ y.2 ∧ O.digest x.1 x.2 = O.digest x.1 y.2

/-- **Each name once.** Take any calls and restarts on a signer that starts at any count (a new signer starts at zero), on any
bytes, while it has room. All return. No name is stored twice, the names held at the end are among those stored, in order, and no
round answers twice on one name, unless the digest clashes at two inputs that the run hashes for nonces or accepted hand-offs. -/
def Once : Prop := (∀ k, sign.Signer.new k = sign.Signer.resume k 0#u64) ∧
  ∀ [X : Ext] (O : Oracles) (P : Setting) p k (y : HolderKey P) (count : U64) (calls : List Call),
  let s : Signer P := ⟨y, [], [], count.val⟩
  Plays X O → IsPublic p P → IsHolderKey k y → (∀ c ∈ calls, c.Fits) → s.Room O calls →
  (do let x ← sign.Signer.resume k count; play p x calls) ⦃ x out =>
    Clashes O (s.inputs O calls) ∨ (out.1.Nodup ∧ (x.attempts.val.map nameOf).Sublist out.1 ∧ out.2.Nodup) ⦄

/-- If the call drops a name or a nonce that `x` holds, then `x'` does not hold it. -/
def Call.Gone (x x' : sign.Signer) : Call → Prop
  | .close l g t => (l, g, t) ∈ x.attempts.val.map nameOf → (l, g, t) ∉ x'.attempts.val.map nameOf
  | .forget v => v ∈ x.nonces.val → v ∉ x'.nonces.val
  | _ => True
/-- **Dropped names stay gone.** In such a run, a name that `close` dropped and a nonce that `forget_nonce` struck are not held again
after any later calls, unless the digest clashes as above. No round answers on a name that is not held, and no take passes on a nonce
that is not live (`Witness.silent`, `Witness.no_take`). The lane may come back under another label (`Witness.lane_back`). -/
def Gone : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p k (y : HolderKey P) (count : U64) (before after : List Call) (c : Call),
  let s : Signer P := ⟨y, [], [], count.val⟩
  let calls := before ++ c :: after
  Plays X O → IsPublic p P → IsHolderKey k y → (∀ d ∈ calls, d.Fits) → s.Room O calls →
  (do let x ← sign.Signer.resume k count; let u ← play p x before; let v ← play p u.1 (c :: after); ok (u.1, v.1)) ⦃ x x' =>
    Clashes O (s.inputs O calls) ∨ c.Gone x x' ⦄

/-- Calls of `hand_off` in turn: the sender after them, and for each message that it sent the groups that the request named. -/
def handOffs [Ext] (p : key.Public) : hand_off.Sender → List (Slice U8) → Result (hand_off.Sender × List (List Fq))
  | x, [] => ok (x, [])
  | x, b :: l => do
    let r ← x.hand_off p b
    let t ← handOffs p r.2 l
    ok (t.1, (match r.1 with | .Ok _ => [((readRequest (bytes b.val)).map (·.groups)).getD []] | .Err _ => []) ++ t.2)
/-- **Each group once.** On any bytes, each message of a sender names groups that were not marked, marks them, and shares none with
another message. The senders of two requests that keep the rules have more than `h` helpers in common. -/
def SendsOnce : Prop :=
  (∀ [X : Ext] (O : Oracles) (P : Setting) p x (s : Sender P) (l : List (Slice U8)),
    Plays X O → IsPublic p P → IsSender x s → (∀ b ∈ l, Small b.val) → handOffs p x l ⦃ x' sent =>
      [] ∉ sent ∧ sent.flatten.Nodup ∧ ∀ n ∈ sent.flatten, x.spent.val[n.val]? = some false ∧ x'.spent.val[n.val]? = some true ⦄) ∧
  ∀ (P : Setting) (r r' : Request), r.Rules P → r'.Rules P → P.h < (r.H' P ∩ r'.H' P).card
end Refine.GyreHelped
