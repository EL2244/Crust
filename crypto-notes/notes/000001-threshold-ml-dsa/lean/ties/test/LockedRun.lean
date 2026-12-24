import Replay
import Rust.ChainLocked.Funs
import Rust.ChainLockedHash.Funs
import Rust.ChainHash.Funs
import Rust.NilasHash.Funs
import Rust.RangeKeysHash.Funs
import Rust.FreshetScore.Funs
import Rust.Std.Extra.TimeMore
/-! One calm view of chain-locked on the translation, from what locked_record.rs wrote. A block records the card and a later one
retires it. Three validators make their rows and shares, one node tests and holds the votes, and its notarization of form 1 and
finalization of form 2 must be those of the crate. The signatures in the votes are read from the record. -/
open Aeneas Aeneas.Std Replay chain_locked

def no {α} : Result α := .fail .panic
@[reducible] def outside : Ext where
  toChain := ⟨chain_hash.hash.committee, chain_hash.hash.header, chain_hash.ext.verify, chain_hash.hash.data⟩
  toFreshet := {
    hash_coefficients := fun _ _ _ => no, hash_digest := fun _ _ => no, hash_multipliers := fun _ => no
    hash_salt := fun _ _ _ _ => no, hash_tag := fun _ _ _ _ _ _ => no, hash_check := fun _ _ _ _ => no
    hash_pad := fun _ _ _ _ _ => no
    ext_keygen := nilas_hash.ext.keygen, ext_sign := nilas_hash.ext.sign, ext_verify := nilas_hash.ext.verify
    ext_verify_stock := nilas_hash.ext.verify_stock
    hash_h := nilas_hash.hash.h, hash_matrix := nilas_hash.hash.matrix, hash_g := nilas_hash.hash.g
    hash_g_mod_q := nilas_hash.hash.g_mod_q, hash_g_values := range_keys_hash.hash.g_values, ext_open := .ok
    ext_valid_key := fun _ => no, ext_kem_key := fun _ => no, ext_decapsulate := fun _ _ => no, ext_encapsulate := fun _ _ => no
    ext_public_key := fun _ => no, ext_seal := fun _ _ => no, ext_unseal := fun _ _ => no, ext_key_fits := fun _ => no
    steer_row_score := freshet_score.steer.row_score }
  ext_frame _ _ := no
  ext_shape _ _ := no
  prepare_wire_digest := chain_locked_hash.prepare.wire.digest
attribute [local instance] outside

abbrev Term := chain_core.committee.Committee × Std.Array U8 48#usize
def verify (t : Term) (m : Usize) (body σ : Slice U8) : Result Bool :=
  match t.1.members.val[m.val]? with
  | some k => chain_core.vote.message t.2 m body >>= fun x => chain_core.ext.verify k.key.to_slice x.deref σ
  | none => .ok false
def keys : ext.Keys Term where
  verify := verify
  sign _ _ := .ok none
  list _ l :=
    let c : List (Nat × Slice U8) := (l.val.zipIdx.filterMap fun x => x.1.map (x.2, ·)).take 3
    if c.length < 3 then .ok none else chain_core.list.encode_head (usize 4) (sliceOf (c.map (usize ·.1))) >>= fun head =>
      .ok (head.map fun head : alloc.vec.Vec U8 => sliceOf (head.val ++ c.flatMap (·.2.val)))
def checks : ext.Checks Term where
  quorum t body l := chain_core.list.check t.1 t.2 body (usize 3) l
  count t body c l := chain_core.list.check t.1 t.2 body c l
  each t who bodies l := (who.val.zip bodies.val).zipIdx.allM fun x : (Usize × alloc.vec.Vec U8) × Nat =>
    chain_core.list.signature (usize 4) l (usize x.2) >>= verify t x.1.1 x.1.2.deref
abbrev Node := notes.Notes × List ByteArray
def host : ext.Host Node where
  put e m := .ok (e.1, ofSlice m :: e.2)
  fault _ := no
  opened e v := (·, e) <$> notes.Notes.impl.opened e.1 v
  «open» e v k := (·, e.2) <$> notes.Notes.open e.1 v k
  settle e v := (·, e.2) <$> (core.time.Duration.from_secs (word 0) >>= notes.Notes.settle e.1 v)
def holds (what : String) (b : Bool) : Play Unit := if b then pure () else throw what

def view : Play Unit := do
  let t : Term := (← given "committee" (← call (chain_core.committee.Committee.decode (slice (← input "committee")))),
    array _ (← input "domain"))
  let table ← input "table"
  let board ← given "card" (← call ((← call record.Board.empty).apply t.1 t.2 (word 6) (slice (⟨#[1]⟩ ++ (← input "record")))))
  expect "running" (ofSlice board.next)
  let board ← given "calls" (← call (record.Board.apply ⟨board.next, false, slice .empty⟩ t.1 t.2 (word 7)
    (slice (⟨#[2]⟩ ++ (← input "calls")))))
  holds "retired" board.retired
  let client ← given "client" (← call (client.Keys.new t.1 t.2 (word 7) (slice (← input "card"))))
  let (s, card) ← given "recorded" (← call (record.recorded (usize 4) t.2 (word 7) board.running))
  let T ← must "table" (freshet.table.Table.decode s (slice table))
  let head := slice (← input "head")
  let mut own : List freshet.holding.Holding := []
  for i in [0:3] do
    let x ← call (session.Session.new s card (some ⟨T⟩) (some (usize i, ⟨vec (← input "holding")⟩)))
    own := own ++ [(← given "holding" x.holding).val]
  let x ← call (session.Session.new s card (some ⟨T⟩) none)
  let C ← given "scope" (← call (held.Scope.new ⟨x⟩ t.2 (word 7) ⟨.repeat _ (byte 3)⟩ true))
  let p : chain_core.vote.Proposal := ⟨word 7, word 3, word 2, vecOf (.replicate 48 (byte 5))⟩
  let M := (← call (C.message p)).deref
  let mut state ← call (held.State.new (usize 4))
  let mut node : Node := (← call notes.Notes.new, [])
  for k in [false, true] do
    let body := (← call (chain_core.vote.body (if k then .Finalize p else .Notarize p))).deref
    let mut votes : List (Usize × held.Held) := []
    let mut next : List freshet.holding.Holding := []
    for (h, i) in own.zipIdx do
      let known ← call (node.1.opened_on p.view M)
      let (made, h) ← call (if k then x.share h T (usize i) p.view M known else session.row h T (usize i) true p.view M)
      let made ← given "made" (← unwrap "made" made)
      let vote ← call (forms.Vote.trimmed (slice (← input "vote")))
      let tested ← given "test" (← call (judge.Scope.test keys C t k M (usize i) body vote))
      holds "own vote" (match tested with | .Row _ y | .Share y => y.val == made.val | _ => false)
      (votes, next) := (votes ++ [(usize i, tested)], next ++ [h])
    own := next
    let (bad, y, e) ← call (held.Scope.hold keys host C state t node p head k (sliceOf votes))
    (state, node) := (y, e)
    let sent := (e.2.headD .empty).extract (1 + head.val.length) 100000
    expect "certificate" sent
    let c : forms.Certificate := if k then .Signed (slice (sent.extract 1 3358)) else
      .Salted (slice (sent.extract 1 9931)) (slice (sent.extract 9931 9983))
    holds "accepted" (bad.val.isEmpty && (← call (judge.Scope.accepts checks C t k M body c)).1)
    if k then holds "client" (← call (client.carded.verify M (slice (sent.extract 1 3358))))

def main := play view
