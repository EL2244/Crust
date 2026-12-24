import Replay
import RimeKem
import Rust.Glaze.Funs
import Refine.Mldsa.Abs
/-! GlazeRun FILE [NAME]: plays one file of glaze_record.rs on the translated crate glaze. The file holds the calls of one
signer, or those of the coordinator. The group is built by the translated code. The prover is answered from the file,
under a digest of its arguments. FIPS 204's Verify in Lean must accept the
signature. -/
open Aeneas Aeneas.Std glaze Replay
open glaze_proof.field (Fp)

def numbers (w : Nat) (b : ByteArray) : List Nat :=
  (List.range (b.size / w)).map fun i => (List.range w).foldr (fun k x => 256 * x + b[w * i + k]!.toNat) 0
def arrayOf {α} (n : Usize) (d : α) (l : List α) : Std.Array α n := if h : l.length = n.val then .from l h else .repeat n d
def groups {α} (n : Nat) (l : List α) : List (List α) := l.toChunks n
def i64 (x : Nat) : I64 := ⟨BitVec.ofNat 64 x⟩
def polys (label : String) : Play (List (Std.Array I64 256#usize)) := do
  return (groups 256 ((numbers 8 (← input label)).map i64)).map (arrayOf _ 0#i64)
def wide (label : String) : Play (Std.Array I128 256#usize) := do
  return arrayOf _ 0#i128 ((numbers 16 (← input label)).map fun x => ⟨BitVec.ofNat 128 x⟩)
def cut (w : Nat) (b : ByteArray) : List ByteArray := (List.range (b.size / w)).map fun i => b.extract (w * i) (w * i + w)
partial def strings (b : ByteArray) (i : Nat := 0) : List (Slice U8) :=
  if i < b.size then
    let n := (numbers 4 (b.extract i (i + 4))).headD 0
    slice (b.extract (i + 4) (i + 4 + n)) :: strings b (i + 4 + n)
  else []
def little (w : Nat) (l : List Int) : ByteArray :=
  l.foldl (fun b x => (List.range w).foldl (fun b k => b.push ((x % 256 ^ w).toNat / 256 ^ k).toUInt8) b) .empty
def toField (b : ByteArray) : Result (List Fp) := (numbers 8 b).mapM fun x => glaze_proof.field.Fp.new (word x)
def ofField (l : List Fp) : Result ByteArray := do
  let x ← l.mapM glaze_proof.field.Fp.to_u64
  pure (little 8 (x.map fun v => Int.ofNat v.val))

/-! ## The prover's table -/
def before (x : glaze_proof.relation.Pre) : Result ByteArray := do
  let field ← ofField (x.e :: x.mu.val)
  pure (little 8 ((x.a.val ++ x.kappa.val).map (·.val) ++ [Int.ofNat x.index.val, Int.ofNat x.index_top.val]) ++ field)
def statement (s : glaze_proof.relation.Statement) : Result ByteArray := do
  let small := s.challenge.val.map (·.val) ++ s.rotation.val.map (·.val)
  let rest := (s.low.val ++ s.high.val).map (·.val) ++ [s.attempt.val] ++ s.shifts.val.map (·.val) ++ [s.b_scaled.val, s.multiplier.val]
  let field ← ofField (s.link_challenge.val ++ [s.sent] ++ s.links.val ++ [s.half_b2] ++ s.opened.val)
  pure (ofSlice s.party ++ ofSlice s.content ++ ofSlice s.block_context ++ ofArray s.block ++
    little 8 (small ++ rest.map Int.ofNat) ++ field)
/-- The recorded answer to these arguments. A call that Rust did not make panics. -/
def answer (table : List (String × String)) (arguments : List ByteArray) : Result ByteArray := do
  let d ← draw.Draw.new (Rust.toStr "record/asked") (sliceOf (arguments.map slice))
  let (k, _) ← draw.Draw.key d
  match table.lookup (hex (ofArray k)) with
  | some v => pure (unhex v)
  | none => .fail .panic
def outside (table : List (String × String)) : Ext where
  proof_block_commit _ c s k := do
    let v ← answer table [ofSlice c, ofArray s, little 8 (k.val.map (·.val))]
    pure (.Ok (array _ v))
  proof_leaf _ c s x := do
    let x ← before x
    let v ← answer table [ofSlice c, ofArray s, x]
    let v ← toField v
    pure (.Ok (vecOf v))
  proof_prove _ st x r b s := do
    let st ← statement st
    let x ← before x
    let v ← answer table [st, x, little 4 [r.val], ofArray b, ofArray s]
    pure (.Ok (vec v))

/-! ## The plays -/
/-- The list with this row, and with the first parties as its one set. -/
def listOf (row : params.Row) : Play list.List := do
  given "list" (← call (list.List.new row (sliceOf [row.number]) (sliceOf [⟨BitVec.ofNat 32 (2 ^ row.signers.val - 1)⟩])))
def group : Play session.Group := do
  let [format, w1, w2, dev1, dev2, b, level, t, n, signers, chain, bits, each, block, number, dev0, bar] :=
    numbers 8 (← input "row") | throw "no row"
  let row : params.Row := ⟨if format = 1 then .MlDsa87 else .MlDsa65, usize t, usize n, usize signers,
    arrayOf _ 0#i64 [i64 w1, i64 w2], i64 dev1, i64 dev2, i64 b, i64 level, usize chain, ⟨BitVec.ofNat 32 bits⟩, usize each,
    ⟨BitVec.ofNat 8 number⟩, i64 dev0, i64 bar⟩
  let [lambda, hash, salt, lp, rho, queries, eta] := numbers 1 (← input "level") | throw "no level"
  let proof : glaze_proof.params.Params := ⟨⟨BitVec.ofNat 32 lambda⟩, usize hash, usize salt, 16#usize, usize lp, usize rho,
    16#usize, 4#usize, 13#u32, usize queries, usize eta, 12#u32, 3#usize⟩
  let derived ← call (params.derive row)
  let p ← call (fips.Public.from_parts row.format (array _ (← input "rho")) (sliceOf (← polys "t1")) (sliceOf (← polys "t0")))
  expect "pk" (ofVec p.pk)
  let g : session.Group := ⟨row, derived, p, ← call (steer.Table.new p row.dev2 derived.cell), ← call (nonce.Samplers.new derived),
    proof, usize block, none, none⟩
  expect "group" (ofArray (← call (session.group_digest g)))
  if number = 0 then return g
  let file := slice (← input "file")
  let kept : centred.Passed := ⟨row.number, ← call (centred.digest p.rho file), arrayOf _ 0#u8 []⟩
  let x ← must "install" (centred.install p (← listOf row) row.number file (some kept))
  expect "name" (ofArray x.«name»)
  return { g with steering := x.table, «name» := some x.«name» }

def told : core.result.Result ByteArray session.Abort → ByteArray
  | .Ok v => ⟨#[0]⟩ ++ v
  | .Err .Malformed => ⟨#[1]⟩
  | .Err .Coordinator => ⟨#[2]⟩
  | .Err (.Party j) => ⟨#[3, j.val.toUInt8]⟩
  | .Err .Nobody => ⟨#[4]⟩
  | .Err .Key => ⟨#[5]⟩
def step [Ext] (s : session.Signer) (kind : Nat) (m more : ByteArray) : Result (ByteArray × session.Signer) :=
  let (msg, seed) := (slice m, array 32#usize more)
  let reply (x : Result (core.result.Result (alloc.vec.Vec U8) session.Abort × session.Signer)) := do
    let (r, s) ← x
    pure (told (match r with | .Ok v => .Ok (ofVec v) | .Err e => .Err e), s)
  let done (x : Result (core.result.Result Unit session.Abort × session.Signer)) := do
    let (r, s) ← x
    pure (told (match r with | .Ok _ => .Ok .empty | .Err e => .Err e), s)
  match kind with
  | 1 => reply (s.pool_start msg seed)
  | 2 => reply (s.pool_echo msg)
  | 3 => reply (s.pool_toss msg)
  | 4 => reply (s.pool_link msg)
  | 5 => reply (s.pool_check msg seed)
  | 6 => reply (s.pool_settle msg)
  | 7 => done (s.pool_ready msg)
  | 8 => reply (s.commit msg seed)
  | 9 => reply (s.reveal msg (slice more))
  | 10 => reply (s.score msg seed)
  | 11 => reply (s.prove msg)
  | 12 => reply (s.answer msg)
  | _ => done (s.retire (usize m[0]!.toNat))

partial def signer (g : session.Group) : Play Unit := do
  let all := (← get).lines
  let values (l : String) := (all.filter (·.1 = l)).map (·.2)
  let [id, scale, restScale, a, b, c, d, m0, bound, l, e, f] := numbers 8 (← input "numbers") | throw "no key"
  let share ← polys "share"
  let rest : key.Rest := ⟨vecOf (← polys "rest"), i64 restScale⟩
  let [kappa] ← polys "kappa" | throw "no kappa"
  let _ := outside ((values "asked").zip (values "answer"))
  let tested : key.Tested := ⟨rest, kappa, ← wide "inverse", ← wide "phi", arrayOf _ (0#i64, 0#i64) [(i64 a, i64 b), (i64 c, i64 d)],
    (i64 e, i64 f), g.row.number, (i64 m0, i64 bound), usize l⟩
  let list ← if g.row.number.val = 0 then pure none else some <$> listOf g.row
  let set := vecOf ((List.range g.row.signers.val).map usize)
  let title ← call (session.group_digest g)
  let k : session.Key := ⟨usize id, vecOf share, i64 scale, tested, vecOf ((cut 32 (← input "pairs")).map (array _)), set, title,
    list⟩
  let formed ← must "test" (key.test g.row g.derived rest)
  unless formed.inverse.val = tested.inverse.val ∧ formed.phi.val = tested.phi.val do throw "shape differs"
  let (_, gamma) ← must "design" (key.design g.row g.derived rest)
  expect "gamma" (little 16 (gamma.val.map (·.val)))
  let pool := array 32#usize (← input "pool")
  let [chain, far] := numbers 8 (← input "far") | throw "no far"
  let three (x : List Fp) := arrayOf 3#usize 0#u64 (x.take 3)
  let shares := (groups 23 (← call (toField (← input "coins")))).map fun x =>
    (⟨x.headD 0#u64, arrayOf _ 0#u64 ((x.drop 1).take 4), three (x.drop 5), arrayOf _ (three []) ((groups 3 (x.drop 8)).map three)⟩ :
      session.Coin)
  let coins ← call (session.Coins.new pool set (usize id) title (usize chain) (word far) g.«name» (vecOf shares))
  let mut s ← call (session.Signer.new ⟨g⟩ k)
  repeat
    let kind := (← input "kind")[0]!.toNat
    if kind = 255 then break
    if kind = 0 then s ← call (s.take_coins coins); continue
    let start ← IO.monoMsNow
    let (r, s') ← call (step s kind (← input "request") (← input "more"))
    IO.eprintln s!"party {id} call {kind} gives {r[0]!} in {(← IO.monoMsNow) - start} ms"
    expect "result" r
    s := s'

def plain (b : ByteArray) : Common.Bytes := b.toList.map fun x => .ofNat 256 x.toNat
/-- The streams of the test's own Keccak, which is faster than the specification's and is compared with it at some places. -/
def stream (f : RimeKem.Bytes → Nat → RimeKem.Bytes) (y : Common.Bytes) (i : Nat) : Fin 256 :=
  .ofNat 256 (f (y.toArray.map (·.val.toUInt8)) (i + 1))[i]!.toNat
def xof : Fips204.Xof := ⟨stream RimeKem.shake256, stream RimeKem.shake128⟩
def agrees (y : Common.Bytes) : Bool :=
  [0, 135, 136, 167, 168, 400].all fun i => xof.H y i = Fips204.real.H y i ∧ xof.G y i = Fips204.real.G y i

def coordinator (g : session.Group) : Play Unit := do
  let pool := array 32#usize (← input "pool")
  let set := sliceOf ((List.range g.row.signers.val).map usize)
  let links ← call (session.sum_links (usize (3 * g.per_block.val)) (sliceOf (strings (← input "shares"))))
  expect "links" (ofVec (← given "sum_links" links))
  for b in [0:3] do
    let sums ← given "sum_cells" (← call (session.sum_cells g (sliceOf (strings (← input "padded")))))
    expect "sums" (ofVec sums)
    let pads := sliceOf ((cut 32 (← input "pads")).map (array 32#usize))
    let cells ← given "open_sums" (← call (session.open_sums g pool set (usize b) sums.deref pads))
    expect "cells" (little 8 (cells.val.flatMap fun x => x.val.flatMap fun r => r.val.map fun v => Int.ofNat v.val))
    let message ← input "message"
    let mu ← call (fips.mu g.public (slice message))
    let own ← given "the cells" cells.val[b % g.per_block.val]?
    let pick ← given "steer" (← call (steer.steer g.steering mu own.deref g.row.signers))
    expect "pick" (little 8 (([pick.offset.1.val, pick.offset.2.val] ++ pick.w1.val.flatMap fun r => r.val.map (·.val)).map Int.ofNat ++
      pick.c.val.map (·.val)) ++ ofArray pick.c_tilde)
    unless ← call (session.in_window g (sliceOf (← call (toField (← input "sent"))))) do throw "outside the window"
    if b = 0 then
      let σ := ofVec (← given "combine" (← call (session.combine g pick (sliceOf (strings (← input "responses"))))))
      expect "signature" σ
      let P := match g.row.format with | .MlDsa65 => Fips204.ml65 | .MlDsa87 => Fips204.ml87
      let verdict (m : ByteArray) := Fips204.verify P xof Refine.Mldsa.used (plain (ofVec g.public.pk)) (plain m) (plain σ) []
      unless agrees ((plain σ).take 300) ∧ verdict message = some (some true) ∧ verdict (message.push 0) = some (some false) do
        throw "Verify refuses"
      IO.eprintln "Verify accepts"

def main : List String → IO UInt32 := play do
  let g ← group
  if (← get).lines.any (·.1 = "numbers") then signer g else coordinator g
