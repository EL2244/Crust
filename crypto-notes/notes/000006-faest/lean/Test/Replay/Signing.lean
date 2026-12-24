import Test.Replay.Transcript
import Test.Replay.Memo
import Test.Potluck.Common
import Rep3.Spec.Callers
import Rep3.Spec.Layouts
import Shamir.Spec.RealGame
import Potluck.Spec.UnmodifiedDirect
import Potluck.Spec.StaticStatement
/-!
Key generation, presigning and the two signing rounds of the Rust code, as `tf-cli/examples/replay_signing.rs` prints them, against
* the programs of the box (`Programs.lean` in `Rep3/Spec` and `Shamir/Spec`), which is a party here,
* the parties of the end-to-end games (`RealGame.lean` there), for three parties behind the callers of `Callers.lean`,
* the oracles of the games with an ideal box (`StaticGame.lean`, `Protocol.lean` and `UnmodifiedDirect.lean` in `Potluck/Spec`), and the coordinator of `Sanity.lean`.

The section "Encodings" contains everything that translates between the
two sides.
usage: replay-signing FILE…
-/
namespace Test.Replay.Signing
open Faest List
open Faest.Prog hiding pure bind
open Group (Sid Coins)
open Rep3 (withHash)
open Shamir.E2E (Session wordPart treePart)
variable {α : Type} {G : Group}

partial def drive {S : Sig} (answer : (q : S.Q) → IO (S.R q)) (p : Prog S α) : IO α :=
  match p with
  | .pure a => pure a
  | .unif .. => throw (.userError "a coin")
  | .query q k => do drive answer (k (← answer q))

/-! ## Encodings -/

def join (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty
def part (b : ByteArray) (start n : Nat) : ByteArray := b.extract start (start + n)
def numbers (b : ByteArray) : Array Nat := (Array.range (b.size / 16)).map fun i => natOfBytes (part b (16 * i) 16)
def element {n : Nat} (b : Array Nat) (i : Nat) : GF n := ⟨.ofNat n (b.getD i 0)⟩
def encode {n : Nat} (l : List (GF n)) : ByteArray := join (l.map fun x => bytesOfNat x.val.toNat 16)
partial def number (b : ByteArray) : Nat :=
  if b.size ≤ 64 then natOfBytes b else let h := b.size / 2; number (part b 0 h) ||| number (part b h b.size) <<< (8 * h)
def vector {n : Nat} (b : ByteArray) : BitVec n := .ofNat n (number b)
def bitmap (l : List Nat) : ByteArray := bytesOfNat (l.map (2 ^ ·)).sum 4
def commas (s : String) : List String := if s == "" then [] else s.splitOn ","

/-- SHAKE256 of a domain and of fields, each after its length. -/
def tagged (n : Nat) (domain : String) (fields : List ByteArray) : ByteArray :=
  shake 136 (join ((domain.toUTF8 :: fields).map fun f => bytesOfNat f.size 8 ++ f)) n

/-- The code names a session by a hash. `nonce` holds the hash input other than the batch and the index. -/
def sidBytes (sid : Sid G) : ByteArray :=
  let size := ((sid.name.drop 3).takeWhile id).length
  let rest := sid.name.drop (4 + size)
  let index := (rest.takeWhile id).length
  let nonce := packBits (rest.drop (index + 1))
  let batch := tagged 32 "threshold-faest session" ["presign".toUTF8, part nonce 0 32, part nonce 32 4, bitmap (sid.signers.map (·.val)),
    bytesOfNat size 4, ⟨#[0, (sid.name.headD false).toUInt8]⟩, part nonce 36 4, part nonce 40 32, part nonce 72 16, part nonce 88 nonce.size]
  tagged 32 "threshold-faest sid" [batch, bytesOfNat index 4]

/-- The code's ticket has no entries for parties that do not sign; these take the rows after the tree. -/
def coinsOf (signers : List G.Party) (row : Nat → G.K) : Coins G :=
  let entries := range 7 ++ signers.flatMap fun i => [7 + i.val, 7 + G.n + i.val, 7 + G.n + G.n + i.val]
  { δ := .ofFn (row ·), β := row 9, pad := .ofFn fun j => row (10 + entries.length + j)
    s := .ofFn fun e => row (10 + if e.val ∈ entries then entries.idxOf e.val else entries.length + 2 * G.C.P.L + e) }

def wordOf (signers : List G.Party) (row : Nat → G.K) : G.Word :=
  let entries := range 7 ++ signers.map (7 + ·.val)
  .ofFn fun e => row (if e.val ∈ entries then entries.idxOf e.val else entries.length + e)

def expansions : NonScalar := table (emptyFor fun _ : Nat => (#[] : Array Nat)) "expansions"

def prf (G : Group) : Static.Prf G where
  coins κ x :=
    let input := join [bytesOfNat κ.toNat 32, bytesOfNat x.1.toNat 32, sidBytes x.2.1, ⟨#[x.2.2.val.toUInt8]⟩]
    let rows := lookup expansions (fun _ => numbers (join ((range ((17 + 6 * G.n + 2 * G.C.P.L) / 8 + 2)).map fun j =>
      tagged 128 "tfaest seed PRF" [bytesOfNat j 4 ++ input]))) (natOfBytes input)
    coinsOf x.2.1.signers (element rows)
  mask key x := wordOf x.2.1.sid.signers <| element <| numbers <| tagged (16 * (14 + 2 * G.n)) "tfaest pair PRF"
    [bytesOfNat key.toNat 32, bytesOfNat x.1.toNat 32, ⟨#[x.2.2.1.val.toUInt8, x.2.2.2.val.toUInt8]⟩, sidBytes x.2.1.sid,
     bitmap ((G.members x.2.1.Q).map (·.val)), bytesOfNat x.2.1.mu.toNat 32]

def answered : Option (List G.K) → ByteArray | some l => ⟨#[0]⟩ ++ encode l | none => ⟨#[1]⟩
def replied : G.Reply → ByteArray
  | .pads _ l => ⟨#[0]⟩ ++ encode l | .refused => ⟨#[1]⟩ | .badMac => ⟨#[2]⟩ | .noCounter => ⟨#[3]⟩

/-- Cut into pieces of these lengths, until nothing is left. -/
def cut (b : ByteArray) (sizes : List Nat) : List ByteArray :=
  ((sizes.zip (sizes.scanl (· + ·) 0)).filter (·.2 < b.size)).map fun (n, start) => part b start n

/-- From `rows` pairs of pieces to all the first pieces and all the second ones, and back. -/
def unzipped (rows m n : Nat) (b : ByteArray) : List ByteArray :=
  [join ((range rows).map fun r => part b ((m + n) * r) m), join ((range rows).map fun r => part b ((m + n) * r + m) n)]
def zipped (rows : Nat) (a b : ByteArray) : ByteArray :=
  join ((range rows).map fun r => part a (a.size / rows * r) (a.size / rows) ++ part b (b.size / rows * r) (b.size / rows))

section
variable (b : Shamir.Batch G)

/-- The code opens one matrix for each field. It lists the masked tickets of all signers before their masked trees. -/
def openedMessages (opened : Bits) : List ByteArray :=
  let P := G.C.P
  let rows := b.receivers.length
  let pieces := cut (packBits opened) ([16 * b.size, 16] ++
    (replicate b.size [P.L * P.ncom / 8, (P.tau - 1) * P.ell / 8, 10 * P.nmult / 8, P.ell / 8]).flatten ++
    replicate b.size 128 ++ [112 * b.size] ++ replicate b.size (16 * rows * b.width))
  pieces.take (3 + 5 * b.size) ++ (pieces.drop (3 + 5 * b.size)).flatMap (unzipped rows (16 * (b.width - b.treeWidth)) (16 * b.treeWidth))

def openedBits (messages : List ByteArray) : Bits :=
  let shares := messages.drop (3 + 5 * b.size)
  unpackBits (join (messages.take (3 + 5 * b.size) ++
    (range (shares.length / 2)).map fun j => zipped b.receivers.length shares[2 * j]! shares[2 * j + 1]!))

/-- The stored public part has the sum of the commitments of each vector, and lacks the hash of `V`. -/
def presignature (sid : Sid G) (p : G.C.Pub) (tickets trees : ByteArray) : ByteArray :=
  let signers := bitmap (b.signers.map (·.val))
  join [sidBytes sid, signers, packBits (toBits p.ivpre ++ bitsL (p.coms.map (·.foldl (· ^^^ ·) 0)) ++ bitsL p.c.toList ++
    bitsL p.cmult.toList ++ toBits p.d ++ bitsK p.ut.toList ++ toBits p.ch2), signers, ⟨#[G.t.toUInt8, 0, b.compact.toUInt8]⟩, tickets, trees]

/-- A signer inputs one matrix for each session, and then its weighted key shares if they count. -/
def inputMessages (weighted : ByteArray) : List ByteArray := cut weighted (replicate b.size (16 * (10 + b.width)) ++ [48])
end

/-- A flag takes a byte. -/
def keyMessages (opened given : Bits) : List ByteArray :=
  let flags := (opened.takeWhile id).length + 1
  (opened.take flags).map (⟨#[·.toUInt8]⟩) ++ cut (packBits (opened.drop flags)) [16, 16] ++ cut (packBits given) [48]
def keyBits (messages : List ByteArray) : Bits × Bits :=
  ((messages.filter (·.size ≤ 16)).flatMap fun m => if m.size = 1 then [m[0]! == 1] else unpackBits m,
   (messages.filter (·.size = 48)).flatMap unpackBits)

/-- The variant of the scheme, the name of the sharing and the pair keys have no counterpart in key generation, and are copied from `file`. -/
def keyFile (G : Group) (file : ByteArray) (i : Nat) (helpers : Nat) (h : Rep3.E2E.Holding G.C) : ByteArray :=
  let body := join [part file 0 1, packBits ((toBits G.C.vid).drop 8 ++ toBits h.1.x ++ toBits h.1.y), part file 34 32,
    ⟨#[G.n.toUInt8, i.toUInt8, G.t.toUInt8, helpers.toUInt8]⟩, encode h.2.toList, part file 118 (32 * G.n)]
  body ++ tagged 32 "threshold-faest key file" [body]

/-! ## A run -/

inductive Ask where
  | round1 (j : Nat) (Q : List Nat) (msg : Bits)
  | round2 (j : Nat) (msg : Bits) (ticket : Array Nat)

structure Case extends Run where
  C : Ctx
  (n t helpers size : Nat)
  signers : List Nat
  compact : Bool
  corrupt : List Nat

namespace Case
variable (R : Case)

def H : Query → R.C.Ans := shakeOf R.C
def origin : String := (R.get? ["origin"]).get!.head!
def honest : List Nat := (range R.n).filter (· ∉ R.corrupt)
def file (i : Nat) : ByteArray := R.bytes ["file", toString i]
def coins (job : String) : Array Nat := numbers (R.bytes ["coins", job])
def told (job : String) (i : Nat) : List ByteArray := (R.messages (toString i) job).toList
def heard (job : String) (i : Nat) : List ByteArray := (R.messages job (toString i)).toList
def pairKey {m : Nat} (i j : Nat) : BitVec m := vector (part (R.file i) (118 + 32 * j) 32)
def seed {m : Nat} (i j : Nat) : Option (BitVec m) := (R.get? ["record", toString i, toString j]).map fun l => vector (part (unhex l[0]!) 7 32)
def passed : Bool := (R.output s!"{R.honest[0]!}.pre").isSome

def asks (i : Nat) : List Ask := (R.all ["ask", toString i]).map fun
  | ["round1", j, Q, msg] => .round1 j.toNat! ((commas Q).map (·.toNat!)) (unpackBits (unhex msg))
  | l => .round2 l[1]!.toNat! (unpackBits (unhex l[2]!)) (numbers (unhex l[3]!))

def nonce (pk : PK R.C.P) : Bits :=
  let group := tagged 32 "threshold-faest group" [packBits (toBits (withHash R.H (R.C.label pk))), part (R.file 0) 34 32,
    ⟨#[R.n.toUInt8, R.t.toUInt8, R.helpers.toUInt8]⟩]
  unpackBits (join [group, bitmap (range R.n), bytesOfNat (R.nat ["price"]) 4, R.bytes ["channels", "pre"], R.bytes ["sources"],
    R.bytes ["nonces", "pre"]])

abbrev group (records : Bool) : Group := ⟨R.C, R.n - 1 + 1, R.t, R.t - 1, records⟩
def party (i : Nat) : Fin (R.n - 1 + 1) := Fin.ofNat _ i

/-- The code always uses the options O1 and O2, and the first `t` signers input their key shares. -/
def batch (records : Bool) : Shamir.Batch (R.group records) :=
  ⟨R.signers.map R.party, .ofFn fun p => R.party R.signers[p.val]!, R.size, true, R.compact, true⟩

/-- The callers' rule. The quorum that the code allots to a session is taken from the run. -/
def approves {G : Group} (sid : Nat → Sid G) (s : Sid G) (Q : G.Quorum) : Bool :=
  match ((range R.size).find? (sid · = s)).bind fun j => R.get? ["rule", toString j] with
  | some ["Allot", q] => Q = .ofFn fun i => toString i.val ∈ commas q
  | some ["Overlap", _] => s.signers.length + G.t ≤ 2 * (G.members Q).length
  | _ => true

/-- The coins of the programs are `ω`, and for each session the root, `iv_pre` and `p`. -/
def omega : Nat := (R.coins "pre")[9 * R.size]!
def sessionCoins (j : Nat) : List Nat :=
  let c := R.coins "pre"
  [c[8 * R.size + j]!, c[j]!] ++ (range 7).map fun e => c[R.size + 7 * j + e]!
def programCoins {m : Nat} (step : Nat) : BitVec m :=
  .ofNat m ((range R.size).foldl (init := R.omega) fun x j =>
    (R.sessionCoins j).zipIdx.foldl (init := x) fun x (c, e) => x ||| c <<< (128 * (1 + step * j + e)))

/-- The key share that party `i` put in. -/
def unweighted {G : Group} (first : List G.Party) (i : G.Party) : G.Triple :=
  .ofFn fun c => (G.weight first i).inverse * element (numbers ((R.told "pre" i).getD R.size .empty)) c

end Case

abbrev Check := ExceptT String (StateT Count IO)

def count (e : Except String Count) : Check Unit := do let c ← e; modify (·.add c)
def same (link : String) (spec code : List ByteArray) : Check Unit := count (sameMessages link spec.toArray code.toArray)

/-- A refusal is a message of one byte. -/
def sameReplies (link : String) (spec code : List ByteArray) : Check Unit := do
  same link spec code
  count (pure { stops := spec.countP (·.size = 1) })

/-! ## The key -/

/-- The coefficients of the polynomial through the first `t` of these shares. -/
def coefficients (G : Group) (share : G.Party → G.K) : List G.K :=
  let some' := (finRange G.n).take G.t
  some'.foldl (init := []) fun sum i =>
    let others := some'.filter (· ≠ i)
    let scale := others.foldl (fun x j => x * (G.point i + G.point j).inverse) (share i)
    addCoeffs sum (others.foldl (fun p j => addCoeffs (p.map (G.point j * ·)) (0 :: p)) [scale])

structure Key (G : Group) where
  k : G.C.Key
  pk : PK G.C.P
  share : G.Party → G.Triple

/-- The value of the key check when the old holders hand over what the new ones put into the box. -/
def handedOver (R : Case) : Check (Option R.C.K × R.C.K) := do
  let old := (R.get? ["old"]).get!.map (·.toNat!)
  let G : Group := ⟨R.C, old[1]! - 1 + 1, old[0]!, old[0]! - 1, false⟩
  let offers := (R.all ["offer"]).map fun l =>
    (l[0]!.toNat!, (Fin.ofNat _ l[1]!.toNat! : G.Party), (Vector.ofFn (element (numbers (part (unhex l[2]!) 70 48)) ·) : G.Triple))
  let offers := (offers.mergeSort fun a b => a.2.1 ≤ b.2.1).take G.t
  let first : Vector G.Party G.t := .ofFn fun p => (offers.map (·.2.1)).getD p 0
  let sum : G.Triple := (range R.n).foldl (fun x i => G.plus x (.ofFn (element (numbers (R.told "key" i)[0]!) ·))) default
  let honest := offers.filter (·.1 ∉ R.corrupt)
  let corrupt := (offers.filter (·.1 ∈ R.corrupt)).map (·.2.1)
  let rest := honest.foldl (fun x o => G.plus x (o.2.2.map (G.weight first.toList o.2.1 * ·))) sum
  let share (i : G.Party) : G.Triple := ((offers.map (·.2)).lookup i).getD default
  let E : Static.Setup G := ⟨corrupt, fun _ => [], fun _ => [], fun _ => .table G⟩
  let shares := .replicate _ (rest.map ((G.weight first.toList (corrupt.headD 0)).inverse * ·))
  let r ← exec R.H (fun _ => (R.coins "key")[0]!) (Static.withPrf (prf G) (Static.oracles E 0 ⟨0, 0⟩ 0 share (.check first shares) {}))
  if corrupt.isEmpty ∧ rest ≠ default then throw "the inputs do not add up to the old key"
  pure (r.1, sum[0])

/-- Import and resharing have no program in Lean. The box must open the key check and the one-way function, and then `deal`. -/
def sharedKey (R : Case) (G : Group) (C : G.C = R.C := by rfl) : Check (Option (Key G)) := do
  let H := shakeOf G.C
  let pk : PK G.C.P := ⟨vector (part (R.bytes ["public"]) 0 16), vector (part (R.bytes ["public"]) 16 16)⟩
  let owner (k : G.C.Key) (coins : List Nat) : IO (Key G) := do pure ⟨k, pk, ← exec H (coins.getD · 0) (G.deal ⟨k⟩)⟩
  let flagAndImage (k : G.C.Key) : List ByteArray := [⟨#[(k.getLsbD 0 && k.getLsbD 1).toUInt8]⟩, packBits (toBits (G.C.owf pk.x k))]
  let (opened, key) ← match R.origin with
    | "dealt" => do
      let poly (c : Nat) := coefficients G fun i => element (numbers (part (R.file i) 70 48)) c
      let coins := (poly 1).take 1 ++ (range' 1 (G.t - 1)).flatMap fun d => (range 3).map fun c => (poly c).getD d 0
      pure ([], some (← owner (vector (R.bytes ["secret"])) (coins.map (·.val.toNat))))
    | "imported" => do
      let i := R.nat ["owner"]
      if i ∈ R.honest then same s!"{i} to the box" [R.bytes ["secret"]] (R.told "key" i)
      let k : G.C.Key := vector (R.told "key" i)[0]!
      pure (flagAndImage k, ← if G.C.validKey pk k then some <$> owner k (R.coins "key").toList else pure none)
    | _ => do
      let (v, k) ← handedOver R
      let k : G.C.Key := C ▸ k.val
      if v ≠ some 0 then pure ([encode v.toList], none) else
      pure (encode v.toList :: flagAndImage k, ← if G.C.validKey pk k then some <$> owner k ((R.coins "key").toList.drop 1) else pure none)
  for i in finRange G.n do
    if i.val ∈ R.corrupt then continue
    let share := key.map fun key => if i.val < R.n - R.helpers then key.share i else default
    if R.origin != "dealt" then
      same s!"the box to {i}" (opened ++ (share.filter fun _ => i.val < R.n - R.helpers).toList.map (encode ·.toList)) (R.heard "key" i)
    count (sameEnd s!"{i}, key" (share.map fun share => [keyFile G (R.file i) i R.helpers (pk, share)]) (R.output s!"{i}.key"))
  pure key

/-- The candidates, `x`, `ξ` and the coefficients, in the order in which the code draws them. -/
def keyCoins (R : Case) : List Nat × Nat × Nat × List Nat :=
  let c := (R.coins "key").toList
  let tries := c.length - 2 - 3 * (R.t - 1)
  (c.take tries, c[tries]!, c[tries + 1]!, c.drop (tries + 2))

def packed {m : Nat} (l : List Nat) : BitVec m := .ofNat m (l.foldr (fun c x => c ||| x <<< 128) 0)

/-! ## The end-to-end games -/

/-- What both games compare for an honest party, given what it put into the box, its key and its answers. -/
def realEnd (R : Case) (i : Nat) (holding : Option (Rep3.E2E.Holding R.C)) (input : ByteArray) (replies code : List ByteArray) :
    Check Unit := do
  let some (pk, share) := holding | throw s!"{i} holds no key"
  let b := R.batch false
  if R.origin == "generated" then
    count (sameEnd s!"{i}, key" (some [keyFile (R.group false) (R.file i) i R.helpers (pk, share)]) (R.output s!"{i}.key"))
  -- After a failed key check the code keeps no seed, and only the key shares can be compared.
  let known := if R.passed then 0 else R.size
  same s!"{i} to the box" ((inputMessages b input).drop known) ((R.told "pre" i).drop known)
  let messages := R.heard "pre" i
  let opened := openedBits b messages
  let stored := (range R.size).mapM fun j => (Rep3.E2E.readPub R.C R.H pk R.size opened j).map fun p =>
    presignature b (Session.sid ⟨b, R.nonce pk, j⟩) p messages[3 + 5 * R.size + 2 * j]! messages[4 + 5 * R.size + 2 * j]!
  count (sameEnd s!"{i}, presigning" stored (R.output s!"{i}.pre"))
  sameReplies s!"{i} to the coordinator" replies code

open Rep3 Rep3.E2E in
def three (R : Case) (owner : Option (Owner R.C)) : Check Unit := do
  let C := R.C
  let p (i : Nat) : Party := Fin.ofNat 3 i
  let b : Batch := ⟨((range 3).find? (· ∉ R.signers)).map p, R.size, true, true, R.compact⟩
  let D : Scenario := ⟨C, R.H, prf _, (·.name), fun _ => [], fun _ => 0, owner.isSome, 40, if R.helpers = 1 then some 2 else none,
    fun _ _ => Sanity.leaky, R.corrupt.head?.map p, R.size⟩
  let pk : PK C.P := ⟨vector (part (R.file 0) 2 16), vector (part (R.file 0) 18 16)⟩
  if owner.isNone then
    let (tries, x, ξ, slopes) := keyCoins R
    let o := (D.program .keyGen pk).run (fun _ => 0) (packed (ξ :: slopes ++ x :: tries))
    for i in R.honest do same s!"the box to {i}" (keyMessages o.opened (o.given (p i))) (R.heard "key" i)
  let inputs := (range 3).map fun i => number (join (R.told "pre" i))
  let o := (weightedProgram C R.H pk b).run (fun i => .ofNat _ inputs[i.val]!) (R.programCoins (9 + b.width C))
  for i in R.honest do same s!"the box to {i}" (openedMessages (R.batch false) o.opened) (R.heard "pre" i)
  let nonce := R.nonce pk
  for i in R.honest do
    let input ← IO.mkRef []
    let output : Job → Result | .keyGen => keyBits (R.heard "key" i) | _ => (openedBits (R.batch false) (R.heard "pre" i), [])
    let (key, pre) := (output .keyGen, output (.presign b nonce))
    let answer : (q : Need C) → IO ((Needs C).R q)
      | .key (name, [_]) => pure ((((range R.size).find? fun j => (Session.sid ⟨b, nonce, j⟩ C).name == name).bind (R.seed i)).getD 0)
      | .key (_, l) => pure (R.pairKey i (l.filter (· ≠ p i)).head!)
      | .box m => do
        if let .join _ _ x := m.action then input.set x
        pure ⟨fun _ _ => [], fun j => if j = p i then .output (if m.job = .keyGen then key else pre) else .waiting⟩
    let calls : Prog (Api C) (List ByteArray) := do
      let _ ← ask (S := Api C) (.join .keyGen (p i) [])
      let _ ← ask (S := Api C) (.join (.presign b nonce) (p i) [])
      mapList (fun
        | .round1 j Q msg => answered (G := trio C) <$>
          ask (S := Api C) (.round1 ⟨b, nonce, j⟩ (p i) (.ofFn (·.val ∈ Q)) msg (R.pairKey i (R.corrupt.headD 0)))
        | .round2 j msg x => replied <$> ask (S := Api C) (.round2 ⟨b, nonce, j⟩ (p i) msg (.ofFn (element x ·)) (element x 7))) (R.asks i)
    let ((replies, _), s) ← drive answer ((calls.simulate (callers D (R.approves fun j => Session.sid ⟨b, nonce, j⟩ C) false (owner.map (·.pk))) []).simulate (D.parties owner) {})
    realEnd R i (D.holding owner s (p i)) (packBits ((weightedLayout C b).put (p i) (← input.get))) replies (R.told "coordinator" i)

open Shamir Shamir.E2E in
def many (R : Case) (owner : Option (Owner (R.group false))) : Check Unit := do
  let G := R.group false
  let (p, b) := (R.party, R.batch false)
  let D : Scenario := ⟨G, 0, R.H, prf _, (·.name), (fun _ => []), fun _ => 0, owner.isSome, 40, R.t - 1, [], fun _ => 0, fun _ => (0, 0),
    fun _ _ _ _ _ _ => .stop, R.corrupt.map p, R.size⟩
  let pk : PK R.C.P := ⟨vector (part (R.file 0) 2 16), vector (part (R.file 0) 18 16)⟩
  if owner.isNone then
    let (tries, x, ξ, slopes) := keyCoins R
    let o := (D.program .keyGen pk).run (fun _ => 0) (packed (ξ :: x :: slopes ++ tries))
    for i in R.honest do same s!"the box to {i}" (keyMessages o.opened (((o.given 0).drop (384 * i)).take 384)) (R.heard "key" i)
  -- The program takes all inputs as one string, in which each signer starts with its key shares, unweighted.
  let block (i : G.Party) := encode (if i ∈ b.first.toList then R.unweighted b.first.toList i else default).toList ++ join ((R.told "pre" i).take R.size)
  let inputs := [number (join (b.signers.map block))]
  let o := (presignProgram R.H pk b).run (fun i => .ofNat _ (inputs.getD i 0)) (R.programCoins (9 + (R.t - 1) * b.width))
  for i in R.honest do same s!"the box to {i}" (openedMessages b o.opened) (R.heard "pre" i)
  let nonce := R.nonce pk
  for i in R.honest do
    let input ← IO.mkRef []
    let key := keyBits (R.heard "key" i)
    let key : Rep3.Output := ⟨key.1, fun _ => replicate (384 * i) false ++ key.2⟩
    let pre : Rep3.Output := ⟨openedBits b (R.heard "pre" i), fun _ => []⟩
    let answer : (q : Need G) → IO ((Needs G).R q)
      | .key (name, [_]) => pure ((((range R.size).find? fun j => (Session.sid ⟨b, nonce, j⟩).name == name).bind (R.seed i)).getD 0)
      | .key (_, l) => pure (R.pairKey i ((l.filter (· ≠ p i)).headD 0))
      | .box m => do
        if let .join _ _ x := m.action then input.set (x 0)
        pure ⟨fun _ _ => [], fun j => if j = p i then .output (if m.job = .keyGen then key else pre) else .waiting⟩
    -- These signers have no callers, so the requests that a rule or a record refuses are left to the other games.
    let asked := (R.asks i).zip (R.told "coordinator" i)
    let asked := asked.zipIdx.filter fun (a, n) => match a.1 with
      | .round1 j Q msg => R.approves (fun j => Session.sid ⟨b, nonce, j⟩) (Session.sid ⟨b, nonce, j⟩) (.ofFn (·.val ∈ Q)) && !(asked.take n).any fun | (.round1 j' _ msg', y) => j = j' ∧ msg ≠ msg' ∧ y.size > 1 | _ => false
      | _ => true
    let calls : Prog (Api G) (List ByteArray) := do
      let _ ← ask (S := Api G) (.join .keyGen (p i) [])
      let _ ← ask (S := Api G) (.join (.presign b nonce) (p i) [])
      mapList (fun
        | .round1 j Q msg => answered (G := G) <$> ask (S := Api G) (.round1 ⟨b, nonce, j⟩ (p i) (.ofFn (·.val ∈ Q)) msg (R.pairKey i ·))
        | .round2 j msg x => replied <$> ask (S := Api G) (.round2 ⟨b, nonce, j⟩ (p i) msg (.ofFn (element x ·)) (element x 7)))
        (asked.map (·.1.1))
    let (replies, s) ← drive answer (calls.simulate (D.parties owner) {})
    let x := part (packBits (← input.get)) (16 * b.blockAt (p i)) (16 * b.inputAt b.size)
    let weighted : List G.K := (range 3).map fun c => G.weight b.first.toList (p i) * element (numbers (part x 0 48)) c
    realEnd R i (D.holding owner s (p i)) (part x 48 x.size ++ if p i ∈ b.first.toList then encode weighted else .empty) replies (asked.map (·.1.2))

/-! ## The games with an ideal box -/

/-- The code opens the normal form of each sharing. -/
def normalBlob (b : Shamir.Batch G) (sid : Sid G) (x : G.Blob) : G.Blob :=
  let normal {m : Nat} (l : List (Vector G.K m)) := b.signers.map (Static.normalise G (.ofFn b.head) (Checks.entry sid l))
  ⟨x.pub, normal x.s, normal x.k⟩

def stored (b : Shamir.Batch G) (sid : Sid G) (x : G.Blob) : ByteArray :=
  presignature b sid x.pub (encode ((x.s.drop (G.t - 1)).flatMap (Shamir.E2E.ticketPart b))) (encode ((x.k.drop (G.t - 1)).flatMap (treePart b)))

/-- The tickets and the signature, from the answers of honest and corrupt signers. -/
def coordinator (R : Case) (pk : PK R.C.P) (sessions : List (Sid (R.group true) × (R.group true).Blob × R.C.Presig)) : Check Unit := do
  let G := R.group true
  let b := R.batch true
  let mut (tickets, signatures, a) : List ByteArray × List ByteArray × Vector G.K 7 := ([], [], default)
  for l in R.all ["combine"] do
    let some (sid, x, pre) := sessions[l[1]!.toNat!]? | throw "no session"
    let msg := unpackBits (unhex l[2]!)
    let mu := withHash R.H (R.C.digest pk msg)
    let senders := (commas l[3]!).map fun i => R.party i.toNat!
    let shares := (commas l[4]!).map fun y => numbers (unhex y)
    if l[0]! == "tickets" then
      let w := Checks.combine1 G sid x mu senders (shares.map fun y => some (wordOf b.signers (element y)))
      a := .ofFn (w ·)
      tickets := tickets ++ [⟨#[0]⟩ ++ encode (b.signers.flatMap fun i => a.toList ++ [w (7 + i.val)])]
    else
      let some (ch3, ctr) := withHash R.H (R.C.challenge x.pub.ch2 a mu) | throw "no counter"
      let pads : List (List G.K) := shares.map fun y => (range y.size).map (element y)
      let single := (withHash R.H (R.C.finish pre mu)).map (·.toBits)
      -- No definition decodes the compact form. What the answers add up to must be the release of the tree itself.
      let σ := if !b.compact then some (R.C.assemble x.pub a mu ch3 ctr (Checks.combine2 G sid x ch3 senders (pads.map (.pads (ch3, ctr))))).toBits else
        let sum := (senders.zip pads).foldl (init := []) fun sum (i, y) =>
          addCoeffs sum ((addCoeffs y (b.code.release ch3 (Checks.entry sid x.k i))).map (G.weight senders i * ·))
        if sum = b.code.release ch3 (b.code.encode (G.nodesOf pre)) then single else none
      let σ := σ.filter fun σ => withHash R.H (R.C.verifyBits' pk msg σ)
      if σ.isSome ∧ σ ≠ single then throw "the signature is not that of the single signer"
      signatures := signatures ++ [σ.elim ⟨#[4]⟩ (⟨#[0]⟩ ++ packBits ·)]
  same "tickets" tickets (R.messages "coordinator" "tickets").toList
  sameReplies "signatures" signatures (R.messages "coordinator" "signature").toList

/-- The inputs of corrupt signers. -/
def corruptCoins (R : Case) (j : Nat) : Vector (Coins (R.group true)) (R.group true).n :=
  .ofFn fun i => coinsOf (R.batch true).signers (element (if i.val ∈ R.corrupt then numbers ((R.told "pre" i).getD j .empty) else #[]))

/-- The requests to all honest parties, in the order of the run. -/
def Case.allAsks (R : Case) : List (Nat × Ask) :=
  ((R.all ["ask"]).map (·[0]!.toNat!)).zipIdx.filterMap fun (i, n) =>
    (R.asks i)[(((R.all ["ask"]).take n).filter (·[0]!.toNat! = i)).length]?.map (i, ·)

def byParty (R : Case) (game : String) (replies : List (Nat × ByteArray)) : Check Unit := do
  for i in R.honest do sameReplies s!"{game}, {i} to the coordinator" ((replies.filter (·.1 = i)).map (·.2)) (R.told "coordinator" i)

open Static in
def static (R : Case) (key : Key (R.group true)) : Check Unit := do
  let G := R.group true
  let (p, b) := (R.party, R.batch true)
  let sid (j : Nat) : Sid G := Session.sid ⟨b, R.nonce key.pk, j⟩
  let lbl := withHash R.H (R.C.label key.pk)
  let E : Setup G := ⟨R.corrupt.map p, (·.name), fun _ => [], fun _ => b.code⟩
  let ring : Keyring G := R.honest.flatMap fun i => (range R.size).filterMap (fun j => (R.seed i j).map (((sid j).name, [p i]), ·)) ++
    (range R.n).map fun j => (([], [p i, p j]), R.pairKey i j)
  let call (tape : Nat → Nat) (q : Call G) (s : State G) : IO ((Api G).R q × State G) := do
    pure (← exec R.H tape (((callers (R.approves sid) q).simulate (oracles E key.k key.pk lbl key.share) s).simulate (realPrf (prf G)) ring)).1
  let (v, s₀) ← call (fun _ => R.omega) (.check b.first (b.first.map (R.unweighted b.first.toList))) {}
  let opened := R.heard "pre" R.honest[0]!
  same "static, key check" [encode v.toList] [opened[1]!]
  let mut (s, blobs, masked, ivs) := (s₀, [], [], [])
  for j in range R.size do
    let c := R.sessionCoins j
    let before := 2 + (G.t - 1) * (7 + 3 * G.n + (2 * R.C.P.L - 2))
    let tape (n : Nat) := if v ≠ some 0 then c[1]! else if n < 2 then c[n]! else if n < before then seeded j n else c[n - before + 2]!
    let (o, s') ← call tape (.presign 0 (sid j) (corruptCoins R j)) s
    s := s'
    match o with
    | .ok x a => blobs := blobs ++ [normalBlob b (sid j) x]; masked := masked ++ a.toList; ivs := ivs ++ toBits x.pub.ivpre
    | .aborted iv => ivs := ivs ++ toBits iv
    | .refused => throw "static: refused"
  same "static, opened" (packBits ivs :: if masked.isEmpty then [] else [encode masked]) (opened[0]! :: opened[2 + 5 * R.size]?.toList)
  for i in R.honest do
    count (sameEnd s!"static, {i}" (if blobs.isEmpty then none else some (blobs.zipIdx.map fun (x, j) => stored b (sid j) x)) (R.output s!"{i}.pre"))
  let mut replies := []
  for (i, a) in R.allAsks do
    match a with
    | .round1 j Q msg =>
      let r : G.Request := ⟨sid j, .ofFn (·.val ∈ Q), withHash R.H (R.C.digest key.pk msg)⟩
      let known := (R.corrupt.filter (· ∈ Q)).foldl (fun w c => G.plus w ((prf G).mask (R.pairKey i c) (lbl, r, G.pair (p i) (p c)))) default
      let (y, s') ← call id (.round1 r.sid (p i) r.Q msg known) s
      s := s'
      replies := replies ++ [(i, answered (G := G) (Option.map (wordPart b) y))]
    | .round2 j msg x => replies := replies ++ [(i, replied (← call id (.round2 (sid j) (p i) msg (.ofFn (element x ·)) (element x 7)) s).1)]
  byParty R "static" replies
  coordinator R key.pk (blobs.zipIdx.filterMap fun (x, j) => (s.sessions.lookup (sid j)).map fun e => (sid j, x, e.1))

/-- This game has no compact form, and repeats the key check in each session. Its tables start with the values of the PRF. -/
def adaptive (R : Case) (key : Key (R.group true)) : Check Unit := do
  let G := R.group true
  let (p, b) := (R.party, R.batch true)
  let sid (j : Nat) : Sid G := Session.sid ⟨b, R.nonce key.pk, j⟩
  let lbl := withHash R.H (R.C.label key.pk)
  let keys : G.PairKeys := .ofFn fun i => .ofFn fun j => R.pairKey i j
  let table : G.Table := R.honest.flatMap fun i => (range R.size).filterMap fun j =>
    (R.seed i j).map fun κ => ((sid j, p i, κ), (prf G).coins κ (lbl, sid j, p i))
  let call (tape : Nat → Nat) (q : G.Call) (s : G.State) := exec R.H tape ((G.callers (R.approves sid) q).simulate (G.oracles key.k key.pk key.share keys) s)
  let mut (s, out) : G.State × List ByteArray := ({ corrupt := R.corrupt.map p, table }, [])
  for j in range R.size do
    let tape := (range R.n).map (fun i => ((R.seed (m := 256) i j).getD 0).toNat) ++ R.omega :: (R.sessionCoins j).take 2
    -- Without the seeds, the expansions take dice before the key check.
    let tape (n : Nat) := if R.passed then tape.getD n (seeded j n) else R.omega
    let (o, s') ← call tape (.presign (sid j) (b.first.map (R.unweighted b.first.toList)) (corruptCoins R j)) s
    s := s'
    match o with
    | .ok x => out := out ++ [stored b (sid j) (normalBlob b (sid j) x)]
    | .badKey v => same "adaptive, key check" [encode [v]] [(R.heard "pre" R.honest[0]!)[1]!]
    | .refused => throw "adaptive: refused"
  for i in R.honest do count (sameEnd s!"adaptive, {i}" (if out.isEmpty then none else some out) (R.output s!"{i}.pre"))
  let mut replies := []
  for (i, a) in R.allAsks do
    match a with
    | .round1 j Q msg =>
      let r : G.Request := ⟨sid j, .ofFn (·.val ∈ Q), withHash R.H (R.C.digest key.pk msg)⟩
      let masks : G.MaskTable := Q.map fun c =>
        let ij := G.pair (p i) (p c); ((r, ij, G.pairKey keys (p i) (p c)), (prf G).mask (G.pairKey keys (p i) (p c)) (lbl, r, ij))
      let (y, s') ← call id (.round1 r.sid (p i) r.Q msg) { s with maskTable := masks }
      s := s'
      replies := replies ++ [(i, answered (G := G) (Option.map (wordPart b) y))]
    | .round2 j msg x => replies := replies ++ [(i, replied (← call id (.round2 (sid j) (p i) msg (.ofFn (element x ·)) (element x 7)) s).1)]
  byParty R "adaptive" replies

/-- Direct signing under a key of v3, where the batch is empty. The coins are `iv_pre`, the root and `ω`. -/
def direct (R : Case) (key : Key (R.group true)) : Check Unit := do
  let G := R.group true
  let first := (R.batch true).first
  let c := R.coins "pre"
  let tape := if R.passed then [c[2]!, c[1]! + c[0]! <<< 128] else [c.getD 2 0, c.getD 0 0]
  let (o, _) ← exec R.H (tape.getD · 0) (Unmodified.oracles (R.corrupt.map R.party) key.k key.pk key.share
    (.run first (first.map fun i => unpackBits (R.bytes ["message", toString i])) (first.map (R.unweighted first.toList))) {})
  let (opened, σ) : List ByteArray × Option (Signature R.C.P) := match o with
    | .refused => ([], none)
    | .badKey iv v => ([packBits (toBits iv), encode [v]], none)
    | .ok ((p, a), σ) => (([toBits p.ivpre, replicate 128 false, bitsL p.coms.flatten, bitsL p.c.toList, bitsL p.cmult.toList, toBits p.d,
        Rep3.voleHashBits p, bitsK a.toList] ++ σ.toList.map fun σ =>
        bitsL (σ.nodes.toList.take (R.C.revealed (σ.ch3.setWidth _)).length)).map packBits, σ)
  for i in R.honest do
    let p := R.party i
    let input := if p ∈ first.toList ∧ !opened.isEmpty then [encode ((key.share p).toList.map (G.weight first.toList p * ·))] else []
    same s!"{i} to the box" input (R.told "pre" i)
    same s!"the box to {i}" opened (R.heard "pre" i)
    count (sameEnd s!"{i}, direct signing" (σ.map fun σ => [packBits σ.toBits]) (R.output s!"{i}.pre"))

def replay (R : Case) : Check Unit := do
  let key : Option (Key (R.group true)) ← if R.origin != "generated" then sharedKey R _ else do
    let (tries, x, ξ, slopes) := keyCoins R
    let k : R.C.Key := .ofNat _ tries.getLast!
    pure (some ⟨k, ⟨.ofNat _ x, R.C.owf (.ofNat _ x) k⟩, ← exec R.H ((ξ :: slopes).getD · 0) ((R.group true).deal ⟨k⟩)⟩)
  let some key := key | return
  if R.size = 0 then return ← direct R key
  let owner := if R.origin == "generated" then none else some key
  if R.get? ["backend"] == some ["rep3"] then three R (owner.map fun o => ⟨o.k, o.pk, fun i => o.share (R.party i)⟩)
  else many R (owner.map fun o => ⟨o.k, o.pk, o.share⟩)
  static R key
  if !R.compact then adaptive R key

end Test.Replay.Signing
open Test.Replay Test.Replay.Signing

def main (paths : List String) : IO UInt32 := Test.Replay.main (paths := paths) fun r => do
  let some set := [("128s", Faest.ParamSet.f128s), ("128f", .f128f), ("EM-128s", .em128s), ("EM-128f", .em128f)].lookup (r.get? ["set"]).get![0]!
    | throw (.userError "set")
  let group := (r.get? ["group"]).get!.map (·.toNat!)
  let R : Case := { r with
    C := Test.ctx set, n := group[1]!, t := group[0]!, helpers := group[2]!, size := r.nat ["batch"], compact := r.nat ["compact"] = 1
    signers := (commas (r.get? ["signers"]).get![0]!).map (·.toNat!), corrupt := (r.all ["corrupt"]).flatten.map (·.toNat!) }
  let (e, c) ← (replay R).run.run {}
  pure (e.map fun _ => c)
