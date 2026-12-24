import MqomFunctions
import Selection.Spec.Composition
import Test.Replay.Transcript
/-!
The box, the callers, the signers and the honest coordinator of `Selection/Spec`, on transcripts of the crate `mqom-threshold`
(`examples/replay_signing.rs`). README.md lists the differences that the encodings below absorb.
usage: replay-signing FILE...
-/
open Faest (Bits Prog toBits)
open Faest.Prog (ask)
open Selection Selection.Mqom Selection.Protocol Test Test.Replay

/-! ## The functions that the paper leaves open -/

def join (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty
def write (l : List K) : ByteArray := join (l.map (bytes ·.val))
def piece (b : ByteArray) (start size : Nat) : ByteArray := b.extract start (start + size)

def tagged (domain : String) (fields : List ByteArray) (n : Nat) : ByteArray :=
  shake256 (join ((domain.toUTF8 :: fields).map fun f => bytesOfNat f.size 8 ++ f)) n

def label {P : Params} (pk : PK P) : ByteArray :=
  tagged "tmqom key" [(if P matches .fast then "gf16-fast-ct" else "gf16-short-ct").toUTF8, packBits pk.bits] 32

instance {P : Params} : DecidableEq (PK P) := fun a b =>
  decidable_of_iff (a.seed = b.seed ∧ a.y = b.y) (by cases a; cases b; simp)

abbrev group (P : Params) (n t : Nat) (corrupt : List (Fin n)) : Protocol where
  S := scheme P
  n := n
  t := t
  point i := ⟨.ofNat _ (i.val + 1)⟩
  corrupt := corrupt
  keyBits := 256
  mu m := do pure (toBits (← hash .hash3 m))
  digest pk m := do
    let y := tagged "tmqom message" [label pk, bytes (← hash .hash3 m)] 32
    pure #v[blockAt y 0, blockAt y 16]

abbrev box : Box := ⟨5, 128⟩

variable {P : Params} {n t : Nat} {c : List (Fin n)}
local notation "G" => group P n t c

/-! ## Encodings -/

def bitmap (l : List (Fin n)) : ByteArray := bytesOfNat (l.map (2 ^ ·.val)).sum 4

/-- Only signers have entries. -/
def bySigner (sid : Sid G) (width : Nat) (x : Nat → K) : List K :=
  (List.range 4).map x ++ sid.signers.flatMap fun (i : Fin n) => (List.range width).map fun j => x (4 + n * j + i)

/-- The entries of other holders come from `rest`. -/
def ofSigners (sid : Sid G) (width : Nat) (b : ByteArray) (rest : Nat → K) (j : Nat) : K :=
  if j < 4 then blockAt b (16 * j) else
  ((sid.signers.map (·.val)).idxOf? ((j - 4) % n)).elim (rest j) fun s => blockAt b (16 * (4 + width * s + (j - 4) / n))

def writeWord (sid : Sid G) (x : (G).Word) := write (bySigner sid 1 (x.getD · 0))
def writeTicket (sid : Sid G) (x : (G).Ticket) := write (bySigner sid 3 (x.getD · 0))
/-- The first block of the key comes last. -/
def writeTable (x : (G).S.Table) := write (x.toList.drop 1 ++ x.toList.take 1)

def writeCoins (sid : Sid G) (x : Coins G) := write (x.δ.toList ++ [x.β]) ++ writeTicket sid x.s ++ writeTable x.p

def readCoins (sid : Sid G) (b : ByteArray) (rest : Nat → K := fun _ => 0) : Coins G :=
  let table := 7 + 4 + 3 * sid.signers.length
  ⟨.ofFn fun j => ofSigners sid 3 (b.extract 112 (16 * table)) rest j, .ofFn fun j => blockAt b (16 * j), blockAt b 96,
    .ofFn fun j => blockAt b (16 * (table + if j.val = 0 then P.entries - 1 else j - 1))⟩

/-- The entries that the code lacks have a separate domain. -/
def prf : Prf G where
  coins key := fun (pk, sid, i) =>
    let rows := 11 + 3 * sid.signers.length + P.entries
    let input := join [bytes key, label pk, packBits sid.name, bytesOfNat i 1]
    let rest := tagged "other holders" [input] (16 * (4 + 3 * n))
    readCoins sid (join <| (List.range (rows / 8 + 1)).map fun j => tagged "tmqom seed PRF" [bytesOfNat j 4 ++ input] 128)
      fun j => blockAt rest (16 * j)
  mask key := fun (pk, sid, Q, Y) =>
    let input := [bytes key, label pk, packBits sid.name, join (sid.signers.map (bytesOfNat ·.val 1)), bitmap ((G).members Q), write Y.toList]
    let b := tagged "tmqom pair PRF" input (16 * (4 + sid.signers.length))
    let rest := tagged "other holders" input (16 * (4 + n))
    .ofFn fun j => ofSigners sid 1 b (fun j => blockAt rest (16 * j)) j

/-- The coefficients of the polynomial that is 1 at `x` and 0 at the other points. -/
def basis (points : List K) (x : K) : List K :=
  (points.filter (· != x)).foldl (init := [1]) fun f y =>
    (List.zipWith (· + ·) (0 :: f) (f.map (y * ·) ++ [0])).map (· * (x + y).inverse)

/-- Add the sharing of zero that cancels the first `t - 1` padded shares, and drop these. -/
def normal {m : Nat} (sid : Sid G) (l : List (Vector K m)) : List (Vector K m) :=
  let first := (sid.signers.zip l).take (t - 1)
  let points := 0 :: first.map ((G).point ·.1)
  ((sid.signers.zip l).drop (t - 1)).map fun (j, y) => first.foldl (init := y) fun y (i, x) =>
    let w := (basis points ((G).point i)).foldr (fun a acc => a + (G).point j * acc) 0
    plus y (x.map (w * ·))

/-- The state of SHAKE128 after this input. -/
def absorbed (domain : UInt8) (x : Bits) : ByteArray :=
  open Standards Fips202 in
  let m := toBits domain.toBitVec ++ x
  let rest := m.drop (m.length / 1344 * 1344)
  packBits (absorb (KECCAK_p 1600 24) 1344 (by decide) m ^^^ Vector.ofFn fun i : Fin 1600 => rest.getD i false).toList

def pairList (l : List (K × K)) : List K := l.flatMap fun x => [x.1, x.2]
/-- What a signer keeps of `pub`. -/
def hashStates (pub : Pub P) : ByteArray := absorbed 1 (link 0 pub []) ++ absorbed 2 (link 1 pub [])

/-- What the coordinator keeps. -/
def writeBlob (sid : Sid G) (b : Blob G) : ByteArray :=
  let sums := b.pub.coms.toList.map fun tree => ((tree.map (·.1)).sum, (tree.map (·.2)).sum)
  join ([packBits sid.name, bitmap sid.signers, bytesOfNat t 1,
    write (b.pub.salt :: pairList sums ++ b.pub.aux.toList ++ b.pub.alphas.toList.map (·.2)), hashStates b.pub] ++
    (normal sid b.s).map (writeTicket sid) ++ (normal sid b.x).map writeTable)

/-- The quorum under the rule `allot`. -/
def allotted (sid : Sid G) : (G).Quorum :=
  let rank (i : Fin n) := natOfBytes ⟨(tagged "tmqom allotment" [packBits sid.name, bytesOfNat i 1] 16).data.reverse⟩
  let chosen := (sid.signers.mergeSort (rank · ≤ rank ·)).take t
  .ofFn (· ∈ chosen)

/-! ## The game, one call at a time -/

variable (P n t c) in
structure World where
  pk : PK P
  w : Vector K 2
  sh : Fin n → (G).Tagged
  pairKey : Fin n → Fin n → BitVec 256
  /-- the digest of the key and its sharing -/
  group : ByteArray
  records : (G).Records := []
  state : (G).BoxState := ([], {})
  keys : (G).Keyring
  sessions : List (Bits × Sid G × Duty G × Blob G × Vector (Coins G) n) := []
  wire : Std.HashMap (String × String) (Array ByteArray) := {}
  count : Count := {}

namespace World
variable (W : World P n t c)

def send (sender receiver : String) (m : ByteArray) : World P n t c :=
  { W with wire := W.wire.alter (sender, receiver) fun old => some ((old.getD #[]).push m) }

/-- Messages from `i` to all other members of the run `name`. -/
def tell (i : Fin n) (members : List (Fin n)) (name : String) (ms : List ByteArray) : World P n t c :=
  (members.filter (· ≠ i)).foldl (init := W) fun W j => ms.foldl (World.send · s!"{i}" s!"{j}@{name}") W

def answer (q : BoxCall G) (W : World P n t c) : Prog (G).S.All (((G).BoxApi box).R q × World P n t c) := do
  let rule (sid : Sid G) := (W.sessions.lookup sid.name).elim ⟨.log, false⟩ (·.2.1)
  let (((r, records), state), keys) ← (((G).boxCallers box rule W.pk q W.records).simulate (S := (G).BoxApi box)
    ((G).boxOracles box W.pk W.w W.sh) W.state).simulate (S := (G).PrfSig) ((G).realPrf prf) W.keys
  pure (r, { W with records, state, keys })

/-- A call of the two rounds, with its request and its answer as messages. -/
def serve (peer : String) : (q : Call G) → World P n t c → Prog (G).S.All ((G).Api.R q × World P n t c)
  | .round1 sid i Q msg known, W => do
    let (r, W) ← answer (.round1 sid i Q msg known) W
    pure (r, (W.send peer s!"{i}" (join [bytesOfNat 1 1, packBits sid.name, bitmap ((G).members Q), packBits msg])).send
      s!"{i}" peer (r.elim .empty (writeWord sid)))
  | .round2 sid i msg a m, W => do
    let (r, W) ← answer (.round2 sid i msg a m) W
    pure (r, (W.send peer s!"{i}" (join [bytesOfNat 2 1, packBits sid.name, write (a.toList ++ [m]), packBits msg])).send
      s!"{i}" peer (r.elim .empty write))
  | .fn q, W => .query q fun a => pure (a, W)
  | .sign _, W => pure (none, W)
  | .presign .., W => pure (none, W)

/-- The masks that `i` shares with corrupt members of `Q`. -/
def known (sid : Sid G) (Q : (G).Quorum) (msg : Bits) (i : Fin n) : (G).Word :=
  let Y := exec (S := O P) (others P) (fun _ => 0) ((G).digest W.pk msg)
  ((((G).members Q).filter (· ∈ c)).map fun j => (prf (P := P) (t := t) (c := c)).mask (W.pairKey i j) (W.pk, sid, Q, Y)).foldr plus zeros

end World

/-- Die number `j` shows `dice j` if that is given. -/
def play {α : Type} (p : Prog (G).S.All α) (dice : Nat → Option K := fun _ => none) : α :=
  exec (S := (scheme P).All) (functions P) (fun j => (dice j).elim (xof 9 (toBits (BitVec.ofNat 64 j)) 128).toNat (·.val.toNat)) p

def parties (n : Nat) (s : String) : List (Fin n) := (List.finRange n).filter (toString · ∈ s.splitOn ",")
def honest (c : List (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∉ c)
def coinsOf (r : Run) (name : String) : Array ByteArray := ((r.all ["coins", name]).map (unhex ·.head!)).toArray

/-- The first 32 bytes of message number `k` from `i` to `j` beside the box. -/
def coin (r : Run) (name : String) (k : Nat) (i j : Fin n) : ByteArray := piece ((r.messages s!"{i}" s!"{j}@{name}").getD k .empty) 0 32
/-- The nonce of `i`, as the next party got it. -/
def nonce (r : Run) (name : String) (i : Fin n) : ByteArray := coin r name 0 i ⟨(i + 1) % n, Nat.mod_lt _ i.pos⟩

def agreed (n : Nat) (r : Run) (name : String) (terms : List ByteArray) : ByteArray :=
  tagged "tmqom session" (terms ++ [r.bytes ["channel", name]] ++ ((r.get? ["sources"]).getD []).map unhex ++
    [join ((List.finRange n).map (nonce r name))]) 32

def generate (r : Run) : Except String (World P n t c) := do
  let everyone := List.finRange n
  let file (i : Fin n) := r.bytes ["key", s!"{i}"]
  let files := everyone.map file
  let points := (everyone.take t).map (G).point
  let dealt := r.get? ["dealt"]
  -- A dealer's ξ and coefficients are read off the first t shares.
  let coefficient (d e : Nat) : K := ((points.zip files).map fun (x, b) => (basis points x).getD d 0 * blockAt b (99 + 16 * e)).sum
  let (seed, secrets, others') := match dealt with
    | some [x] => (piece files.head! 0 32, unhex x ++ write [coefficient 0 2], write ((List.range (4 * (t - 1))).map fun j => coefficient (j / 4 + 1) (j % 4)))
    | _ => let d := coinsOf r "gen"; (d[0]!, d[1]!, d[2]!)
  let (pk, w) : PK P × Vector K 2 := exec (S := O P) (others P)
    (fun j => natOfBytes (if j < 2 then piece secrets (16 * j) 16 else seed)) gen
  let sh := play (P := P) (t := t) (c := c) ((G).deal box w) fun j => some (blockAt (secrets ++ others') (16 * (j + 2)))
  let sh := Vector.ofFn sh
  let pairKey (i j : Fin n) : BitVec 256 :=
    if dealt.isSome ∨ i = j then bitsAt 256 (file ((G).pair i j).1) (163 + 32 * ((G).pair i j).2.val)
    else bitsAt 256 (coin r "gen" 2 i j) ^^^ bitsAt 256 (coin r "gen" 2 j i)
  let table := Vector.ofFn fun i => Vector.ofFn (pairKey i)
  let keys := everyone.flatMap fun i => everyone.map fun j => (.pair (i, j), table[i][j])
  let name := if dealt.isSome then piece files.head! 64 32
    else agreed n r "gen" ["generate".toUTF8, " ".intercalate ((r.get? ["set"]).getD []) |>.toUTF8, bytesOfNat t 1]
  let group := tagged "tmqom group" [label pk, name, bytesOfNat n 1 ++ bytesOfNat t 1] 32
  let mut W : World P n t c := { pk, w, sh := (sh[·]), pairKey := (table[·][·]), keys, group }
  for i in everyone do
    if dealt.isNone then
      for m in [bytes pk.seed, (packBits pk.bits).extract 32 64, write sh[i].toList] do W := W.send "gen" s!"{i}" m
      for j in everyone.filter (· ≠ i) do W := W.tell i [j] "gen" [nonce r "gen" i, name, coin r "gen" 2 i j, group]
      W := W.send s!"{i}" "gen-order" ⟨.replicate (n + 2) 1⟩
    let kept := join ([packBits pk.bits, name, bytesOfNat n 1, bytesOfNat t 1, bytesOfNat i 1, write sh[i].toList] ++ table[i].toList.map bytes)
    let same ← sameEnd s!"{i}-key" (some [kept]) (some [piece (file i) 0 ((file i).size - 32)])
    W := { W with count := W.count.add same }
  return W

def presign (r : Run) (W : World P n t c) (name : String) (signers : List (Fin n)) (rule : String) (count : Nat)
    (price : ByteArray) (expected : String) : Except String (World P n t c) := do
  let everyone := List.finRange n
  let outputs (i : Fin n) := r.output s!"{i}-{name}"
  let first := signers.take t
  let given : Vector (G).Tagged n := .ofFn fun i => .ofFn fun e =>
    blockAt ((r.messages s!"{i}" s!"{name}-key").getD 0 .empty) (16 * e) * ((G).weight first i).inverse
  let coins := coinsOf r name
  let (v, W') := play (W.answer (.check first given)) fun _ => some (blockAt (coins.getD 2 .empty) 0)
  let mut W := W'
  let some v := v | do
    let (.refused, _) := play (W.answer (.presign (W.state.1.length - 1) ⟨[], signers⟩ (.replicate n (Sanity.noCoins G))))
      | throw "the check is refused and the session is not"
    unless expected = "refused" do throw s!"{name} is refused"
    for i in honest c do
      W := { W.send s!"{i}" s!"{name}-order" .empty with count := W.count.add (← sameEnd s!"{i}-{name}" none (outputs i)) }
    return W
  let #[salts, masks, _, roots] := coins | throw "coins"
  let number := bytesOfNat (["overlap", "allot", "external"].idxOf rule) 1
  let batch := agreed n r name ["presign".toUTF8, W.group, bitmap signers, number, bytesOfNat count 4, price]
  let mut opened : List K := []
  let mut made := []
  for k in List.range count do
    let sid : Sid G := ⟨unpackBits (tagged "tmqom sid" [batch, bytesOfNat k 4] 32), signers⟩
    let seed (i : Fin n) : BitVec 256 := bitsAt 256 (piece (((outputs i).getD []).getD (count + k) .empty) 5 32)
    let given : Vector (Coins G) n := .ofFn fun i =>
      if i ∈ signers then readCoins sid ((r.messages s!"{i}" name).getD k .empty) else Sanity.noCoins G
    let last := 1 + P.tau + (t - 1) * (4 + 3 * n + P.entries)
    let seeds := signers.map fun i => (.seed sid i, seed i)
    let (o, W') := play (World.answer (.presign (W.state.1.length - 1) sid given) { W with keys := seeds ++ W.keys }) fun j =>
      if j = 0 then some (blockAt salts (16 * k)) else if j ≤ P.tau then some (blockAt roots (16 * (P.tau * k + j - 1)))
      else if last ≤ j then some (blockAt masks (16 * (4 * k + j - last))) else none
    W := W'
    match o, W.state.2.sessions.lookup sid with
    | .ok b masked, some (_, coins) =>
      let duty : Duty G := if rule = "overlap" then ⟨.large, false⟩ else if rule = "allot" then ⟨.fixed (allotted sid), false⟩ else ⟨.log, true⟩
      -- In the two rounds a corrupt signer answers from its seed.
      W := { W with sessions := (sid.name, sid, duty, b, .ofFn fun i => (prf (P := P) (t := t) (c := c)).coins (seed i) (W.pk, sid, i)) :: W.sessions }
      opened := opened ++ [b.pub.salt]
      made := made ++ [(sid, b, masked, coins)]
    | .stopped salt, _ => opened := opened ++ [⟨salt⟩]
    | _, _ => throw "the session was refused"
  unless expected = (if made.isEmpty then "stops" else "passes") do throw s!"{name} does not end as expected"
  let later := if made.isEmpty then [] else [
    write (made.flatMap (fun m => m.2.1.pub.coms.toList.flatMap (pairList ·.toList)) ++ made.flatMap (·.2.1.pub.aux.toList)),
    write (made.flatMap (pairList ·.2.1.pub.alphas.toList) ++ made.flatMap (·.2.2.1.toList)),
    join (made.flatMap fun (sid, b, _) => (normal sid b.s).map (writeTicket sid) ++ (normal sid b.x).map writeTable)]
  let compared := if made.isEmpty then [] else
    [made.map fun m => packBits (m.2.1.pub.com₁.toList.flatMap toBits), made.map (hashStates ·.2.1.pub)].map
      fun l => tagged "tmqom comparison" [join l] 32
  let blobs := made.map fun (sid, b, _) => writeBlob sid b
  for i in everyone do
    for m in [write opened, write [v]] ++ later do W := W.send name s!"{i}" m
  for i in honest c do
    if i ∈ first then W := W.send s!"{i}" s!"{name}-key" (write ((W.sh i).toList.map ((G).weight first i * ·)))
    W := (W.tell i everyone name ([nonce r name i, batch] ++ compared)).send s!"{i}" s!"{name}-order"
      ⟨#[0] ++ .replicate (2 + later.length) 1⟩
    let mut kept := blobs
    if i ∈ signers then
      for (sid, b, _, coins) in made do
        W := W.send s!"{i}" name (writeCoins sid coins[i])
        kept := kept ++ [join [bitmap signers, number, bytes ((W.keys.lookup (.seed sid i)).getD 0), hashStates b.pub]]
    let same ← sameEnd s!"{i}-{name}" (if made.isEmpty then none else some kept) (outputs i)
    W := { W with count := W.count.add same }
  return W

def quorum (l : List (Fin n)) : Vector Bool n := .ofFn (· ∈ l)

/-- The honest coordinator, which gives out only a signature that verifies. -/
def coordinate (W : World P n t c) (peer name : String) (Q R : List (Fin n)) (msg : String) :
    Except String (ByteArray × World P n t c) := do
  let some (sid, _, b, given) := W.sessions.lookup (unpackBits (unhex name)) | throw "no such session"
  let (Q, msg) := (quorum Q, unpackBits (unhex msg))
  let (σ, W) := play ((Sanity.rounds G ⟨sid, Q, R, given, W.known sid Q msg⟩ msg msg W.pk b).simulate (World.serve peer) W)
  let valid := play (P := P) (t := t) (c := c) do (G).S.check W.pk (← (G).S.others ((G).mu msg)) σ
  return (if valid then σ.elim .empty serialize else .empty, W)

variable (P n t c) in
def replayIn (r : Run) : Except String Count := do
  let mut W : World P n t c ← generate r
  for step in r.all ["step"] do
    match step with
    | ["presign", name, signers, rule, count, price, expected] =>
      W ← presign r W name (parties n signers) rule count.toNat! (unhex price) expected
    | ["sign", sid, Q, R, msg, expected] =>
      let (σ, W') ← coordinate W "coordinator" sid (parties n Q) (parties n R) msg
      unless expected = (if σ.isEmpty then "fails" else "signs") do throw "signing does not end as expected"
      W := W'.send "coordinator" "world" σ
    | ["direct", name, sid, Q, msg] =>
      let (σ, W') ← coordinate W name sid (parties n Q) (parties n Q) msg
      W := W'
      for i in (parties n Q).filter (· ∉ c) do
        let answers := W.wire.getD (s!"{i}", name) #[]
        W := { W with wire := (W.wire.erase (s!"{i}", name)).erase (name, s!"{i}") }.tell i (parties n Q) name answers.toList
        W := { W with count := W.count.add (← sameEnd s!"{i}-{name}" (some [σ]) (r.output s!"{i}-{name}")) }
    | ["ask", peer, party] =>
      let [i] := parties n party | throw "party"
      let m := (r.messages peer party)[(W.wire.getD (peer, party) #[]).size]!
      let name := unpackBits (piece m 1 32)
      let sid : Sid G := (W.sessions.lookup name).elim ⟨name, []⟩ (·.1)
      if m[0]! = 1 then
        let (Q, msg) := (Vector.ofFn fun j => (natOfBytes (piece m 33 4)).testBit j.val, unpackBits (m.extract 37 m.size))
        W := (play (World.serve peer (.round1 sid i Q msg (W.known sid Q msg i)) W)).2
      else
        W := (play (World.serve peer (.round2 sid i (unpackBits (m.extract 113 m.size))
          (.ofFn fun j => blockAt m (33 + 16 * j)) (blockAt m 97)) W)).2
      if peer = "refused" ∧ ¬ (W.wire.getD (party, peer) #[]).all (·.isEmpty) then throw "a false request is answered"
    | _ => throw "step"
  let outside (a : String) := a = "forger" ∨ a = "refused" ∨ c.any (toString · = a)
  let mut total := W.count
  for (a, b) in (r.wire.keys ++ W.wire.keys).eraseDups do
    if ¬ outside a then
      let sent := W.wire.getD (a, b) #[]
      total := total.add (← sameMessages s!"{a} to {b}" sent (r.messages a b))
      total := total.add { stops := if b.endsWith "order" then 0 else (sent.filter (·.isEmpty)).size }
  return total

def main : List String → IO UInt32 := Test.Replay.main fun r => do
  let some [n, t] := r.get? ["group"] | throw (.userError "group")
  let P : Params := if r.get? ["set"] == some ["gf16-fast-ct"] then .fast else .short
  pure (replayIn P n.toNat! t.toNat! (parties _ ((r.get? ["corrupt"]).getD []).head!) r)
