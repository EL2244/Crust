import Refine.GraupelKeygen.Statement.Public
import Refine.GraupelKeygen.Statement.Runs
/-! # Rounds 23 to 32 at a party

Sections 5 to 7 of specs/graupel-keygen.md. A step takes the reply to one round, makes the tests of this round and gives the next
message. Rounds 24 and 26 hold sums of the uploaders' fields, which the party reads itself. The others go through the
channel of Refine.MoulinUnaided. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Common _root_.Moulin Refine.MoulinUnaided.Wire
open _root_.MoulinUnaided (group el)
open _root_.Graupel (ZQ)
open _root_.Graupel.Keygen.Checks (primeQ padded)
open Refine.Graupel (BoundsPass binary64)
open Refine.GraupelReshare (limbBytes)

/-- Why a run ends early: the code's own names. -/
abbrev Stop := graupel_keygen.error.Abort
def test (a : Stop) (p : Prop) : Except Stop Unit := if p then .ok () else .error a
def engine {α : Type} (x : Except Abort α) : Except Stop α := x.mapError .Engine

/-! ## The committee and the fields -/
structure Committee where (T order : ℕ) (keys : List Bytes)
namespace Committee
variable (U : Outside) (c : Committee)
def N : ℕ := c.keys.length
def hash : Bytes := U.committee c.T c.order c.keys
def Valid : Prop := 2 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 128 ∧ c.keys.Nodup ∧ ∀ k ∈ c.keys, U.valid k
/-- The point of place j follows from a stream that it shares with the uploader at place i, or it travels. -/
def Streamed (i j : ℕ) : Prop := j ≠ i ∧ (j + c.N - i) % c.N < c.T
def Travels (i j : ℕ) : Prop := j ≠ i ∧ ¬ c.Streamed i j
end Committee
def first (n : ℕ) : Parties := ⟨false, List.range' 1 n, 0⟩
/-- The fields that all parties send, and the forms of the field that the uploaders send. -/
def ofAll : ℕ → List Field
  | 23 => [.values (At.long + 12)] | 24 => [] | 26 => [.values 1024]
  | 28 => [.values 4364, echo "weights" [] .signers .signers]
  | 29 => [.values 12, plain .listed (formsQ 10) .signers .signers]
  | 30 => [echo "key-commit" [.bytes 81] .signers .signers] | 31 => [echo "key-open" [.bytes 64] .signers .signers]
  | 32 => [plain .handed [.bytes 32] .signers .signers] | _ => [.values 12]
def ofUploaders : ℕ → List Form
  | 24 => limbForms ++ [.mod q 1536] | 26 => upTo 55 fun b => ⟨512, width b, 0⟩ | _ => []
/-- The bytes of a dealt point: 15,420 values modulo Q. -/
abbrev pointBytes : ℕ := 323820

/-! ## Results -/
/-- What a party stores: the table, the group key, its number, share and keys, the tags, and the low part of t. -/
structure Stored where
  (table group : Bytes) (party : ℕ) (share : ℕ → ZQ) (pairKeys coinKey : Bytes) (order : ℕ) (committee handle sent expected t0 : Bytes)
inductive Move | send (y : Bytes) | listen | store (z : Stored)

/-- The channel, the coins, the committee, hk and the rows, the round whose reply is due and, outside rounds 24 and 26, what was sent in it, an
uploader's masks until round 26 has left and its errors, the public values, the returned forms, the table's hash, the sum
of the points dealt to this party, and the MAC check with the reply that lists the commitments. -/
structure Late where
  (ch : Chan) (coins : Coins) (com : Committee) (hk : Bytes) (rows : Kept) (round : ℕ) (waiting : Round)
  (masks : Option Lines) (errors : Lines) (pub : Public) (forms : List Fp) (hash : Bytes) (points : ℕ → ZQ)
  (check : Checking) (commits : Option Landed)

variable (O : Calls) (U : Outside)
namespace Late
variable (s : Late)
def least : Bool := s.ch.place = 0
def one : Fp := if s.least then 1 else 0
/-- This party's share of the value at place i of the long row before round 23, its share of form f, and of coin k. -/
def carried (i : ℕ) : Fp := s.rows.1.mask 0 (.ofNat _ i) + s.one * s.rows.1.tie 0 (.ofNat _ i)
def share (f : ℕ) : Fp := s.pub.form U (fun i => s.carried i + s.one * s.pub.shift i) s.one f
def coinShare (k : ℕ) : List Fp := upTo 12 fun i => s.rows.2.mask (.ofNat 16 ((12 * k + i) / 3)) (.ofNat 3 i)
/-- Shares under the zero-share of this round, whose streams have a label of their own. -/
def padded (x : List Fp) : Bytes :=
  packMod (s.ch.pad { O with prf := fun k _ => O.prf k (ascii "graupel/keygen/late") } "" [le 2 s.round, s.ch.dg] x)
def send (r : Round) : Move × Option Late := (.send (s.ch.message O r), some { s with ch := s.ch.sent, waiting := r })
def sendValues (x : List Fp) (more : List Bytes) : Move × Option Late := s.send O (withFirst (ofAll s.round) (s.padded O x :: more))
/-- The point that places i and j share as a stream, or the pad on the point from i to j. -/
def stream (pad : Bool) (i j : ℕ) : ℕ → ZQ :=
  U.point pad (s.ch.key (if i = s.ch.place then j else i)) s.ch.sid (i + 1) (j + 1) s.ch.dg
def takeCoin (l : Landed) : Late := { s with pub := { s.pub with omega := s.pub.omega ++ l.values P 0 } }
/-- C3 on a reply that begins with the forms fs and holds n more bytes. The digest takes in the first part. -/
def takeSums (fs : List Form) (n : ℕ) (y : Bytes) : Except Stop Late := do
  test (.Engine .Form) (y.length = len fs + n ∧ Fits fs (y.take (len fs)))
  pure { s with ch := { s.ch with dg := O.digest "view" [s.ch.dg, y.take (len fs)] } }

/-- The value at x of the uploader's polynomial, which its value at 0 and the T - 1 streams fix. -/
def dealing (f : Lines) (x : ℕ) (k : ℕ) : ZQ :=
  let nodes := insert 0 (((range s.com.N).filter (s.com.Streamed s.ch.place)).image (· + 1))
  ∑ n ∈ nodes, Graupel.Reshare.basis Nat.cast nodes x n * if n = 0 then (dealt f k : ZQ) else s.stream U false s.ch.place (n - 1) k
/-- Round 24. -/
def upload (l : Landed) : Except Stop (Move × Option Late) := do
  let x := l.values P 0; let me := s.ch.place
  test .KeyRefused (x.getD At.bits 0 = 1 ∧ x.getD (At.bits + 1) 0 = 1)
  let s := { s with
    pub := { s.pub with came := x.take At.long, omega := x.drop At.long }, forms := [1, 1]
    points := s.points + ∑ i ∈ range s.com.T, if s.com.Streamed i me then s.stream U false i me
      else if s.com.Travels i me then -s.stream U true i me else 0 }
  let some f := s.masks | pure (.listen, some s)
  let g := lines O (← engine (s.coins.bytes O .dither "dither" 0 [s.ch.dg]))
  let rows := formAll U s.pub.seed (secretMask f) (gammaShare f) s.pub.rho (rowError g)
  let points := ((List.range s.com.N).filter (s.com.Travels me)).flatMap fun j =>
    limbBytes 15420 (s.dealing U f (j + 1) + s.stream U true me j)
  pure (.send (write (ofUploaders 24) rows ++ points),
    some { s with coins := s.coins.erase .dither, errors := g, points := s.points + s.dealing U f (me + 1) })
/-- The reply to round 24: the points, the table, t and the trial block. -/
def assemble (y : Bytes) : Except Stop Late := do
  let fs := ofUploaders 24; let coming := #{i ∈ range s.com.T | s.com.Travels i s.ch.place}
  let s ← s.takeSums O fs (pointBytes * coming) y
  let got := cut (List.replicate coming pointBytes) (y.drop (len fs))
  test (.Engine .Form) (∀ x ∈ got, Fits (formsQ 15420) x)
  let sums := List.zipWith3 (fun f a b => List.zipWith (fun x y => (x + y) % f.modulus) a b) fs (read fs y)
    (formAll U s.pub.seed s.pub.opened s.pub.gamma s.pub.rho 0)
  let pub := { s.pub with limbs := sums.dropLast, t := fun i => ((sums.getLastD []).getD i 0 : ℕ) }
  let (hash, b) ← (U.load pub.table).mapError .Table
  test (.Table .NoiseTooLarge) (BoundsPass b ∧ ∀ k < 7, binary64 (Rust.number ((b.drop (112 * k)).take 8)) ≤ 2 ^ (-104.8 : ℝ))
  pure { s with pub, hash, points := s.points +
    (got.map fun x k => ofLimbs fun l => ((read (formsQ 15420) x).getD l []).getD k 0).sum }
/-- An uploader's projection of group b under its mask. -/
def projected (f : Lines) (b : ℕ) : Fin 512 → ℤ :=
  Projection.image (s.pub.bits U)
    (if b < 54 then fun j => error s.errors (61440 * b + j) else Graupel.Keygen.Checks.padded (tie (gammaShare f) fun k => secretMask f (At.a + k)))
    fun r => projectionMask f (512 * b + r) + if b < 54 then 0 else 2 ^ 16 * projectionMask f (512 * 55 + r)
/-- Round 26. -/
def project (l : Landed) : Except Stop (Move × Option Late) := do
  let s := s.takeCoin l
  let front ← match s.masks with
    | none => pure []
    | some f => do
      let raised (b : ℕ) (r : Fin 512) := s.projected U f b r + 2 ^ (width b - 1)
      test .OwnWidth (∀ b < 55, ∀ r, 0 ≤ raised b r ∧ raised b r < 2 ^ width b)
      pure (write (ofUploaders 26) (upTo 55 fun b => List.ofFn fun r => (raised b r).toNat))
  pure (.send (front ++ s.padded O (upTo 1024 fun i => s.share U (2 + i))), some { s with masks := none })
/-- The reply to round 26: K1 to K3. -/
def testLengths (y : Bytes) : Except Stop Late := do
  let T := s.com.T; let fs := (ofUploaders 26).map (·.summed T)
  let s ← s.takeSums O (fs ++ [.mod P 1024]) 0 y
  let more := Projection.image (s.pub.bits U) (Graupel.Keygen.Checks.padded (tie s.pub.gamma fun k => s.pub.opened (At.a + k))) 0
  let shown (b : Fin 55) (r : Fin 512) : ℤ :=
    (((read fs y).getD b []).getD r 0 : ℕ) - T * 2 ^ (width b - 1) + if b.val < 54 then 0 else more r
  let pub := { s.pub with shown }
  let forms := s.forms ++ readMod P (y.drop (len fs))
  test .LongErrors (pub.K1 T)
  test .LongMasks (Public.Short T forms 2 (2 ^ 63))
  test .FarGamma (Public.Short T forms 514 (2 ^ 69))
  pure { s with pub, forms }
/-- K4, and round 29. -/
def list (l : Landed) : Except Stop (Move × Option Late) := do
  let J := l.values P 0
  test .FalseClaim (s.pub.K4 U s.com.T J)
  let y := write (formsQ 10) (List.ofFn fun l : Fin 6 => upTo 10 fun k => (s.pub.listed U s.points l k).val)
  pure ({ s with forms := s.forms ++ J }.sendValues O (s.coinShare 3) [y])
/-- The share of the check value: the forms under the weights of ω₄ on the long row, and the coins on the small rows. -/
def checkShare : F :=
  let w := group fun i : Fin (3 * 5390) => U.forms s.pub.sid (s.pub.coin 3) i
  (s.rows.1.held s.least 0).check ⟨fun i => ∑ f ∈ range 5390, w f * el (s.pub.factor U f i),
      ∑ f ∈ range 5390, w f * el (s.forms.getD f 0 - s.pub.form U s.pub.shift 1 f)⟩ +
    ∑ r : Fin 16, (s.rows.2.held s.least r).check ⟨basis, group (chunk 48 s.pub.omega 0) r⟩
/-- K5, and round 30. -/
def commit (l : Landed) : Except Stop (Move × Option Late) := do
  test .FalseShares (s.pub.K5 U s.com.T s.com.N (s.forms.drop 1026) fun i a k =>
    (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ))
  let s := s.takeCoin l
  let (k, r) ← engine (Checking.start O s.ch "key-commit" "key-open" (some (s.coins, s.checkShare U)))
  pure ({ s with coins := s.coins.erase .check, check := k }.send O r)
/-- K6, and what the party stores. -/
def store (l : Landed) : Except Stop Stored := do
  engine (s.check.settle O s.ch.sid (← engine (due s.commits)) l)
  let me := s.ch.place; let others := s.ch.parties.others .signers me
  let group := s.ch.dg ++ le 1 s.com.T ++ le 1 s.com.N ++ (PK.of (s.pub.rho, U.matrix s.pub.rho) s.pub.t).encode ++ s.hash
  let share (k : ℕ) : ZQ := s.pub.opened (At.ok + k) + s.points k
  let keys := (List.range s.com.N).flatMap fun j => if j = me then List.replicate 32 0 else
    U.storedKey (s.ch.key j) s.ch.sid (min me j + 1) (max me j + 1)
  let tag (i j : ℕ) := s.ch.tag O (ascii "stored") i j (U.keyId group)
  pure ⟨s.pub.table, group, me + 1, share, keys, U.coinKey s.hk s.ch.dg (U.record (limbBytes 15360 share) keys), s.com.order,
    s.com.hash U, s.ch.dg, others.flatMap (tag me), others.flatMap (tag · me), bitPack 13 fun i => (4096 - low s.pub.t i).toNat⟩

/-- One call on the bytes y. The state none is a party whose run is over. -/
def step (y : Bytes) : Except Stop (Move × Option Late) :=
  let next (s : Late) := { s with round := s.round + 1 }
  if s.round = 24 then do let s := next (← s.assemble O U y); pure (s.sendValues O (s.coinShare 1) [])
  else if s.round = 26 then do let s := next (← s.testLengths O U y); pure (s.sendValues O (s.coinShare 2) [])
  else do
    let (l, ch) ← engine (s.ch.receive O s.waiting y)
    let s := next { s with ch }
    match s.round with
    | 24 => s.upload O U l
    | 26 => s.project O U l
    | 28 => let s := s.takeCoin l; pure (s.sendValues O (upTo 4364 fun d => s.share U (1026 + d)) [])
    | 29 => s.list O U l
    | 30 => s.commit O U l
    | 31 => pure ({ s with commits := some l }.send O (s.check.open ⟨[], []⟩))
    | _ => do pure (.store (← s.store O U l), none)
/-- Round 23, on what rounds 0 to 22 left. -/
def begin (ch : Chan) (coins : Coins) (rows : Kept) (masks : Option Lines) (com : Committee) (hk : Bytes) : Move × Option Late :=
  let s : Late := ⟨ch, coins, com, hk, rows, 23, ⟨[], []⟩, masks, 0, ⟨ch.sid, [], [], [], 0, 0⟩, [], [], 0, ⟨"stored", none⟩, none⟩
  s.sendValues O (upTo At.long (fun k => s.carried k - (masks.map (own · k)).getD 0) ++ s.coinShare 0) []
end Late
end Refine.GraupelKeygen
