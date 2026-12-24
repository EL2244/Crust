import Caller.Base
/-! The tests of the calling program of a party on a quorum: namings, descriptions, stored shares, starts, requests and links. -/
namespace Threshold.Caller
open Lang Classical

/-- T, f, N and the overlap, with the ranges of the game and the four bytes of a head. -/
structure Sizes where
  (T f N b : Nat)
def Sizes.least (c : Sizes) : Nat := max c.T (2 * c.f + 1)
def Sizes.Fit (c : Sizes) : Prop := 1 ≤ c.f ∧ c.f < c.T ∧ c.least ≤ c.N ∧ c.N ≤ 128 ∧ c.f < c.b ∧ c.b ≤ c.least
def Sizes.head (c : Sizes) : Bytes := [c.T, 192 + c.f, c.N, c.b]
def Sizes.read (h : Bytes) : Sizes := ⟨h.getD 0 0, h.getD 1 0 - 192, h.getD 2 0, h.getD 3 0⟩

/-- A naming: three lines of words, groups of sizes, the order number, the hash of the public key in hexadecimal or -, and the operators by index. -/
structure Naming where
  (owner use family : Bytes)
  sizes : List Sizes
  number : Nat
  key : Bytes
  operators : List Bytes
def Naming.fixed (n : Naming) : List Bytes :=
  [str "owner " ++ n.owner, str "use " ++ n.use, str "family " ++ n.family,
    str "sizes " ++ join ", " (n.sizes.map fun c => join " " ([c.T, c.f, c.N, c.b].map dec))]
def Naming.top (n : Naming) : List Bytes := n.fixed ++ [str "number " ++ dec n.number, str "key " ++ n.key]
def Naming.rows (n : Naming) : List Bytes := n.operators.zipIdx.map fun x => dec x.2 ++ str " " ++ x.1
def Naming.text (n : Naming) : Bytes := (n.top ++ n.rows).flatMap (· ++ [10])
def Naming.own (n : Naming) : Sizes := n.sizes.getD (n.number % n.sizes.length) ⟨0, 0, 0, 0⟩
/-- Printable ASCII, where a space stands before a character that is no space. -/
def Plain (l : Bytes) : Prop := ∀ i < l.length, 32 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 126 ∧ (l.getD i 0 = 32 → 32 < l.getD (i + 1) 0)
def Naming.Ok (n : Naming) : Prop :=
  (∀ l ∈ n.top, Plain l ∧ l.length ≤ 400) ∧ (∀ l ∈ n.rows, Plain l ∧ l.length ≤ 100) ∧
  1 ≤ n.sizes.length ∧ n.sizes.length ≤ 16 ∧ (∀ c ∈ n.sizes, c.Fit) ∧
  (n.key = str "-" ∨ ∃ h : Bytes, h.length = 64 ∧ (∀ v ∈ h, v < 256) ∧ n.key = hex h) ∧ n.operators.Nodup ∧ n.operators.length = n.own.N
/-- The naming for number d with the text t. There is at most one (Naming.unique). -/
noncomputable def named (d : Nat) (t : Bytes) : Option Naming :=
  if h : ∃ n : Naming, n.Ok ∧ n.number = d ∧ n.text = t then some h.choose else none
/-- r is a description for number d, with the sizes of the naming t and with valid, distinct keys. -/
noncomputable def described (d : Nat) (t r : Bytes) : Option Naming := do
  let n ← named d t
  let k := keys (r.drop 12) n.own.N
  guard (r = le 8 d ++ n.own.head ++ k.flatten ∧ r.length = 12 + EK * n.own.N ∧ (∀ e ∈ k, KeyOk e) ∧ k.Nodup)
  pure n

/-- The sheet. Of the party: mark, number, index, hash of the naming, encapsulation key, and whether it is there. Of the link: the nonces with
number and index, the count of frames, the chain, the head of the frame. The time, and the hash to which the operator said yes. Of the slot:
whether it holds a store, the entry that started it, byte 0 of the store, tag, name and public key. The files. -/
def fNumber : Nat × Nat := (32, 8)
def fMe : Nat := 40
def fThere : Nat := 41
def fLive : Nat := 42
def fKind : Nat := 43
def fState : Nat := 44
def fNow : Nat × Nat := (48, 8)
def fCount : Nat × Nat := (56, 8)
def fText : Nat × Nat := (64, 64)
def fYes : Nat × Nat := (128, 64)
def fChain : Nat × Nat := (192, 64)
def fWho : Nat × Nat := (256, 73)
def fHead : Nat × Nat := (336, 26)
def fTag : Nat × Nat := (368, 16)
def fName : Nat × Nat := (384, 64)
def fPk : Nat × Nat := (448, PK)
def fEk : Nat × Nat := (448 + PK, EK)
abbrev DESC : Nat := 12 + 128 * EK
def oPeriod : Nat := 448 + PK + EK
def oBound : Nat := oPeriod + 80
def oBound2 : Nat := oBound + 136
def oReport : Nat := oBound2 + 136
def oText : Nat := oReport + 264 + PK
def oText2 : Nat := oText + 32776
def oDesc : Nat := oText2 + 32776
def oDesc2 : Nat := oDesc + 8 + DESC
def SHEET : Nat := oDesc2 + 8 + DESC
def Args.at (x : Args) (f : Nat × Nat) : Bytes := cut x.pub f.1 f.2
def Args.byte (x : Args) (o : Nat) : Nat := x.pub.getD o 0
def Args.number (x : Args) : Nat := num (x.at fNumber)
def Args.text (x : Args) : Option Bytes := file x.pub oText 32768
def Args.text' (x : Args) : Option Bytes := file x.pub oText2 32768
def Args.desc (x : Args) : Option Bytes := file x.pub oDesc DESC
def Args.desc' (x : Args) : Option Bytes := file x.pub oDesc2 DESC
/-- The head of a frame: entry, slot, 16 bytes (the other number, or the tag of the start), and two lengths. -/
def Args.entry (x : Args) : Nat := (x.at fHead).getD 0 0
def Args.other (x : Args) : Nat := num (cut (x.at fHead) 2 8)
def Args.n (x : Args) : Nat := num (cut (x.at fHead) 18 4)
def Args.m (x : Args) : Nat := num (cut (x.at fHead) 22 4)

/-- The naming: whether its hash is that of the secret, the hash, the head, and the operator at the own index. -/
noncomputable def naming (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET)
  let t ← x.text
  let n ← named x.number t
  pure (1 :: bit (sha3 t = x.at fText) :: sha3 t ++ n.own.head ++ n.operators.getD (x.byte fMe) [], [])
/-- The own description and naming: the key ek stands at the own index, and the naming has the hash in the secret. -/
noncomputable def mine (x : Args) (ek : Bytes) : Option (Naming × Bytes × Bytes) := do
  let t ← x.text
  let r ← x.desc
  let n ← described x.number t r
  guard ((keys (r.drop 12) n.own.N)[x.byte fMe]? = some ek ∧ sha3 t = x.at fText)
  pure (n, t, r)
/-- The description, with the tests on the party if it is there: the hash to which the number is bound, the same with the mark, the hash of the
naming, and the operator. -/
noncomputable def committee (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET)
  let t ← x.text
  let r ← x.desc
  let n ← described x.number t r
  guard (x.byte fThere ≠ 0 → (mine x (x.at fEk)).isSome)
  pure (1 :: word t r ++ marked (mark x) (word t r) ++ sha3 t ++ n.operators.getD (x.byte fMe) [], [])

/-- The two parts of a whole key file with this name, number and index, whose public part without the index has the hash want. -/
noncomputable def stored (x : Args) (name want f : Bytes) : Option (Bytes × Bytes) := do
  let b ← opened (some (mark x)) (FP + FS) f
  let p := b.take FP
  guard (p.take 64 = name ∧ cut p (FP - 13) 8 = x.at fNumber ∧ (Sizes.read (p.drop (FP - 5))).Fit ∧
    p.getD (FP - 1) 0 = x.byte fMe ∧ sha3 (p.take (FP - 1)) = want)
  pure (p, b.drop FP)
def showsStored (x : Args) (f : Bytes) : List Bytes := shows (some (mark x)) (FP + FS) f [(0, FP)]
/-- A poll (15) or a ping (16) on a name; msg is the body of the frame and priv the key file. The reply is the public part. -/
noncomputable def share (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET ∧ x.msg.length = x.n + x.m ∧ (x.entry = 15 ∧ x.n = 144 ∨ x.entry = 16 ∧ 64 ≤ x.n ∧ x.m = 64))
  let s ← stored x (x.msg.take 64) (cut x.msg (if x.entry = 15 then 80 else x.n) 64) x.priv
  pure (1 :: s.1, [])

/-- A naming with its text and description, if the start reads them. -/
abbrev Side := Option (Naming × Bytes × Bytes)
def hashOf (o : Side) : Bytes := o.elim (List.replicate 64 0) fun y => word y.2.1 y.2.2
def markedOf (x : Args) (o : Side) : Bytes := o.elim (List.replicate 64 0) fun _ => marked (mark x) (hashOf o)
def sizesOf (o : Side) : Sizes := o.elim ⟨0, 0, 0, 0⟩ (·.1.own)
def descOf (o : Side) : Bytes := o.elim [] (·.2.2)
/-- The hash of the public key in the task of a resharing. -/
def keyHash (x : Args) : Bytes := sha3 (cut x.inp (68 + x.inp.getD 67 0) PK)
/-- The other committee of a resharing, beside the own naming n. The own key is not in it, the new number is not above the time, the new naming
names the key, the old one names no other, and the fixed lines are equal. -/
noncomputable def theirs (x : Args) (ek : Bytes) (n : Naming) : Option (Naming × Bytes × Bytes) := do
  let t ← x.text'
  let r ← x.desc'
  let n' ← described x.other t r
  let old := if x.entry = 3 then n else n'
  let new := if x.entry = 3 then n' else n
  guard (ek ∉ keys (r.drop 12) n'.own.N ∧ 68 + x.inp.getD 67 0 + PK ≤ x.inp.length ∧ new.number ≤ num (x.at fNow) / 10 ^ 9 ∧
    new.key = hex (keyHash x) ∧ old.key ∈ [str "-", hex (keyHash x)] ∧ old.fixed = new.fixed)
  pure (n', t, r)
/-- A key run reads the own naming; keygen (1) and join (4) read the own description, leave (3) and join the other one. -/
noncomputable def sides (x : Args) (ek : Bytes) : Option (Side × Side) := do
  let t ← x.text
  let n ← named x.number t
  guard (sha3 t = x.at fText ∧ (x.entry = 1 → x.number ≤ num (x.at fNow) / 10 ^ 9 ∧ n.key = str "-"))
  let own ← (if x.entry = 3 then some none else (mine x ek).map some)
  let other ← (if x.entry = 1 then some none else (theirs x ek n).map some)
  pure (own, other)
/-- What a start reads before the approval. -/
structure Task where
  (ek sk : Bytes)
  (own other : Side)
noncomputable def task (x : Args) : Option Task := do
  guard (x.pub.length = SHEET ∧ x.entry ∈ [1, 2, 3, 4] ∧ (x.entry ≠ 1 → x.inp.getD 67 0 ≤ 128 ∧ 68 + x.inp.getD 67 0 ≤ x.inp.length))
  let s ← secret (mark x) x.priv
  guard (s.index = x.byte fMe ∧ s.text = x.at fText)
  let y ← (if x.entry = 2 then some (none, none) else sides x s.ek)
  pure ⟨s.ek, s.sk, y.1, y.2⟩
/-- The line that the operator approves. -/
def line (x : Args) (k : Task) : Bytes :=
  approval x.entry x.number x.other x.inp (markedOf x k.own) (markedOf x k.other) (if x.entry = 1 then List.replicate 64 0 else keyHash x) (mark x)
/-- The nine bytes from which the lengths of the store follow: kind, degrees, K, packing factor and numbers of parties. c are the sizes in the
key file. -/
def shape (x : Args) (k : Task) (c : Sizes) : Option Bytes :=
  let i := x.inp.getD
  match x.entry with
  | 1 => some [0, 1, 0, (sizesOf k.own).f, 0, 0, 0, (sizesOf k.own).N, 0]
  | 2 => if x.inp.length = 68 + i 67 0 ∧ i 64 0 = 32 ∧ i 65 0 ≠ 0 ∧ i 66 0 ≤ i 67 0 ∧ 2 * (c.f + i 65 0) - 1 ≤ i 67 0 ∧ c.least ≤ i 66 0 ∧ i 67 0 ≤ c.N then
      some [0, 4, 0, c.f, 0, 32, i 65 0, i 66 0, i 67 0 - i 66 0] else none
  | 3 => if c.least ≤ i 67 0 ∧ i 67 0 ≤ c.N then some [0, 3, 0, c.f, (sizesOf k.other).f, 0, 0, i 67 0, (sizesOf k.other).N] else none
  | _ => if (sizesOf k.other).least ≤ i 67 0 then some [0, 3, 0, (sizesOf k.other).f, (sizesOf k.own).f, 0, 0, i 67 0, (sizesOf k.own).N] else none
/-- A start; inp is the task, msg the hash of the public part of the stored share, priv the secret file and coins the key file.
2: the operator is to be asked; the hashes to bind, the hash of the line and the line follow. 1: the entry is to be called; shape,
both hashes with the mark and the message follow, and the secret part is the private input. -/
noncomputable def start (x : Args) : Option (Bytes × Bytes) := do
  let k ← task x
  if x.entry ≠ 2 ∧ x.at fYes ≠ sha3 (line x k) then
    pure (2 :: hashOf k.own ++ hashOf k.other ++ sha3 (line x k) ++ line x k, [])
  else do
    guard ((k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other)))
    let s ← (if x.entry ∈ [2, 3] then stored x (x.inp.take 64) x.msg x.coins else some ([x.byte fMe], []))
    let h ← shape x k (Sizes.read (s.1.drop (FP - 5)))
    guard (Later (file x.pub oPeriod 72) (num (x.at fNow)))
    pure (1 :: h ++ markedOf x k.own ++ markedOf x k.other ++ (k.ek ++ s.1 ++ descOf k.own ++ descOf k.other), k.sk ++ s.2)

/-- The parties of a mask of 16 bytes. -/
def members (A : Bytes) : List Nat := (List.range 128).filter fun i => (A.getD (i / 8) 0).testBit (i % 8)
/-- A request (7) on the store of a batch that is ready, or a poll (15); msg is the body of the frame, whose second part holds the hash of
M' = 0, 0, M and then M. 1: call assist unasked. 2: ask, then call begin. 3: ask, then call assist. 4: ask and tell the answer. With 2 to 4
come the hashes of M and of the public key, and the parties that are asked to approve. -/
noncomputable def request (x : Args) : Option (Bytes × Bytes) := do
  let M := x.msg.drop (x.n + 64)
  let A := cut x.msg (if x.entry = 7 then 16 else 64) 16
  guard (x.pub.length = SHEET ∧ x.msg.length = x.n + x.m ∧ 65 ≤ x.m ∧ cut x.msg x.n 64 = sha3 (0 :: 0 :: M) ∧
    (x.entry = 7 ∧ 32 ≤ x.n ∧ x.byte fLive = 1 ∧ x.byte fKind = 2 ∧ x.byte fState = 4 ∨ x.entry = 15 ∧ x.n = 144))
  let kind := if x.entry = 15 then 4 else if x.byte fMe ∈ members A then 2 else 3
  let ask := kind :: sha3 M ++ sha3 (x.at fPk) ++ if members A = [] then str "-" else indices (members A)
  if IsTest M then do
    let t ← x.text
    let r ← x.desc
    let _ ← described x.number t r
    let report ← (file x.pub oReport (256 + PK)).bind (opened none (192 + PK))
    guard (M = testLine x.number (x.at fName) (x.at fText) ∧ sha3 t = x.at fText ∧
      report.take 64 = x.at fName ∧ cut report (64 + PK) 64 = marked (mark x) (word t r))
    pure (ask, [])
  else pure (if kind = 3 then [1] else ask, [])

/-- What a frame with a true tag orders. 1: a start. 2: drop the store. 3: an empty ping. 4: a call on a stored share. 5: a request.
6: the entry of the frame, on the store of the slot. 7: decline. -/
def order (x : Args) : Nat :=
  let e := x.entry
  if e ∈ [1, 2, 3, 4] then 1 else if e = 14 then 2 else if e = 16 ∧ x.n = 0 ∧ x.m = 0 then 3 else if e ∈ [15, 16] then 4
  else if x.byte fLive ≠ 1 ∨ x.at fTag ≠ cut (x.at fHead) 2 16 then 7
  else if e = 7 then 5 else if x.m = 0 ∧ e ∈ [5, 6, 8, 9, 10, 11] then 6 else 7
def frameTag (x : Args) : Bytes := hmac x.priv (0 :: mark x ++ x.at fWho ++ x.at fCount ++ digest (x.at fHead ++ x.msg))
def Framed (x : Args) : Prop := x.pub.length = SHEET ∧ x.priv.length = 64 ∧ x.inp.length = 64 ∧ (x.at fHead).getD 1 0 < 8 ∧
  x.msg.length = x.n + x.m ∧ x.n ≤ 2 ^ 25 ∧ x.m ≤ 2 ^ 24 + 64 ∧ (num (x.at fCount) = 0 → x.msg = [])
/-- A frame; inp is its tag, msg its body and priv the link key. The reply is the order and the digest. -/
noncomputable def frame (x : Args) : Option (Bytes × Bytes) := do
  guard (Framed x ∧ x.inp = frameTag x)
  pure (order x :: digest (x.at fHead ++ x.msg), [])
/-- An answer; inp is the digest of the frame and the five bytes before the reply msg. The reply is the new chain and the tag. -/
def answer (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET ∧ x.priv.length = 64 ∧ x.inp.length = 69)
  let c := sha3 (x.at fChain ++ x.inp.take 64 ++ digest (x.inp.drop 64 ++ x.msg))
  pure (1 :: c ++ hmac x.priv (1 :: x.at fWho ++ c), [])
/-- A nonce, from 17 public bytes and 64 coins. -/
def nonce (x : Args) : Option (Bytes × Bytes) := do
  guard (x.priv.length = 64 ∧ x.inp.length = 17 ∧ x.coins.length = 64)
  pure (1 :: (hmac x.priv (x.inp ++ x.coins)).take 32, [])

inductive Test where | hash | ending | place | valid | young | naming | committee | share | start | request | frame | answer | nonce
noncomputable def Test.reply : Test → Args → Option (Bytes × Bytes)
  | .hash => Caller.hashes | .ending => Caller.ending | .place => Caller.place | .valid => Caller.valid | .young => Caller.young | .naming => Caller.naming
  | .committee => Caller.committee | .share => Caller.share | .start => Caller.start | .request => Caller.request | .frame => Caller.frame
  | .answer => Caller.answer | .nonce => Caller.nonce
/-- What may turn public of secrets. -/
noncomputable def Test.shows : Test → Args → List Bytes
  | .ending, x => endingShows x
  | .place, x => showsSecret x.priv
  | .share, x => showsStored x x.priv
  | .start, x => showsSecret x.priv ++ showsStored x x.coins
  | .frame, x => [[bit (x.inp = frameTag x)]]
  | .answer, x => (Caller.answer x).elim [] fun r => [r.1.drop 65]
  | .nonce, x => (Caller.nonce x).elim [] fun r => [r.1.drop 1]
  | _, _ => []
/-- Each entry answers as its test says. -/
def Decides (code : Test → Proc) : Prop := ∀ e, Answers (code e) e.shows e.reply

end Threshold.Caller
