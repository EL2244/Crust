import Caller.Base
/-! The tests of the calling program of a party of chained Moulin: namings, descriptions, stored shares, starts and requests. -/
namespace Threshold.Caller
open Lang Classical

/-- T, f and N, with the ranges of the game and the three bytes of a head. -/
structure Sizes where
  (T f N : Nat)
def Sizes.Fit (c : Sizes) : Prop := 1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 128
def Sizes.head (c : Sizes) : Bytes := [c.T, c.f, c.N]
def Sizes.read (h : Bytes) : Sizes := ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0⟩

/-- A naming: three lines of words without a zero byte, the line with the order number, and any further text. -/
structure Naming where
  (owner use family : Bytes)
  number : Nat
  rest : Bytes
def Naming.fixed (n : Naming) : List Bytes := [str "owner " ++ n.owner, str "use " ++ n.use, str "family " ++ n.family]
def Naming.text (n : Naming) : Bytes := (n.fixed ++ [str "number " ++ dec n.number]).flatMap (· ++ [10]) ++ n.rest
def Naming.Ok (n : Naming) : Prop := (∀ l ∈ n.fixed, 10 ∉ l ∧ 0 ∉ l) ∧ n.text.length < 32768
/-- The naming for number d with the text t. There is at most one (Naming.unique). -/
noncomputable def named (d : Nat) (t : Bytes) : Option Naming :=
  if h : ∃ n : Naming, n.Ok ∧ n.number = d ∧ n.text = t then some h.choose else none
/-- r is a description for number d, with sizes in range and valid, distinct keys. -/
def Described (d : Nat) (r : Bytes) : Prop :=
  let c := Sizes.read (r.drop 8)
  let k := keys (r.drop 11) c.N
  c.Fit ∧ r = le 8 d ++ c.head ++ k.flatten ∧ r.length = 11 + EK * c.N ∧ (∀ e ∈ k, KeyOk e) ∧ k.Nodup

/-- The sheet. Of the party: mark, number, index, hash of the naming, encapsulation key, and whether key and hash are to be tested. The head
of the frame, the time, and the hash to which the operator said yes. Of the slot: whether it holds a store, the entry that started it, byte 0
of the store, name and public key. The files. -/
def fNumber : Nat × Nat := (32, 8)
def fMe : Nat := 40
def fThere : Nat := 41
def fLive : Nat := 42
def fKind : Nat := 43
def fState : Nat := 44
def fKnown : Nat := 45
def fNow : Nat × Nat := (48, 8)
def fText : Nat × Nat := (64, 64)
def fYes : Nat × Nat := (128, 64)
def fHead : Nat × Nat := (336, 26)
def fName : Nat × Nat := (384, 64)
def fPk : Nat × Nat := (448, PK)
def fEk : Nat × Nat := (448 + PK, EK)
abbrev DESC : Nat := 11 + 128 * EK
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
/-- The head of a frame: entry, slot, the own and the other number, and two lengths. -/
def Args.entry (x : Args) : Nat := (x.at fHead).getD 0 0
def Args.own (x : Args) : Nat := num (cut (x.at fHead) 2 8)
def Args.other (x : Args) : Nat := num (cut (x.at fHead) 10 8)

/-- The naming: whether its hash is that of the secret, and the hash. -/
noncomputable def naming (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET)
  let t ← x.text
  let _ ← named x.number t
  pure (1 :: bit (sha3 t = x.at fText) :: sha3 t, [])
/-- The description, with the tests on the party that are asked for: the hash to which the number is bound, and the same with the mark. -/
noncomputable def committee (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET)
  let t ← x.text
  let r ← x.desc
  let _ ← named x.number t
  guard (Described x.number r ∧ (x.byte fThere ≠ 0 → (keys (r.drop 11) (r.getD 10 0))[x.byte fMe]? = some (x.at fEk)) ∧
    (x.byte fKnown ≠ 0 → sha3 t = x.at fText))
  pure (1 :: word t r ++ marked (mark x) (word t r), [])

/-- A naming and a description, if the start reads them. -/
abbrev Side := Option (Bytes × Bytes)
def hashOf (o : Side) : Bytes := o.elim (List.replicate 64 0) fun y => word y.1 y.2
def markedOf (x : Args) (o : Side) : Bytes := o.elim (List.replicate 64 0) fun _ => marked (mark x) (hashOf o)
def descOf (o : Side) : Bytes := o.elim [] (·.2)
def sizesOf (o : Side) : Sizes := Sizes.read ((descOf o).drop 8)
/-- The hash of the public key in the task of a resharing, or zeros. -/
def keyHash (x : Args) : Bytes :=
  if x.entry ≠ 1 ∧ 68 + x.inp.getD 67 0 + PK ≤ x.inp.length then sha3 (cut x.inp (68 + x.inp.getD 67 0) PK) else List.replicate 64 0
/-- The own description, with the own key at the own index, and the other committee of a resharing, without the own key and under the same fixed lines. -/
noncomputable def mine (x : Args) (s : Secret) (t : Bytes) : Option (Bytes × Bytes) := do
  let r ← x.desc
  guard (Described x.own r ∧ (keys (r.drop 11) (r.getD 10 0))[s.index]? = some s.ek)
  pure (t, r)
noncomputable def theirs (x : Args) (s : Secret) (n : Naming) : Option (Bytes × Bytes) := do
  let t ← x.text'
  let r ← x.desc'
  let n' ← named x.other t
  guard (Described x.other r ∧ n.fixed = n'.fixed ∧ s.ek ∉ keys (r.drop 11) (r.getD 10 0))
  pure (t, r)
/-- A key run reads the own naming; keygen (1) and join (4) read the own description, leave (3) and join the other one. The committee that
receives shares has 2f + 3 parties or more, so that it can run a batch. -/
noncomputable def sides (x : Args) (s : Secret) : Option (Side × Side) := do
  let t ← x.text
  let n ← named x.own t
  guard (sha3 t = s.text)
  let own ← (if x.entry = 3 then some none else (mine x s t).map some)
  let other ← (if x.entry = 1 then some none else (theirs x s n).map some)
  let new := sizesOf (if x.entry = 3 then other else own)
  guard (2 * new.f + 3 ≤ new.N)
  pure (own, other)
/-- What a start reads before the approval. -/
structure Task where
  s : Secret
  (own other : Side)
noncomputable def task (x : Args) : Option Task := do
  guard (x.pub.length = SHEET ∧ x.entry ∈ [1, 2, 3, 4] ∧ (x.entry ≠ 1 → x.inp.getD 67 0 ≤ 128 ∧ 68 + x.inp.getD 67 0 ≤ x.inp.length))
  let s ← secret (mark x) x.priv
  let y ← (if x.entry = 2 then some (none, none) else sides x s)
  pure ⟨s, y.1, y.2⟩
/-- The line that the operator approves. -/
def line (x : Args) (k : Task) : Bytes :=
  approval x.entry x.own x.other x.inp (markedOf x k.own) (markedOf x k.other) (keyHash x) (mark x)
/-- The two parts of a whole key file with this name, number and index. -/
def stored (x : Args) (k : Task) : Option (Bytes × Bytes) := do
  let b ← opened none (FP + FS) x.coins
  let p := b.take FP
  guard (p.take 64 = x.inp.take 64 ∧ cut p (FP - 12) 8 = cut (x.at fHead) 2 8 ∧ p.getD (FP - 1) 0 = k.s.index)
  pure (p, b.drop FP)
/-- The nine bytes from which the lengths of the store follow: kind, degrees, K, packing factor and numbers of parties. c are the sizes in the
key file. Byte 7 is at least twice byte 3 plus 1, and byte 3 is not 0. -/
def shape (x : Args) (k : Task) (c : Sizes) : Option Bytes := do
  let i := x.inp.getD
  let o : Option Bytes := match x.entry with
    | 1 => some [0, 1, 0, (sizesOf k.own).f, 0, 0, 0, (sizesOf k.own).N, 0]
    | 2 => if i 67 0 ≤ c.N ∧ i 64 0 = 32 ∧ 2 ≤ i 65 0 ∧ i 66 0 ≤ i 67 0 ∧ 2 * (c.f + i 65 0) - 1 ≤ i 67 0 then
        some [0, 4, 0, c.f, 0, 32, i 65 0, i 66 0, i 67 0 - i 66 0] else none
    | 3 => if i 67 0 ≤ c.N then some [0, 3, 0, c.f, (sizesOf k.other).f, 0, 0, i 67 0, (sizesOf k.other).N] else none
    | _ => some [0, 3, 0, (sizesOf k.other).f, (sizesOf k.own).f, 0, 0, i 67 0, (sizesOf k.own).N]
  let h ← o
  guard (h.getD 3 0 ≠ 0 ∧ 2 * h.getD 3 0 + 1 ≤ h.getD 7 0)
  pure h
/-- A start; inp is the task, priv the secret file and coins the key file. 2: the operator is to be asked; index, hash of the naming, the hashes
to bind, the hash of the line and the line follow. 1: the entry is to be called; index, hash of the naming, shape, both hashes with the mark,
the signers of a batch after their length, and the message follow, and the secret part is the private input. -/
noncomputable def start (x : Args) : Option (Bytes × Bytes) := do
  let k ← task x
  if x.entry ≠ 2 ∧ x.at fYes ≠ sha3 (line x k) then
    pure (2 :: k.s.index :: k.s.text ++ hashOf k.own ++ hashOf k.other ++ sha3 (line x k) ++ line x k, [])
  else do
    guard ((k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other)))
    let s ← (if x.entry ∈ [2, 3] then stored x k else some ([k.s.index], []))
    let h ← shape x k (Sizes.read (s.1.drop (FP - 4)))
    guard (Later (file x.pub oPeriod 72) (num (x.at fNow)))
    let who := if x.entry = 2 then indices (cut x.inp 68 (h.getD 7 0)) else []
    pure (1 :: k.s.index :: k.s.text ++ h ++ markedOf x k.own ++ markedOf x k.other ++ le 2 who.length ++ who ++
      (k.s.ek ++ s.1 ++ descOf k.own ++ descOf k.other), k.s.sk ++ s.2)

/-- A request on the store of a batch that is ready; msg is the message M. The operator is asked, on the hashes of M and of the public key, and then
begin is called on M' = 0, 0, M. -/
noncomputable def request (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET ∧ x.entry = 7 ∧ x.byte fLive = 1 ∧ x.byte fKind = 2 ∧ x.byte fState = 4 ∧ x.msg ≠ [] ∧
    (IsTest x.msg → x.msg = testLine x.number (x.at fName) (x.at fText) ∧
      ∃ r ∈ (file x.pub oReport (256 + PK)).bind (opened none (192 + PK)), r.take 64 = x.at fName))
  pure (2 :: sha3 x.msg ++ sha3 (x.at fPk), [])
/-- What a frame orders. 1: a start. 2: drop the store. 5: a request. 6: the entry of the frame, on the store of the slot. 7: nothing. -/
def order (x : Args) : Nat :=
  let e := x.entry
  if e ∈ [1, 2, 3, 4] then 1 else if e = 12 then 2 else if x.byte fLive ≠ 1 then 7 else if e = 7 then 5 else if e ∈ [5, 6, 8, 9, 10, 11] then 6 else 7
def frame (x : Args) : Option (Bytes × Bytes) := do
  guard (x.pub.length = SHEET)
  pure ([order x], [])

inductive Test where | hash | ending | place | valid | young | naming | committee | start | request | frame
noncomputable def Test.reply : Test → Args → Option (Bytes × Bytes)
  | .hash => Caller.hashes | .ending => Caller.ending | .place => Caller.place | .valid => Caller.valid | .young => Caller.young | .naming => Caller.naming
  | .committee => Caller.committee | .start => Caller.start | .request => Caller.request | .frame => Caller.frame
/-- What may turn public of secrets. -/
noncomputable def Test.shows : Test → Args → List Bytes
  | .ending, x => endingShows x
  | .place, x => showsSecret x.priv
  | .start, x => showsSecret x.priv ++ Caller.shows none (FP + FS) x.coins [(0, FP)]
  | _, _ => []
/-- Each entry answers as its test says. -/
def Decides (code : Test → Proc) : Prop := ∀ e, Answers (code e) e.shows e.reply

end Threshold.Caller
