import Nunatak.Engine.Statement.Wire
/-! # The bytes of a body

The claims of `Statement.Wire` hold for every code of bodies as bytes that meets the laws of `Code`. This file writes out the
code of the design (specs/nunatak.md, section 4, Algorithm 7) as an encoder and a parser, and states that it meets these laws
with pads of 350,053 bytes.

**The layout.** Bit `i` of a string lies at bit `i mod 8` of byte `⌊i / 8⌋`. An element of the field of the checks is the 32
bytes of its 256 coefficients. A body is, in order: a flag, then the last point of the dealer's proof and the sender's final
pair (96 bytes); a count, then that many halves, each one plane of 160 bytes for each fresh nonce or 192 bytes for each
attempt; a flag, then a coin and its tag (64 bytes); a flag, then a level of the sender's proof (32 bytes for each of its
values); and a flag, then the end (32 bytes). Each flag and the count take one byte. The size of a half depends on its number
among the openings, and the size of a level on its number in the proof, so both are read off the body's place. The parser
refuses a field that runs past the end, a flag above 1, a half after the last opening, a sixth level, and bytes left over.

**The claims.** The layout is a code for pads of `padBytes` bytes (`Meets`). The parser reads each body from one string alone
(`Canonical`). So the transcript that the body's MAC and the pad's name read in the model, which holds the code's bytes of each
body taken, holds the bytes received, as in the design. Bodies that follow each other split in one way (`PrefixFree`), and so a
signer's end reads equal values in the model exactly when it reads equal bytes in the design (`EndReads`, whose premise an
honest end meets by `EndsMeet`; `Witness.Turns` shows that one step of an exchange keeps the premise of that claim). The byte game fails a run on more bytes than a pad holds, where the design sets no such limit.
At this layout the limit refuses nothing that the parser takes (`TakenFits`). No code with this encoder serves pads under
348,293 bytes (`Needs`), since the laws cover a first body that holds all 31 halves. A field with `2^256` elements has such
coefficients (`AtDesign`).

**Modelling choices, each the model's and not the design's.** The coefficients are any bijection `co` between the field and the
strings of 256 bits. The design's is the one of the basis `1, x, …, x^255`, and no claim reads more of it. The parser takes the
five zero bytes as the empty body, and takes the first flag in any body. The signer's test (`Inputs.accepts`) refuses both
the empty body and a first flag out of place, where the design's parser does. The model parses the whole body before the signer
tests a field, where the design tests each field as it reads it. The end of a signer (Algorithm 7, item 5) is a MAC on the
digests and the bodies as values (`MacIn.fin`), also in the byte game, where the design's is a MAC on bytes. `EndReads` compares
the two inputs, and no claim states a game whose end reads bytes.

**What is not covered.** The bytes of round 1, of requests, of the dealer's parts and of signing, and the tie of this layout to
the code. -/
noncomputable section
namespace Nunatak.Engine.Wire.Layout
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)

/-! ## Bits and fields -/
/-- The first `8 n` bits of `x` as `n` bytes. -/
def pack (n : ℕ) (x : ℕ → Bit) : Bytes :=
  List.ofFn fun j : Fin n => Fin.ofNat 256 (∑ t : Fin 8, (x (8 * j.val + t.val)).val * 2 ^ t.val)
/-- Bit `i` of a string of bytes. -/
def bitAt (x : Bytes) (i : ℕ) : Bit := ((x.getD (i / 8) 0).val / 2 ^ (i % 8) : ℕ)
/-- A string of `8 n` bits as `n` bytes. -/
def putBits (n : ℕ) (x : Fin (8 * n) → Bit) : Bytes := pack n fun i => if h : i < 8 * n then x ⟨i, h⟩ else 0
/-- A parser: it reads a value from the head of the bytes and leaves the rest, or refuses. -/
abbrev Parser := StateT Bytes Option
/-- The next `n` bytes, if there are that many. -/
def next (n : ℕ) : Parser Bytes := fun x => if n ≤ x.length then some (x.take n, x.drop n) else none
/-- A string of `8 n` bits from the next `n` bytes. -/
def getBits (n : ℕ) : Parser (Fin (8 * n) → Bit) := (fun x i => bitAt x i) <$> next n
/-- A flag, followed by the value if there is one. -/
def putFlag {α : Type} (put : α → Bytes) : Option α → Bytes
  | none => [0]
  | some a => 1 :: put a
/-- A flag that is 0 or 1, followed by a value if it is 1. -/
def getFlag {α : Type} (get : Parser α) : Parser (Option α) := do
  let f ← next 1
  if f = [0] then pure none else if f = [1] then some <$> get else failure
/-- Values in order, numbered from `o`. -/
def putAll {α : Type} (put : ℕ → α → Bytes) : ℕ → List α → Bytes
  | _, [] => []
  | o, a :: as => put o a ++ putAll put (o + 1) as
/-- The given count of values in order, numbered from `o`. -/
def getAll {α : Type} (get : ℕ → Parser α) : ℕ → ℕ → Parser (List α)
  | _, 0 => pure []
  | o, n + 1 => do let a ← get o; let as ← getAll get (o + 1) n; pure (a :: as)

/-! ## Halves and levels -/
/-- The count of openings of the nonce side: 16 if the plan has fresh nonces, else none. The commitment side's 15 follow. -/
def nonceOpenings (p : Plan) : ℕ := if 0 < p.fresh then 16 else 0
/-- The side of opening `o`. -/
def sideOf (p : Plan) (o : ℕ) : Side := if o < nonceOpenings p then .nonce else .commit
/-- The bytes of a plane of a side: 160 for each fresh nonce, or 192 for each attempt. -/
def planeBytes (p : Plan) (s : Side) : ℕ := p.items s * (s.coords / 8)
/-- A half of opening `o`: the bits of its side's coordinates, item after item. -/
def putHalf (p : Plan) (o : ℕ) (h : Opening .commit) : Bytes :=
  let s := sideOf p o
  pack (planeBytes p s) fun i => h (split s i).1 (wide s (split s i).2)
/-- A half of opening `o`, if that opening exists. It is zero off the coordinates of its side. -/
def getHalf (p : Plan) (o : ℕ) : Parser (Opening .commit) :=
  let s := sideOf p o
  if o < nonceOpenings p + 15 then
    (fun x k c => if k.val < p.items s ∧ c.val < s.coords then bitAt x (k.val * s.coords + c.val) else 0) <$> next (planeBytes p s)
  else failure
/-- The count of values of level `l` of a signer's proof, whose lanes have 3,200 slots for each fresh nonce and 3,744 for
each attempt. -/
def levelCount (p : Plan) (l : ℕ) : ℕ := Check.count (3200 * p.fresh + 3744 * p.attempts.length) l
variable {F : Field₂} (co : F.E ≃ B32)
/-- An element as the 32 bytes of its coefficients. -/
def putElt (x : F.E) : Bytes := putBits 32 (co x)
/-- An element from 32 bytes. -/
def getElt : Parser F.E := co.symm <$> getBits 32
/-- Level `l` of a signer's proof: its values in order. -/
def putLevel (p : Plan) (l : ℕ) (v : LevelVals F) : Bytes :=
  putAll (fun _ => putElt co) 0 ((List.range (levelCount p l)).map (Check.Field.vals F v))
/-- Level `l` of a signer's proof, if it is one of the five. It is zero after its count. -/
def getLevel (p : Plan) (l : ℕ) : Parser (LevelVals F) :=
  if l < 5 then (fun xs t => xs.getD t.val 0) <$> getAll (fun _ => getElt co) 0 (levelCount p l) else failure

/-! ## Bodies -/
/-- **The bytes of a body** at the place `a`. Both signers use one layout. -/
def enc (p : Plan) (_ : Signer) (a : Place) (b : Body F) : Bytes :=
  putFlag (fun x => putElt co x.1 ++ (putElt co x.2.1 ++ putElt co x.2.2)) b.first ++
    (Fin.ofNat 256 b.halves.length :: putAll (putHalf p) a.1 b.halves ++
      (putFlag (fun x => putElt co x.1 ++ putElt co x.2) b.coin ++
        (putFlag (putLevel co p a.2) b.level ++ putFlag (putBits 32) b.fin)))
/-- The fields of a body, in order. -/
def getBody (p : Plan) (a : Place) : Parser (Body F) := do
  let first ← getFlag do let x ← getElt co; let u ← getElt co; let g ← getElt co; pure (x, u, g)
  let count ← next 1
  let halves ← getAll (getHalf p) a.1 (count.headD 0).val
  let coin ← getFlag do let x ← getElt co; let t ← getElt co; pure (x, t)
  let level ← getFlag (getLevel co p a.2)
  let fin ← getFlag (getBits 32)
  pure ⟨first, halves, coin, level, fin⟩
/-- **The body that bytes hold** at the place `a`, if its fields use them all. -/
def dec (p : Plan) (_ : Signer) (a : Place) (x : Bytes) : Option (Body F) :=
  (getBody co p a x).bind fun r => if r.2 = [] then some r.1 else none
/-- The bytes of a pad: five flags and counts, the first part, 16 halves for 64 fresh nonces and 15 for 64 attempts, a coin
with its tag, a level of 52 values, the end and the body's MAC. That is 350,053. -/
abbrev padBytes : ℕ := 5 + 96 + (16 * 64 * 160 + 15 * 64 * 192) + 64 + 52 * 32 + 32 + 32
/-- The code `C` is the layout, with each digest as its 64 bytes. -/
def Is {M : EtaMac} {L : ℕ} (C : Code F M L) : Prop := C.enc = enc co ∧ C.dec = dec co ∧ C.dig = putBits 64

/-! ## What a signer's end reads -/
/-- The parser takes each of these bodies of signer `i` from some bytes, at its place after the ones before it. -/
def Taken (p : Plan) (i : Signer) (bs : List (Body F)) : Prop :=
  ∀ j (h : j < bs.length), ∃ x, dec co p i (placeAfter (bs.take j)) x = some bs[j]
section End
variable {M : EtaMac} {L : ℕ} (C : Code F M L) (I : Inputs F M) (gs : Fin 6 → B64) (st : RunState F M) (b : Body F)
/-- The signer with the inputs `I` sends the body `b`, which holds an end, after the exchange `st`. The signers took turns, `E₁`
first, and the parser takes each body at its place. -/
def Ending : Prop := b.fin.isSome ∧ st.theirs.length = st.mine.length + I.me.val ∧
  Taken co I.rq.plan I.me (st.mine ++ [b]) ∧ Taken co I.rq.plan I.other st.theirs
/-- What the end of `b` reads in the model, as in `Inputs.nextBody`: the digests, the bodies so far, and `b` with no end. -/
def endValues : MacIn F M :=
  let T := I.transcript gs st.mine st.theirs
  .fin I.me (T.1, T.2 ++ [{ b with fin := none }])
/-- What the end of `b` reads in the design: the transcript, then the bytes of `b` up to and including its last flag. -/
def endBytes : Bytes :=
  let m := C.enc I.rq.plan I.me (placeAfter st.mine) b
  C.transcript ⟨I.sid, I.me, I.rq.plan, gs, st.mine, st.theirs, true⟩ ++ m.take (m.length - 32)
end End

/-! ## The claims -/
/-- **The layout is a code.** For all coefficients of the field, the encoder and the parser meet the laws of `Code` with pads
of 350,053 bytes. -/
def Meets : Prop := padBytes = 350053 ∧ ∀ (F : Field₂) (M : EtaMac) (co : F.E ≃ B32), ∃ C : Code F M padBytes, Is co C
/-- **One string for each body.** Under a well-formed plan, bytes that the parser takes are the bytes of the body that it
gives. So it takes no flag above 1 and no byte left over. -/
def Canonical : Prop := ∀ (F : Field₂) (co : F.E ≃ B32) (p : Plan) (i : Signer) (a : Place) (x : Bytes) (b : Body F),
  p.Ok → dec co p i a x = some b → enc co p i a b = x
/-- **Bodies split in one way.** If two strings that the parser takes at one place begin the same bytes, then they hold the same
body and leave the same rest. So no string that the parser takes at a place is a proper start of another. -/
def PrefixFree : Prop := ∀ (F : Field₂) (co : F.E ≃ B32) (p : Plan) (i : Signer) (a : Place) (x x' y y' : Bytes) (b b' : Body F),
  dec co p i a x = some b → dec co p i a x' = some b' → x ++ y = x' ++ y' → b = b' ∧ y = y'
/-- **The end reads the same in the model and in the design.** Take one signer of one batch, so one key and one label of the
MAC, and two ends that it may send, each with its digests and its exchange. The bytes that the design's MAC reads are equal
exactly when the values that the model's MAC reads are equal. The receiver's test reads what the sender's end reads, with the
two lists of bodies exchanged (`Witness.Turns`). The claim compares the inputs alone. -/
def EndReads : Prop := ∀ (F : Field₂) (M : EtaMac) (L : ℕ) (co : F.E ≃ B32) (C : Code F M L) (I : Inputs F M)
    (gs gs' : Fin 6 → B64) (st st' : RunState F M) (b b' : Body F), Is co C → Ending co I st b → Ending co I st' b' →
  (endBytes C I gs st b = endBytes C I gs' st' b' ↔ endValues I gs st b = endValues I gs' st' b')
/-- **An honest end meets the premise of `EndReads`.** Take any function `o` in place of the engine's oracles. Let the signers
have taken turns, and let the parser take each body so far. If the signer's next body holds an end, it meets `Ending`, and the
end is the MAC's value at `endValues`. After some such exchange the next body does hold an end. -/
def EndsMeet : Prop := ∀ (F : Field₂) (M : EtaMac) (co : F.E ≃ B32) (I : Inputs F M) (P : Part F M) (o : (y : Call F M) → y.Reply),
  let turns (st : RunState F M) : Prop := st.theirs.length = st.mine.length + I.me.val ∧
    Taken co I.rq.plan I.me st.mine ∧ Taken co I.rq.plan I.other st.theirs
  let next (st : RunState F M) : Prog Empty (fun _ => Unit) ((Fin 6 → B64) × Body F) :=
    (do pure (← I.digests P, ← I.nextBody P st) : Engine.Ask F M _).via fun y => pure (o y)
  (∀ st, turns st → Leaves (fun r => ∀ t ∈ r.2.fin, Ending co I st r.2 ∧
      t = o (.mac (I.seedC I.sid).exchangeMac (endValues I r.1 st r.2))) (next st)) ∧
    ∃ st, turns st ∧ Leaves (fun r => r.2.fin.isSome) (next st)
/-- **The limit on bytes refuses nothing that the parser takes.** Under a well-formed plan, bytes that the parser takes fit a pad
of 350,053 bytes with their MAC, whoever made them. Their halves end at the last opening or before it, and their level is one
of the five. -/
def TakenFits : Prop := ∀ (F : Field₂) (co : F.E ≃ B32) (p : Plan) (i : Signer) (a : Place) (x : Bytes) (b : Body F),
  p.Ok → dec co p i a x = some b → x.length + 32 ≤ padBytes ∧
    (b.halves ≠ [] → a.1 + b.halves.length ≤ nonceOpenings p + 15) ∧ (b.level.isSome → a.2 < 5)
/-- **The pads cannot be much shorter.** A code with this encoder has pads of at least 348,293 bytes: the laws cover a first body
with all 31 halves under the largest plan. The claim does not say that a run of the engine sends such a body. By the rules of
`Inputs.nextBody` (counted, not proved), an honest `E₂` does so after a first body of a corrupt `E₁` with 31 halves. It answers
with 348,357 bytes, MAC included, or with 348,837 if that body also shows a coin. Between two honest signers the largest
message has 24,709 bytes (the first of `E₂`, with 64 attempts and no fresh nonce), and 24,613 under a plan with fresh nonces. -/
def Needs : Prop := ∀ (F : Field₂) (M : EtaMac) (co : F.E ≃ B32) (L : ℕ) (C : Code F M L), C.enc = enc co → 348293 ≤ L
/-- **At the design's size.** A field for the checks with `2^256` elements exists, and each such field has coefficients. -/
def AtDesign : Prop :=
  (∃ F : Field₂, Fintype.card F.E = 2 ^ 256) ∧ ∀ F : Field₂, Fintype.card F.E = 2 ^ 256 → Nonempty (F.E ≃ B32)
end Nunatak.Engine.Wire.Layout
