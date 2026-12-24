import NilasRoot.Statement.Nilas
/-! # The X.509 form of the certificate

The root signs a TBSCertificate (RFC 5280, with the identifiers of RFC 9881) under the empty context, so that stock path
validators serve as verifiers, if they refuse the trust anchor itself as a path (a validator may leave the signature on an anchor untested). The first part writes the string as the approver forms it. The second part is a reader of
DER, written from the standard and apart from the writer: it takes the subject's name, the key, the dates by the civil
calendar, and the DNS name. The claim is that the reader gives back what the writer was given, and so that the bound of
`UnderRoot` holds for a root that signs this form and the plain one, with both contexts reserved. The two hashes that give identifiers and the serial number may take any values, since
no property of theirs is used. On strings that the writer forms, a stock validator is taken to read what this reader
reads, and its further tests only remove wins. It also takes strings that the writer never forms, so the claim counts
each other string that is not free as accepted. The strings for other kinds of keys are among these, and
`NilasRoot.Statement.Units` frees them. -/
namespace NilasRoot.X509
open Common
open Nilas (Params Terms)

/-! ## The writer -/
def byte (n : ℕ) : Fin 256 := .ofNat 256 n
/-- A tag, the length in its shortest form and the value, for values below 65,536 bytes. -/
def tlv (tag : Fin 256) (value : Bytes) : Bytes :=
  let n := value.length
  tag :: (if 256 ≤ n then [0x82, byte (n / 256)] else if 128 ≤ n then [0x81] else []) ++ byte n :: value
/-- The AlgorithmIdentifier 2.16.840.1.101.3.4.3.`last`: 17, 18 and 19 are ML-DSA-44, -65 and -87. -/
def algorithm (last : Fin 256) : Bytes := tlv 0x30 [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, last]
def bits (data : Bytes) : Bytes := tlv 0x03 (0 :: data)
def hexDigit (x : ℕ) : Fin 256 := byte (if x < 10 then 48 + x else 87 + x)
def hex (data : Bytes) : Bytes := data.flatMap fun b => [hexDigit (b.val / 16), hexDigit (b.val % 16)]
/-- A Name of one attribute, dnQualifier, whose value is the data in hexadecimal digits. -/
def name (data : Bytes) : Bytes := tlv 0x30 (tlv 0x31 (tlv 0x30 ([0x06, 0x03, 0x55, 0x04, 46] ++ tlv 0x13 (hex data))))
def extension (arc : Fin 256) (critical : Bool) (value : Bytes) : Bytes :=
  tlv 0x30 (tlv 0x06 [0x55, 0x1d, arc] ++ (if critical then [0x01, 1, 0xff] else []) ++ tlv 0x04 value)
def twoDigits (x : ℕ) : Bytes := [byte (48 + x / 10), byte (48 + x % 10)]
/-- Periods numbered from `n` on, each of `span` days, are counted off `left` days while they fit. The result is the
period reached and the days left in it. -/
def countOff (span : ℕ → ℕ) (n left : ℕ) : ℕ × ℕ :=
  if 0 < span n ∧ span n ≤ left then countOff span (n + 1) (left - span n) else (n, left)
termination_by left
/-- February has 29 days in each fourth year, but in a hundredth year only if it is a four hundredth. -/
def february (year : ℕ) : ℕ := if 4 ∣ year ∧ (100 ∣ year → 400 ∣ year) then 29 else 28
def monthDays (year month : ℕ) : ℕ := if month = 2 then february year else if month ∈ [4, 6, 9, 11] then 30 else 31
/-- Year, month and day after a number of days from 1 January 1970: whole years are counted off, then whole months. The
other eleven months have 337 days. -/
def date (days : ℕ) : ℕ × ℕ × ℕ :=
  let y := countOff (337 + february ·) 1970 days
  let m := countOff (monthDays y.1) 1 y.2
  (y.1, m.1, m.2 + 1)
/-- A date in seconds since 1970, as UTCTime through 2049 and GeneralizedTime after. -/
def time (seconds : ℕ) : Bytes :=
  let c := date (seconds / 86400)
  let year := c.1
  tlv (if 2050 ≤ year then 0x18 else 0x17) ((if 2050 ≤ year then twoDigits (year / 100) else []) ++ twoDigits (year % 100) ++
    twoDigits c.2.1 ++ twoDigits c.2.2 ++ twoDigits (seconds / 3600 % 24) ++ twoDigits (seconds / 60 % 60) ++
    twoDigits (seconds % 60) ++ [0x5a])
/-- The root's parameter set, and the hash of its key, which gives its key identifier and its name. -/
structure Anchor where (last : Fin 256) (digest : Bytes)
def Anchor.name (root : Anchor) : Bytes := X509.name ((root.digest.drop 40).take 16)
/-- A TBSCertificate of version 3, with a positive serial number of at most 20 bytes. -/
def toBeSigned (root : Anchor) (serial dates subject key more : Bytes) : Bytes :=
  tlv 0x30 (tlv 0xa0 [0x02, 1, 2] ++ tlv 0x02 ((serial.headD 0 &&& 0x3f ||| 0x40) :: (serial.drop 1).take 19) ++
    algorithm root.last ++ root.name ++ tlv 0x30 dates ++ subject ++ tlv 0x30 key ++ tlv 0xa3 (tlv 0x30 more))
/-- The last second of the year 9999. -/
def lastSecond : ℕ := 253402300799
/-- One byte of a name. The state says whether all was good so far, how long the label is, whether it starts with a digit,
and what the last byte was. -/
def hostStep (s : Bool × ℕ × Bool × Fin 256) (x : Fin 256) : Bool × ℕ × Bool × Fin 256 :=
  let digit : Bool := 48 ≤ x ∧ x ≤ 57
  if x = 46 then (s.1 ∧ 0 < s.2.1 ∧ s.2.2.2 ≠ 45, 0, true, x)
  else (s.1 ∧ s.2.1 < 63 ∧ (digit ∨ (97 ≤ x ∧ x ≤ 122) ∨ (x = 45 ∧ 0 < s.2.1)), s.2.1 + 1, if s.2.1 = 0 then digit else s.2.2.1, x)
/-- A DNS name in its one spelling: labels of 1 to 63 lower-case letters, digits and inner hyphens, joined by single dots,
where the last label does not start with a digit. -/
def hostName (note : Bytes) : Bool := let s := note.foldl hostStep (true, 0, true, 46); s.1 ∧ ¬ s.2.2.1 ∧ s.2.2.2 ≠ 45
/-- The purpose 1.3.6.1.5.5.7.3.`arc`. -/
def purpose (arc : Fin 256) : Bytes := tlv 0x06 [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, arc]
/-- The string for the hash of a list, a key and its terms. It never allows the key to certify. A key with a name serves
to authenticate servers and clients, and one with none serves to sign documents. -/
def string (root : Anchor) (serial list pk : Bytes) (terms : Terms) : Option Bytes :=
  if terms.notBefore ≤ terms.notAfter ∧ terms.notAfter ≤ lastSecond ∧ terms.free.length ≤ 253 ∧
      (terms.free = [] ∨ hostName terms.free) ∧ pk.length = 1952 then
    some (toBeSigned root serial (time terms.notBefore ++ time terms.notAfter) (name (list.take 64)) (algorithm 18 ++ bits pk)
      (extension 19 true [0x30, 0] ++ extension 15 true [0x03, 2, 7, 0x80] ++
        extension 37 false (tlv 0x30 (if terms.free = [] then purpose 36 else purpose 1 ++ purpose 2)) ++
        extension 35 false (tlv 0x30 (tlv 0x80 (root.digest.take 20))) ++
        if terms.free = [] then [] else extension 17 false (tlv 0x30 (tlv 0x82 terms.free))))
  else none

/-! ## The reader -/
/-- The length that the bytes after a tag give, and what follows it. -/
def length : Bytes → Option (ℕ × Bytes)
  | [] => none
  | a :: x => if a < 0x80 then some (a.val, x) else match x with
    | b :: y => if a = 0x81 then some (b.val, y) else match y with
      | c :: z => if a = 0x82 then some (256 * b.val + c.val, z) else none
      | [] => none
    | [] => none
/-- The value of the first element, which must carry the tag, and the rest. -/
def element (tag : Fin 256) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | t :: x => do
    let (n, y) ← length x
    if t = tag ∧ n ≤ y.length then some (y.take n, y.drop n) else none
def value (tag : Fin 256) (x : Bytes) : Option Bytes := (·.1) <$> element tag x
def after (tag : Fin 256) (x : Bytes) : Option Bytes := (·.2) <$> element tag x
def number (text : Bytes) : ℕ := text.foldl (fun n b => 10 * n + (b.val - 48)) 0
def leap (year : ℕ) : Bool := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)
def months (year : ℕ) : List ℕ := [31, if leap year then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
/-- The days from 1 January of the year 0. The three quotients count the leap years before this one. -/
def dayNumber (year month day : ℕ) : ℕ :=
  365 * year + ((year + 3) / 4 + (year + 399) / 400 - (year + 99) / 100) + ((months year).take (month - 1)).sum + (day - 1)
/-- Seconds since 1970, from a year and the text MMDDHHMMSSZ. -/
def seconds (year : ℕ) (text : Bytes) : Option ℕ :=
  let two (k : ℕ) := number ((text.drop (2 * k)).take 2)
  if text.length = 11 ∧ text.getLast? = some 0x5a ∧ 1970 ≤ year ∧ 1 ≤ two 0 ∧ two 0 ≤ 12 ∧ 1 ≤ two 1 ∧
      two 1 ≤ (months year).getD (two 0 - 1) 0 ∧ two 2 < 24 ∧ two 3 < 60 ∧ two 4 < 60 then
    some ((dayNumber year (two 0) (two 1) - dayNumber 1970 1 1) * 86400 + two 2 * 3600 + two 3 * 60 + two 4)
  else none
def digits (text : Bytes) : Bool := text.dropLast.all fun b => 48 ≤ b ∧ b ≤ 57
/-- A UTCTime, whose years 50 to 99 lie in the twentieth century, or a GeneralizedTime. -/
def readTime (data : Bytes) : Option (ℕ × Bytes) :=
  match element 0x17 data with
  | some (v, rest) => if digits v then
      let y := number (v.take 2); (·, rest) <$> seconds (y + if 50 ≤ y then 1900 else 2000) (v.drop 2) else none
  | none => do
    let (v, rest) ← element 0x18 data
    if digits v then (·, rest) <$> seconds (number (v.take 4)) (v.drop 4) else none
def unhex : Bytes → Bytes
  | a :: b :: x => let d (c : Fin 256) := if c < 97 then c.val - 48 else c.val - 87; byte (16 * d a + d b) :: unhex x
  | _ => []
/-- The first DNS name of subjectAltName among at most `n` extensions, or nothing if there is no such extension. -/
def altName : ℕ → Bytes → Option Bytes
  | _, [] => some []
  | 0, _ => none
  | n + 1, data => do
    let (e, rest) ← element 0x30 data
    let (id, e) ← element 0x06 e
    if id = [0x55, 0x1d, 17] then do
      value 0x82 (← value 0x30 (← value 0x04 ((after 0x01 e).getD e)))
    else altName n rest
/-- What a validator takes from a certificate: the list's hash, the key and the terms. -/
structure View where (h pk : Bytes) (terms : Terms)
def readName (subject : Bytes) : Option Bytes := do
  unhex <$> value 0x13 (← after 0x06 (← value 0x30 (← value 0x31 subject)))
/-- The key must be one of ML-DSA-65. -/
def readKey (info : Bytes) : Option Bytes := do
  if tlv 0x30 (← value 0x30 info) = algorithm 18 then (·.drop 1) <$> value 0x03 (← after 0x30 info) else none
/-- Version, serial number, algorithm and issuer are passed over. Validity, subject, key and extensions follow. -/
def read (M : Bytes) : Option View := do
  let x ← after 0x30 (← after 0x30 (← after 0x02 (← after 0xa0 (← value 0x30 M))))
  let first ← readTime (← value 0x30 x)
  let last ← readTime first.2
  let y ← after 0x30 x
  let z ← after 0x30 y
  let more ← value 0x30 (← value 0xa3 (← after 0x30 z))
  pure ⟨← readName (← value 0x30 y), ← readKey (← value 0x30 z), first.1, last.1, ← altName more.length more⟩
/-- A validator reads messages under the empty context alone. -/
def readMessage (m : Bytes) : Option View := if formatted [] [] <+: m then read (m.drop 2) else none

/-! ## The claims -/
/-- The reader undoes the writer, under each root key and for all values of the two hashes. -/
def Reads : Prop := ∀ root serial list pk terms, ∀ M ∈ string root serial list pk terms,
  read M = some ⟨list.take 64, pk, terms⟩
def view (f : Fields) : View := ⟨(List.ofFn f.h).take 64, PK.encode ⟨f.rho, 0, f.t1⟩, f.terms⟩
/-- The approver that the move `x` addresses forms the plain string, or an X.509 string under the anchors that `anchors x`
names: the one of the root key in `x`, or any. -/
def Forms {Q : Type} (anchors : Q → Anchor → Prop) (serial : Bytes → Bytes) (x : Q) (f : Fields) (m : Bytes) : Prop :=
  m = formatted certContext f.bytes ∨
    ∃ a, anchors x a ∧ ∃ M ∈ string a (serial f.bytes) (List.ofFn f.h) (view f).pk f.terms, m = formatted [] M
/-- A message is free under any other context, and so is a string that begins with the byte 255, as the files do that
some roots sign on their own keys. No pre-hashed message is free. -/
def Free (m : Bytes) : Prop :=
  (∃ ctx M, ctx.length ≤ 255 ∧ ctx ≠ [] ∧ ctx ≠ certContext ∧ m = formatted ctx M) ∨ m.head? = some 255
open Classical in
/-- Either form is read by its context. -/
noncomputable def readForm (m : Bytes) : Option View :=
  if h : ∃ f : Fields, m = formatted certContext f.bytes then some (view h.choose) else readMessage m
open Classical in
/-- Nilas under a root that signs both forms. Verifiers read a string that some approver can form, and decode the key that
they read. They read no free string, and take each other string whatever follows it (the view `none`). -/
noncomputable abbrev join (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (nilasLeaf P I n).I → root.Q → Vouched I → Prop) (anchors : root.Q → Anchor → Prop)
    (serial : Bytes → Bytes) : Join where
  S := sharedH
  Z₀ := Z₀
  Z₁ := labelled I.PK P.b
  root := root
  leaf := nilasLeaf P I n
  holds := holds
  forms x f m := pure (Forms anchors serial x f m)
  View := Option View
  view f := some (view f)
  read m := if Free m then none else some (if ∃ x f, Forms anchors serial x f m then readForm m else none)
  verify v s g := v.elim (pure True) fun v =>
    if h : ∃ f, view f = v then (nilasLeaf P I n).passes h.choose s g else pure False
  free := Free
/-- The claim of `UnderRoot` for both forms. -/
def UnderRoot : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) n Z₀ root holds anchors serial,
  (∀ pk m s, NoDraw (I.verify pk m s)) → let Y := join P I n Z₀ root holds anchors serial
  Y.Ok ∧ (∀ all own w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
    Y.Costs all w₀ ((n + 1) * qI + P.T + 5) (1 + P.T * qI) own) ∧
  ∀ A : Y.game.Adversary (Output Y × Vouched I), let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n B ∧
    ∀ N U w w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
        Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
      Nilas.Moves P I B N U w ∧
      (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted P I B (q + (w₀ + (1 + P.T * qI)) * (N + 1)) N U w) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A →
        (v.under (max · 1) ((w₀ + (1 + P.T * qI)) * (N + 2))).Bounds Nilas.Move.isOracle B
end NilasRoot.X509
