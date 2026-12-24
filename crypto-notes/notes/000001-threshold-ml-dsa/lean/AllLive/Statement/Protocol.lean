import Common.Hops.Game
import Common.Hardness
import AllLive.Statement.Functions
/-! # The all-live signer: the dealer and the steps of a party

Sections 4 and 6 of specs/all-live.md, as programs that call hash functions. Each label of `H` is an oracle of its own on
typed inputs, and an answer has the type that the protocol reads from the output. ExpandA and ExpandS are oracles from
seeds to matrices and to keys, apart from the hash of FIPS 204. A step gives `none` where the specification aborts, and
the checks carry the specification's numbers. Lengths and encodings of messages are implicit in the types. -/
noncomputable section
namespace AllLive
open Classical Common Finset
open Rime (B Key Strings Challenge gaussianSample)

/-- A key encapsulation mechanism on given coins: ML-KEM-1024 in the specification. -/
structure Kem where
  (EK DK CT : Type) (gen : Dig → EK × DK) (valid : EK → Bool) (enc : EK → Key → CT × Key) (dec : DK → CT → Key)
variable (r : Row) (κ : Kem)
/-- What a parcel hides: the packed piece and a key for each party. -/
abbrev Share := B 1408 × (r.Party → Key)
/-- A ciphertext, the share under a pad, and a tag. -/
abbrev Parcel := κ.CT × Share r × Key
/-- The head of a record: the public key and the low part of `t`. The row is fixed. -/
structure Head where (rho : Rho) (t1 : Vec 6 (Fin 1024)) (t0 : Vec 6 ℤ)
/-- The record of a group: the head and the digests of the parcels. -/
structure Record extends Head where (digests : r.Party → Key)
/-- The dealer's uses of its bytes: the seed of the matrix, draw `n` of a narrow piece or of the seed of a stock piece, the
key at a pair of numbers, and the coins of an encapsulation. -/
inductive Use
  | rho | bytes (i : r.Party) (n : Fin 32) | seed (i : r.Party) (n : Fin 32) | key (i j : r.Party) | coins (i : r.Party)
abbrev Use.Ans {r : Row} : Use r → Type
  | rho => Rho | bytes .. => Vec 5 (Fin 256) × Vec 6 (Fin 256) | seed .. => Dig | key .. | coins _ => Key
/-- The inputs of ExpandA, of ExpandS and of `H` under each label but `dealing`, `record-tag` and `reply`. -/
inductive Point
  | expandA (rho : Rho) | expandS (seed : Dig) | deal (bytes : Dig) (u : Use r) | parcelPad (ss : Key)
  | parcelTag (ss : Key) (i : r.Party) (head : Head) (e : Share r) | parcel (p : Parcel r κ)
  | group (rec : Record r) | token (gid : Dig) (i : r.Party) (key : Key) (fresh : Seed)
  | seed (tk : Dig) | nonce (tk : Dig) (k : Fin r.K) | commit (gid : Dig) (j : r.Party) (sd : Seed)
  | commitPad (gid : Dig) (j : r.Party) (sd : Seed) (k : Fin r.K)
  | session (gid : Dig) (mu : Bytes) (cms : r.Party → Dig) (sum : r.Wraps) | label (ssid : Dig) (cts : Fin r.K → Option Bytes)
  | scorePad (tk lb : Dig) (n : Fin r.padDraws) | coin (tk lb : Dig) | mask (key : Key) (lb : Dig) (k : Fin r.K)
variable {r κ}
abbrev Point.Ans : Point r κ → Type
  | expandA _ => Mat | expandS _ => Vec 5 (Fin 9) × Vec 6 (Fin 9) | deal _ u => u.Ans | parcelPad _ => Share r | parcelTag .. | parcel _ => Key
  | group _ | token .. | commit .. | session .. | label .. => Dig | seed _ => Seed | nonce .. | scorePad .. => Strings
  | commitPad .. => Pad r.bits | coin .. => Fin r.K → B 8 | mask .. => Vec 5 (B 10)
def Use.law : (u : Use r) → PMF u.Ans | rho | bytes .. | seed .. | key .. | coins _ => unif _
/-- Each answer is uniform. ExpandS gives the digits of a key of ML-DSA-65. -/
def Point.law : (x : Point r κ) → PMF x.Ans
  | deal _ u => u.law
  | expandA _ | expandS _ | parcelPad _ | parcelTag .. | parcel _ | group _ | token .. | seed _ | nonce .. | commit .. | commitPad ..
  | session .. | label .. | scorePad .. | coin .. | mask .. => unif _
/-- The hash of FIPS 204 on bytes, beside these points. -/
abbrev Ora (r : Row) (κ : Kem) := Bytes ⊕ Point r κ
abbrev Ora.Ans : Ora r κ → Type := Two (fun _ => Out) Point.Ans
def Ora.law : (z : Ora r κ) → PMF z.Ans | .inl _ => unif Out | .inr x => x.law
abbrev Code (r : Row) (κ : Kem) := Prog (Ora r κ) Ora.Ans
def H (x : Point r κ) : Code r κ x.Ans := call (R := Ora.Ans) (.inr x)
def fips (y : Bytes) : Code r κ Out := call (R := Ora.Ans) (.inl y)
def Share.mix (a b : Share r) : Share r := (Rime.xor a.1 b.1, fun j => Rime.xor (a.2 j) (b.2 j))

/-! ## Dealing -/
section Deal
variable (D : (u : Use r) → Code r κ u.Ans)
/-- Draw `n` of the piece of party `i`. -/
def drawPiece (i : r.Party) (n : Fin 32) : Code r κ Pair := match r.kind with
  | .narrow => r.narrow <$> D (.bytes i n)
  | .stock => do (r.window i ∘ keyOf) <$> H (.expandS (← D (.seed i n)))
/-- The first draw that passes its test. -/
def firstPiece (i : r.Party) : List (Fin 32) → Code r κ (Option Pair)
  | [] => pure none
  | n :: l => do let x ← drawPiece D i n; if r.Passes x then pure (some x) else firstPiece i l
/-- What the dealer makes. The adversary gets the record and the parcels. -/
structure Dealt (r : Row) (κ : Kem) where
  (record : Record r) (parcels : r.Party → Parcel r κ) (x : r.Party → Pair) (keys : r.Party → r.Party → Key)
/-- Each key passes its check, and no two are equal. -/
def Kem.Fit (ek : r.Party → κ.EK) : Prop := (∀ i, κ.valid (ek i)) ∧ Function.Injective ek
/-- The parcel of party `i` with the share `s`, under the ciphertext and shared key `c`. -/
def wrap (head : Head) (i : r.Party) (s : Share r) (c : κ.CT × Key) : Code r κ (Parcel r κ) := do
  let e := s.mix (← H (.parcelPad c.2)); pure (c.1, e, ← H (.parcelTag c.2 i head e))
/-- Deal, where `D` gives the dealer's values and `caps i` the ciphertext and the shared key for party `i`. -/
def deal (caps : r.Party → Code r κ (κ.CT × Key)) (ek : r.Party → κ.EK) : Code r κ (Option (Dealt r κ)) :=
  if κ.Fit ek then do
    let rho ← D .rho
    let x ← each r.N fun i => firstPiece D i (List.finRange 32)
    if ∀ i, (x i).isSome then do
      let x (i : r.Party) := (x i).getD 0
      let keys ← each r.N fun i => each r.N fun j => D (.key (min i j) (max i j))
      let t := image (← H (.expandA rho)) (∑ i, x i); let head : Head := ⟨rho, high t, low t⟩
      let parcels ← each r.N fun i => caps i >>= wrap head i (pack (x i), keys i)
      pure (some ⟨⟨head, ← each r.N fun i => H (.parcel (parcels i))⟩, parcels, x, keys⟩)
    else pure none
  else pure none
/-- The dealer's encapsulation to the key `ek i`. -/
def encapsulate (ek : r.Party → κ.EK) (i : r.Party) : Code r κ (κ.CT × Key) := κ.enc (ek i) <$> D (.coins i)
end Deal
/-- What all parties read from the record: its name, the public key with its matrix, and `t`. -/
structure Group where (gid : Dig) (pk : PK) (t : Vec 6 Fq)
def groupOf (rec : Record r) : Code r κ Group := do
  pure ⟨← H (.group rec), ⟨rec.rho, ← H (.expandA rec.rho), rec.t1⟩, scaleUp rec.t1 + modq rec.t0⟩
/-- A party that holds a piece. `keys i` is its lasting key, and `keys j` the key of its pair with `j`. -/
structure Signer (r : Row) where (g : Group) (i : r.Party) (x : Pair) (keys : r.Party → Key)
/-- Party `i` tests its parcel on the digest at its place (V1), decapsulates, and tests the tag and then the piece (V2). -/
def load (rec : Record r) (i : r.Party) (dk : κ.DK) (p : Parcel r κ) : Code r κ (Option (Signer r)) := do
  if (← H (.parcel p)) = rec.digests i then do
    let ss := κ.dec dk p.1
    if (← H (.parcelTag ss i rec.toHead p.2.1)) = p.2.2 then do
      let s := p.2.1.mix (← H (.parcelPad ss))
      if r.Passes (unpack s.1) then (fun g => some ⟨g, i, unpack s.1, s.2⟩) <$> groupOf rec else pure none
    else pure none
  else pure none

/-! ## A session -/
/-- The state after Commit: the token, the nonces, the seed of the pads and its digest. -/
structure Committed (r : Row) where (tk : Dig) (y : Fin r.K → Pair) (sd : Seed) (cm : Dig)
/-- What Reveal binds: `μ`, the name of the session, the digests and the padded sum. -/
structure Session (r : Row) where (mu : Bytes) (ssid : Dig) (cms : r.Party → Dig) (sum : r.Wraps)
/-- The state after Flag: the label, the nonces, the picks and the accept bits. -/
structure Flagged (r : Row) where (lb : Dig) (y : Fin r.K → Pair) (picks : Fin r.K → Option Pick) (bits : Fin r.K → Bool)
/-- All values, if no draw failed. -/
def whole {n : ℕ} (x : Fin n → Option Pair) : Option (Fin n → Pair) :=
  if ∀ k, (x k).isSome then some fun k => (x k).getD 0 else none
variable (s : Signer r)
/-- Commit, on 48 fresh bytes. It gives the state and the padded cells. -/
def commit (fresh : Seed) : Code r κ (Option (Committed r × r.Wraps)) := do
  let tk ← H (.token s.g.gid s.i (s.keys s.i) fresh); let sd ← H (.seed tk); let cm ← H (.commit s.g.gid s.i sd)
  let y ← each r.K fun k => gaussianSample (32 * r.V, 1) (r.V, 1) <$> H (.nonce tk k)
  let pad ← each r.K fun k => H (.commitPad s.g.gid s.i sd k)
  pure ((whole y).map fun y => (⟨tk, y, sd, cm⟩, fun k => r.cell (image s.g.pk.A (y k)) + pad k))
/-- Reveal, with (V3) and (V4). The reply is the seed `sd` of the state. -/
def reveal (c : Committed r) (ctx msg : Bytes) (cms : r.Party → Dig) (sum : r.Wraps) : Code r κ (Option (Session r)) :=
  if ctx.length < 256 ∧ cms s.i = c.cm then do
    let mu ← digest fips s.g.pk (format ctx msg)
    pure (some ⟨mu, ← H (.session s.g.gid mu cms sum), cms, sum⟩)
  else pure none
/-- Flag, with (V5). The reply is the accept bits. -/
def flag (c : Committed r) (e : Session r) (sds : r.Party → Seed) : Code r κ (Option (Flagged r)) := do
  if (← each r.N fun j => H (.commit s.g.gid j (sds j))) = e.cms then do
    let pads ← each r.N fun j => each r.K fun k => H (.commitPad s.g.gid j (sds j) k)
    let picks ← each r.K fun k => r.steer fips s.g.pk.A s.g.t e.mu (r.opened (e.sum k - ∑ j, pads j k))
    let lb ← H (.label e.ssid fun k => (picks k).map (·.ctilde))
    let g ← each r.padDraws fun n => gaussianSample (2 ^ 31, 1) (1, 1) <$> H (.scorePad c.tk lb n)
    let coins ← H (.coin c.tk lb)
    pure ((whole g).map fun g =>
      ⟨lb, c.y, picks, fun k => (picks k).any fun p => r.accept s.x (c.y k) p.c (r.padValues g k) (coins k)⟩)
  else pure none
/-- The masks of attempt `k`, added for parties of higher number and taken off for parties of lower number. -/
def masks (lb : Dig) (k : Fin r.K) : Code r κ (Vec 5 Fq) := do
  let m ← each r.N fun j => if j = s.i then pure 0 else maskOf <$> H (.mask (s.keys j) lb k)
  pure (∑ j, if s.i < j then m j else -m j)
/-- One or two attempts (V6, whose order and range lie in the type), all of them accepted (V7). -/
def Wanted (bits : Fin r.K → Bool) (want : Finset (Fin r.K)) : Prop := want.Nonempty ∧ #want ≤ 2 ∧ ∀ k ∈ want, bits k
/-- Respond. The reply holds a masked response for each wanted attempt. -/
def respond (f : Flagged r) (want : Finset (Fin r.K)) : Code r κ (Option (Fin r.K → Option (Vec 5 Fq))) :=
  if Wanted f.bits want then some <$> each r.K fun k => match f.picks k with
    | some p => if k ∈ want then (fun m => some (modq (f.y k + shift p.c s.x).1 + m)) <$> masks s f.lb k else pure none
    | none => pure none
  else pure none
end AllLive
