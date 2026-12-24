import Spec.Shrincs.Reference
import Standards.Fips205.Fast
/-!
Runs `Spec/Shrincs/Reference.lean` with SHA-256 for the oracles, first the verifier on the test vectors, then key
generation, the signer and the wire format on the answers of `shrincs.py` in `sign.csv`. A stateless vector is also fed
to SLH-DSA with the hash functions of FIPS 205, 11.2.1, which must agree.

    lake exe vectors
-/
open Upgrade ManyKeys Shrincs Reference

/-- SHA-256, by the twin on machine words that note 000014 proves equal to the definition. -/
def sha256 (x : Bytes) : Bytes := ofStd (Standards.Fips205.Fast.sha256 (toStd x).toArray 32).toList
def hmac (key x : Bytes) : Bytes :=
  if h : _ then ofStd (Standards.Fips205.HMAC_SHA_256 (toStd key) (toStd x) h).toList else []
def pack : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Bytes
  | (l, i, k, a, b, c) => toBytes l 1 ++ toBytes i 8 ++ toBytes k 1 ++ toBytes a 4 ++ toBytes b 4 ++ toBytes c 4
def position (p : KF) : Bytes := toBytes p.1.1 1 ++ toBytes p.1.2 8

/-- The hash functions of `shrincs.py` under the public seed `P`, for a stateful tree of this shape and depth. -/
def oracles {n : ℕ} (P : Bytes) (shape depth : ℕ) : (i : (scheme n 1).In) → (scheme n 1).Out i :=
  let tweaked (adrs x : Bytes) : Word := word (sha256 (P ++ .replicate 48 0 ++ adrs ++ x)) 0
  fun
  | .hash t x => tweaked (pack t.address) (bytes (List.ofFn (n := Tw.ar t) x))
  | .prf s (.wotsTwPrf (l, t, k) c) => tweaked (pack (l, t, 5, k, c, 0)) (toBytes s 16)
  | .prf s (.forsPrf t k i) => tweaked (pack (0, t, 6, k, 0, i)) (toBytes s 16)
  | .prf s (.wotsCPrf p c) => tweaked (pack (p.1.1, p.1.2, 21, shape <<< 24 ||| depth <<< 16, c, 0)) (toBytes s 16)
  | .ctr (.inr p) (.inr d) c => tweaked (position p ++ [22]) (toBytes (Fin.val d) 32 ++ .replicate 8 0 ++ toBytes (Fin.val c) 2)
  | .prf .. | .ctr .. => (0 : Word)
  | .prfL s b _ => word (hmac (toBytes s 16) (P ++ b.1)) 0
  | .prfF s p b => word (hmac (toBytes s 16 ++ .replicate 48 255) (P ++ position p ++ b.1)) 0
  | .hashL r b => let R := toBytes (Fin.val r) 16 ++ P
    fin (2 ^ 256) (fromBytes (sha256 (R ++ sha256 (R ++ b.1) ++ [0, 0, 0, 0])))
  | .hashF r p b => let R := toBytes (Fin.val r) 16 ++ P
    fin (2 ^ 256) (fromBytes (sha256 (R ++ sha256 (R ++ b.1.take 16 ++ position p ++ b.1.drop 16) ++ position p)))

def unhex (s : String) : Bytes :=
  let d (c : Char) := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Bytes
    | a :: b :: l => fin _ (16 * d a + d b) :: go l
    | _ => []
  go s.toList

def verify (pk message ctx signature : Bytes) : Bool :=
  if h : ctx.length ≤ 255 ∧ pk.length = 48 then
    shrincsVerify (oracles (pk.take 16) 0 0) (⟨(ctx, message), h.1, le_rfl⟩ : Msg message.length) signature
      (word pk 1, word pk 2)
  else false

open Standards.Fips205 in
def agrees (pk message ctx : Bytes) (expected : Bool) : Bytes → Bool
  | 255 :: signature =>
    letI := SHA2_1 parameters
    let M := toStd (pk.drop 32 ++ message)
    if h : fits (2 + (toStd ctx).length + M.length) then
      (pk.length = 48 && slh_verify M (toStd signature) (toStd ctx) ⟨string (word pk 0), string (word pk 1)⟩ h) == expected
    else false
  | _ => true

/-- Shape 2 is for tests: one leaf, the nodes above it, and at all other places the sum of height and index. -/
def tree (shape depth index : ℕ) (z : Fin 256) (i : Fin (2 ^ 64)) : Place :=
  if shape < 2 ∨ i = index / 2 ^ (z - (255 - depth)) then fxmss shape depth z i else .const (fin _ (z + i))

/-- The last `count` hash values of a signature. -/
def last (signature : Bytes) (count : ℕ) : List Word :=
  (List.range count).map (word (signature.drop (signature.length - 16 * count)))

def signs (seed : Bytes) (shape depth height index : ℕ) (message ctx pk signature : Bytes) : Bool :=
  if h : ctx.length ≤ 255 then
    let H := oracles (n := message.length) (seed.drop 32) shape depth
    let m : Msg message.length := ⟨(ctx, message), h, le_rfl⟩
    let tree := tree shape depth index
    let p : Fin 255 × Fin (2 ^ 64) := (fin _ height, fin _ index)
    let R := word (signature.drop 1) 0
    (height = 255 || tree (fin _ height) p.2 matches .leaf) &&
    shrincsKeygen H (word seed 0) (word seed 1) tree == (word pk 1, word pk 2) &&
    if height = 255 then
      let layers := (List.range 5).map fun l => (none, (last signature (44 * (5 - l))).take 44)
      encode (n := 0) (tries := 1) (.stateless R ((last signature 360).take 140) layers) == signature &&
        signStateless H (word seed 0) (word seed 1) tree m == signature
    else if h : p.2.val < 2 ^ (255 - p.1.val) then
      let values := last signature (32 + 255 - height)
      let counter := fromBytes ((signature.drop (signature.length - 16 * values.length - 2)).take 2)
      encode (n := 0) (tries := 1) (.stateful ⟨p, h⟩ R (some (fin (2 ^ 16) counter), values)) == signature &&
        signStateful H (word seed 0) (word seed 1) tree ⟨p, h⟩ m == some signature
    else false
  else false

/-- Stops at the first row that fails. -/
def run (file : String) (passes : List String → Bool) : IO Unit := do
  let rows := ((← IO.FS.lines file).toList.drop 1).map (·.splitOn ",")
  if let some r := rows.find? (!passes ·) then throw (.userError s!"{file}: {r.getLast!}")
  if rows = [] then throw (.userError s!"{file}: no rows")
  IO.println s!"COUNT {file}: {rows.length} rows agree"

def main : IO Unit := do
  for file in ["verify", "verify_long"] do
    run s!"../scripts/vectors/{file}.csv" fun r =>
      let (pk, message, ctx, signature, expected) := (unhex r[0]!, unhex r[1]!, unhex r[2]!, unhex r[3]!, r[4]! == "TRUE")
      verify pk message ctx signature == expected && agrees pk message ctx expected signature
  run "Test/sign.csv" fun r =>
    signs (unhex r[0]!) r[1]!.toNat! r[2]!.toNat! r[3]!.toNat! r[4]!.toNat! (unhex r[5]!) (unhex r[6]!) (unhex r[7]!) (unhex r[8]!)
