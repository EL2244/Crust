import KnownAnswers
import Selection.Spec.Sdith.Compact
/-! The definitions of `Selection/Spec/Sdith`, run with AES and SHAKE128 on the known answers of the reference code. -/
open Faest (Bits Sig Prog toBits)
open Selection Selection.Sdith Test
variable {P : Params}

def xof (domain : List UInt8) (x : Bits) (n : Nat) : BitVec n :=
  bitsAt n (shake128 (⟨domain.toArray⟩ ++ packBits x) ((n + 7) / 8))

def others (P : Params) : (scheme P).Others
  | .enc k p => aes128 k p
  | .dec .. => (panic! "the scheme does not decrypt" : Block)
  | .hash t x => xof (match t with
    | .bavc => [1] | .aux => [2] | .lines => [3] | .keys => [5] | .cipherIndices => [6] | _ => []) x _

def functions (P : Params) : (scheme P).Functions
  | .other q => others P q
  | .g j _ => j.elim0
  | .last ι μ _ => xof [4] (ι ++ μ) 256

def compactFunctions (P : Params) : (compact P).Functions
  | .other q => others P q
  | .g j _ => j.elim0
  | .last ι μ _ => xof [4] (ι ++ μ) 256

def concat (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty

def serialize (σ : Signature P) : ByteArray :=
  concat ([bytes σ.salt] ++ σ.path.toList.map bytes ++ σ.coms.toList.map (fun c => bytes c.1 ++ bytes c.2) ++
    σ.masked.aux.toList.map (bytes ·.val) ++ [bytes σ.masked.plain.val, bytes σ.masked.wit.val] ++
    σ.free.toList.map (bytes ·.val) ++ [bytes σ.row, bytes σ.ctr])

def comsAt (P : Params) := 16 + 16 * P.tOpen
def auxAt (P : Params) := comsAt P + 32 * P.tau
def plainAt (P : Params) := auxAt P + 143 * (P.tau - 1)

def parse (P : Params) (b : ByteArray) : Option (Signature P) :=
  let p := plainAt P
  if b.size ≠ p + 18 + 77 + 48 + 32 + 4 then none else
  some ⟨bitsAt 128 b, .ofFn fun j => bitsAt 128 b (16 + 16 * j),
    .ofFn fun j => (bitsAt 128 b (comsAt P + 32 * j), bitsAt 128 b (comsAt P + 32 * j + 16)),
    ⟨.ofFn fun e => ⟨bitsAt 1144 b (auxAt P + 143 * e)⟩, ⟨bitsAt 144 b p⟩, ⟨bitsAt 616 b (p + 18)⟩⟩,
    .ofFn fun k => ⟨bitsAt 128 b (p + 95 + 16 * k)⟩, bitsAt 256 b (p + 143), bitsAt 32 b (p + 175)⟩

def checkEntry (P : Params) (seed msg pkRef skRef sm : ByteArray) : IO Unit := do
  let S := scheme P
  let noCoin : Nat → Nat := fun _ => 0
  let halves (b : ByteArray) (t : Nat) := (bitsAt 128 b (16 * t)).toNat
  let drbg := Drbg.new seed
  let (seeds, drbg) := drbg.draw 32
  let (pk, w) : PK × Vector K 5 := exec (S := O P) (others P) (halves seeds) gen
  require "keys" (packBits pk.bits == pkRef && pkRef ++ bytes (witness w).val == skRef)
  let coins := halves (drbg.draw 32).1
  let p := exec (others P) coins (S.pre pk w)
  let μ := unpackBits msg
  let some σ := exec (functions P) noCoin (S.fin p μ) | throw (IO.userError "no counter")
  require "signature" (msg ++ serialize σ == sm)
  let p := exec (others P) coins (compactPre pk w)
  let some σ := exec (compactFunctions P) noCoin ((compact P).fin p μ) | throw (IO.userError "no counter")
  require "signature from the compact table" (msg ++ serialize σ == sm)
  let sig := sm.extract msg.size sm.size
  let valid (μ : Bits) (b : ByteArray) := exec (functions P) noCoin (S.check pk μ (parse P b))
  require "verification" (valid μ sig)
  require "another message is refused" (!valid (List.replicate 8 true ++ μ) sig)
  -- the short sets run the same code on ten times as many leaves
  if P.kappa > 7 then return
  for (field, byte) in [("salt", 5), ("path", 16), ("end of the path", comsAt P - 1), ("commitment", comsAt P),
      ("correction", auxAt P), ("check", plainAt P), ("masked witness", plainAt P + 18),
      ("coefficient", plainAt P + 95), ("counter", plainAt P + 175)] do
    require s!"an altered {field} is refused" (!valid μ (sig.set! byte (sig[byte]! ^^^ 1)))

def main (args : List String) : IO Unit := do
  for (name, P) in [("fast", Params.fast), ("fast-cipherpow", .fastCipher), ("short", .short),
      ("short-cipherpow", .shortCipher)] do
    if args.isEmpty || args.contains name then
      for (seed, msg, pk, sk, sm) in ← entries s!"../vectors/sdith-{name}.rsp" do
        IO.println s!"sdith-{name}"
        checkEntry P seed msg pk sk sm
