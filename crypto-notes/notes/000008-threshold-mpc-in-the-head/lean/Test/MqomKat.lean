import MqomFunctions
import Selection.Spec.MqomOne.Compact
/-! The definitions of `Selection/Spec/Mqom` and `MqomOne`, run with AES and SHAKE128 on the known answers of the reference code. -/
open Faest (Bits Sig Prog toBits)
open Selection Selection.Mqom Test
variable {P : Params}

def checkEntry (P : Params) (seed msg pkRef skRef sm : ByteArray) : IO Unit := do
  let S := scheme P
  let noCoin : Nat → Nat := fun _ => 0
  let drbg := Drbg.new seed
  let (key, drbg) := drbg.draw (16 + P.tail / 8)
  let (eqSeed, drbg) := drbg.draw 32
  let (pk, w) : PK P × Vector K 2 := exec (S := O P) (others P) (fun t => [(bitsAt 128 key).toNat, (tailAt P key 16).val.toNat, natOfBytes eqSeed].getD t 0) gen
  require "keys" (packBits pk.bits == pkRef && pkRef ++ bytes w[0].val ++ tailBytes P w[1] == skRef)
  let (mseed, drbg) := drbg.draw 16
  let salt := blockAt (drbg.draw 16).1 0
  let μ := toBits (others P (.hash .hash3 (unpackBits msg)))
  let sign (p : S.Presig) := (exec (functions P) noCoin (S.fin p μ)).map (msg ++ serialize ·)
  let p := exec (S := O P) (others P) (fun t => if t = 0 then natOfBytes mseed else salt.val.toNat) (preOf true pk w)
  require "signature, roots from one seed" (sign p == some sm)
  let roots := exec (S := O P) (others P) noCoin (tabulate P.tau fun e => dm (nodeKey P salt e P.ell) (blockAt mseed 0))
  let p := exec (others P) (fun t => (salt :: roots.toList).getD t 0 |>.val.toNat) (S.pre pk w)
  require "signature, the same roots as coins" (sign p == some sm)
  let sig := sm.extract msg.size sm.size
  let valid (F : S.Functions) (μ : Bits) (b : ByteArray) := exec F noCoin (S.check pk μ (parse P b))
  require "verification" (valid (functions P) μ sig)
  require "another message is refused" (!valid (functions P) (List.replicate 8 true ++ μ) sig)
  -- the other sets run the same code on more leaves
  if P.ell > 8 then return
  for (field, byte) in [("identifier", 0), ("salt", 32), ("counter", 48), ("path", 52), ("commitment", 52 + 16 * P.ell), ("correction", 84 + 16 * P.ell),
      ("slope", 84 + 16 * P.ell + P.tail / 8), ("last slope", sig.size - 1)] do
    require s!"an altered {field} is refused" (!valid (functions P) μ (sig.set! byte (sig[byte]! ^^^ 1)))

/-- The reduction finds the key if the distinguisher calls the cipher at a hidden leaf, and not otherwise. -/
def checkReduction : IO Unit := do
  let coin (t : Nat) := (xof 9 (toBits (BitVec.ofNat 64 t)) 256).toNat
  let (pk, w) : PK .fast × Vector K 2 := exec (S := O .fast) (others .fast) (fun t => coin (t + 1000)) gen
  let found (g : K) := (exec (S := O .fast) (others .fast) coin
    (candidates 4 1 (keyGuesser ⟨3, by decide⟩ [g]) pk)).contains w[0]
  IO.println "reduction"
  require "a right guess is listed" (found w[0])
  require "a wrong guess is not" (!found w[1])

def functionsOne (P : Params) : (MqomOne.scheme P).Functions
  | .other q => others P q
  | .g j x => xof (1 + j.val.toUInt8) x 256
  | .last ι μ _ => xof 4 (ι ++ μ) 256

def functionsCompact (P : Params) : (MqomOne.compact P).Functions
  | .other q => others P q
  | .g j x => xof (1 + j.val.toUInt8) x 256
  | .last ι μ _ => xof 4 (ι ++ μ) 256

/-- The compact table against the digests that `compact.py` prints, and the signature from it. -/
def checkCompact (P : Params) (pk : PK P) (w : Vector K 2) (coin : Nat → Nat) (μ : Bits)
    (σ : MqomOne.Signature P → Bool) : IO Unit := do
  let S := MqomOne.compact P
  let some [_, table, released] := ((← IO.FS.lines "Test/compact.txt").toList.map fun l =>
    (l.splitOn " ").map hexBytes).find? fun l => l.head? == some (packBits pk.bits) | throw (IO.userError "no digests")
  let digest (l : List K) := shake128 (l.foldl (· ++ bytes ·.val) .empty) 32
  let p := exec (others P) coin (S.pre pk w)
  require "compact table" (digest p.2.2.toList == table)
  let (R, ch) := exec (functionsCompact P) coin (S.challenge p.1 p.2.1 μ)
  let y := S.phi ch p.2.2
  require "released values" (digest y == released)
  require "signature from the compact table" ((exec (others P) coin (S.enc p.1 p.2.1 μ R y)).any σ)

def serializeOne (σ : MqomOne.Signature P) : ByteArray :=
  let pairs (v : Vector (K × K) P.tau) := v.toList.flatMap fun c => [c.1, c.2]
  let front := (σ.path.toList ++ pairs σ.coms).foldl (· ++ bytes ·.val) (bytes σ.id ++ bytes σ.salt.val ++ bytes σ.nonce)
  σ.α₁.toList.foldl (· ++ bytes ·.val) (σ.aux.toList.foldl (fun acc c => acc ++ bytes c.1.val ++ tailBytes P c.2) front)

def parseOne (P : Params) (b : ByteArray) : Option (MqomOne.Signature P) :=
  let t := MqomOne.tOpen P
  let entry (j : Nat) := blockAt b (52 + 16 * j)
  let pairs (start : Nat) : Vector (K × K) P.tau := .ofFn fun e => (entry (start + 2 * e), entry (start + 2 * e + 1))
  let aux := 52 + 16 * (t + 2 * P.tau)
  let size := 16 + P.tail / 8
  if b.size ≠ aux + (size + 16) * P.tau then none else
  some ⟨bitsAt 256 b, blockAt b 32, bitsAt 32 b 48, .ofFn fun j => entry j, pairs t,
    .ofFn fun e => (blockAt b (aux + size * e), tailAt P b (aux + size * e + 16)),
    .ofFn fun e => blockAt b (aux + size * P.tau + 16 * e)⟩

def checkEntryOne (P : Params) (seed msg pkRef skRef sm : ByteArray) : IO Unit := do
  let S := MqomOne.scheme P
  let noCoin : Nat → Nat := fun _ => 0
  let drbg := Drbg.new seed
  let (key, drbg) := drbg.draw (16 + P.tail / 8)
  let (eqSeed, drbg) := drbg.draw 32
  let (pk, w) : PK P × Vector K 2 := exec (S := O P) (others P)
    (fun t => [(bitsAt 128 key).toNat, (tailAt P key 16).val.toNat, natOfBytes eqSeed].getD t 0) gen
  require "keys" (packBits pk.bits == pkRef && pkRef ++ bytes w[0].val ++ tailBytes P w[1] == skRef)
  let (root, drbg) := drbg.draw 16
  let coin (t : Nat) := natOfBytes (if t = 0 then (drbg.draw 16).1 else root)
  let p := exec (others P) coin (S.pre pk w)
  let μ := toBits (others P (.hash .hash3 (unpackBits msg)))
  let some σ := exec (functionsOne P) noCoin (S.fin p μ) | throw (IO.userError "no counter")
  require "signature" (msg ++ serializeOne σ == sm)
  checkCompact P pk w coin μ (msg ++ serializeOne · == sm)
  let sig := sm.extract msg.size sm.size
  let valid (μ : Bits) (b : ByteArray) := exec (functionsOne P) noCoin (S.check pk μ (parseOne P b))
  require "verification" (valid μ sig)
  require "another message is refused" (!valid (List.replicate 8 true ++ μ) sig)
  if P.ell > 8 then return
  let t := MqomOne.tOpen P
  for (field, byte) in [("identifier", 0), ("salt", 32), ("counter", 48), ("path", 52), ("commitment", 52 + 16 * t),
      ("correction", 52 + 16 * (t + 2 * P.tau)), ("slope", sig.size - 16 * P.tau), ("end of the path", 51 + 16 * t),
      ("last slope", sig.size - 1)] do
    require s!"an altered {field} is refused" (!valid μ (sig.set! byte (sig[byte]! ^^^ 1)))

def main (args : List String) : IO Unit := do
  for (name, check) in [("gf16-fast-ct", checkEntry .fast), ("gf16-short-ct", checkEntry .short),
      ("gf2-shorter-ct", checkEntry .shorterCt), ("gf16-fast-ot", checkEntryOne .fast),
      ("gf16-short-ot", checkEntryOne .short), ("gf2-shorter-ot", checkEntryOne .shorterOt)] do
    if args.isEmpty || args.contains name then
      for (seed, msg, pk, sk, sm) in ← entries s!"../vectors/mqom-{name}.rsp" do
        IO.println s!"mqom-{name}"
        check seed msg pk sk sm
  if args.isEmpty || args.contains "reduction" then checkReduction
