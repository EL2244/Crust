import LedgerRules.SpanBlake3Field
import LedgerRules.QuadSlotBytes
import LedgerRules.LaneInstance
import RecursiveGate.KeyedBlake3Xof
import RecursiveNode.ChildHeaderFrame
import CellSpec.UpdateRelation
import LedgerRules.SigSetCircuit
import LedgerRules.SigBytesPairs
import TowerBytes.ByteBlake3
import TowerProofs.RegisterPrograms
import TowerProofs.Blake2bInstance
import TowerProofs.KeccakMachineWords
import Statement.Primitives
import Validator.ValidatorParts.Fast
import SlhCircuit.Sha256SlhSpec
import Verifier.BlakeHashPrimitives
import LinkStatement.HashSignature
import LinkTest.Blake3Steps
import ExecutableRuns.Blake3
import ByteInstance.LedgerBytes
import SpendWindowRules.TurboShake
import Concrete.TurboShake
import Fips202
import Standards.Fips202.Fast
import Words.Keccak12
import Words.Sha3
import Words.Shake
/-! Each hash definition of the note, as a function from bytes to bytes. A keyed function takes its key from the first 32 bytes.
A bare permutation is put in a sponge, so that the standard vectors apply to it. -/
namespace HashVectors
open LedgerRules.ChainCircuits
abbrev Str := List UInt8
abbrev U := UInt64
def num (s : Str) : Nat := s.foldr (fun b n => b.toNat + 256 * n) 0
/-- Little-endian words of a string, the last one filled with zeros, and back. -/
def words (s : Str) : List U := (List.range ((s.length + 7) / 8)).map fun i => .ofNat (num ((s.drop (8 * i)).take 8))
def bytes (l : List U) : Str := l.flatMap fun v => (List.range 8).map fun i => .ofNat (v.toNat / 256 ^ i)
def bv (s : Str) : List (BitVec 64) := (words s).map (·.toBitVec)
def ofBv (l : List (BitVec 64)) : Str := bytes (l.map (⟨·⟩))
def w4 (s : Str) : W4 := let l := words s; ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0⟩
def w4s (s : Str) : List W4 := (List.range (s.length / 32)).map fun i => w4 (s.drop (32 * i) |>.take 32)
def arr (s : Str) : ByteArray := ⟨s.toArray⟩
/-- The sponge on a map f of 25 lanes: rate in bytes, domain byte, one block of output. -/
def sponge (f : List U → List U) (rate : Nat) (dom : UInt8) (s : Str) : Str :=
  let z := rate - 1 - s.length % rate
  let p := if z = 0 then s ++ [dom ||| 128] else s ++ dom :: List.replicate (z - 1) 0 ++ [128]
  let a := (List.range (p.length / rate)).foldl (fun a i => let b := words ((p.drop (rate * i)).take rate)
    f (a.zipIdx.map fun x => x.1 ^^^ b.getD x.2 0)) (List.replicate 25 0)
  (bytes a).take rate

/-! BLAKE3 -/
def ledgerHash (s : Str) : Str := (ByteBridge.hash (w4s s)).bytes
def keyFileHash (s : Str) : Str := bytes (LedgerRules.BackendDecider.xof ByteBridge.IV 0 (arr s) 16).toList
def keyFileKeyed (s : Str) : Str := bytes (LedgerRules.BackendDecider.xof (w4 s) 16 (arr (s.drop 32)) 16).toList
def context : String := "BLAKE3 2019-12-27 16:29:52 test vectors context"
def keyFileDerive (s : Str) : Str := bytes (LedgerRules.BackendDecider.dk context (words s).toArray 16).toList
def proofKeyed (s : Str) : Str := [0, 1].flatMap fun j =>
  let y := RecursiveGate.xof CompiledCircuits.realC (encW (w4 s)) (bv (s.drop 32)) j; ofBv (y.1.l ++ y.2.l)
def headerKeyed (s : Str) : Str := let m := bv (s.drop 32)
  ofBv (CompiledCircuits.FrameRows.kh (CompiledCircuits.FrameRows.fV CompiledCircuits.realC) 0 m.length (m.getD · 0) (encW (w4 s))).l
def childKeyed (s : Str) : Str := let m := bv (s.drop 32)
  ofBv (CompiledCircuits.FrameRows.kx (CompiledCircuits.FrameRows.fV CompiledCircuits.realC) 0 m.length (m.getD · 0) (encW (w4 s))).l
def towerHash (s : Str) : Str := ofBv (TowerProofs.ByteImages.hash (arr s)).l
def towerWords (s : Str) : Str := ofBv (TowerProofs.ByteImages.hashW (bv s)).l
def towerKeyed (s : Str) : Str := ofBv ((TowerProofs.BlakeCipher.b3 true (.of ((bv s).getD · 0) 0) (bv (s.drop 32))).run TowerProofs.Rows.E).l
def validatorHash (s : Str) : Str := (ReadStatement.long (arr s) 54 0 8).bytes
def validatorKeyed (s : Str) : Str := (ReadStatement.b3 16 (ReadStatement.w4 (words s) 0) (s.drop 32)).bytes
def validatorDerive (s : Str) : Str := (ReadStatement.dk context s).bytes
def runHash (s : Str) : Str := (Blake3.long (arr s) 54 0 8).bytes
def runKeyed (s : Str) : Str := (Blake3.b3 16 (Blake3.w4 (words s) 0) (s.drop 32)).bytes
def towerChunk (s : Str) : Str := ofBv ((TowerProofs.BlakeCipher.kh (.of ((bv s).getD · 0) 0) (bv (s.drop 32))).run TowerProofs.Rows.E).l
def leafKeyed (s : Str) : Str := ofBv (Leaf.keyed (encW (w4 s)) (bv (s.drop 32))).l
def cellKeyed (s : Str) : Str := let k := encW (w4 s); let n := s.length - 32; let m := bv (s.drop 32)
  ofBv ((Cell.KH k n m).l ++ Cell.xofB k n m 0 ++ Cell.xofB k n m 1)
def updateKeyed (s : Str) : Str := ofBv (ClearedLeafRows.KHw (encW (w4 s)) (bv (s.drop 32))).l
/-- A domain string of small letters. -/
def letters (s : Str) : String := .ofList (s.map fun b => .ofNat (97 + b.toNat % 26))
def leafDerive (s : Str) : Str := ofBv (Leaf.kdom (letters s)).l
def cellDerive (s : Str) : Str := ofBv (Cell.kd ⟨letters (s.take 4), 0, 0, 0, 0, fun _ => 0⟩ (letters (s.drop 4))).l
/-- The signers start from the state after a first block of 64 bytes. In the second, half of that block is zero. -/
def chainSigner (s : Str) : Str := let A := ChainSigSet.kL CompiledCircuits.realC
  ofBv (ChainSigSet.kh A (ChainSigSet.key A ⟨0, 0, 0, [], encW (w4 (s.drop 32))⟩ (encW (w4 s))) (bv (s.drop 64))).l
def byteSigner (s : Str) : Str := let A := ByteSigSet.kL CompiledCircuits.realC; let k := encW (w4 s)
  ofBv (ByteSigSet.kh A (ByteSigSet.key A ⟨0, 0, 0, 0, [], k.c, k.d⟩ ⟨0, 0, k.a, k.b⟩) (bv (s.drop 32))).l
def primeSigner (s : Str) : Str := open PrimeDesign.CircuitLink in
  let y := HashSigner.hash blake3.full (HashSigner.call blake3.full (.ofNat 256 ByteBridge.IV.toNat) (bv (s.take 64)) 1).1 (bv (s.drop 64))
  (W4.ofNat y.1.toNat).bytes ++ (W4.ofNat y.2.toNat).bytes
def signerSeed (s : Str) : Str := (ChainSigSet.xof CompiledCircuits.realC (encW (w4 s)) (encW (w4 (s.drop 32))) (encW (w4 (s.drop 64))) [0, 1]).flatMap
  fun y => ofBv (y.1.l ++ y.2.l)
/-! One call of each compression: chaining value k, counter t, flags f, and at most 64 bytes s. The output has 64 bytes, or the first 32 where the definition stops there. -/
def ledgerAt (k : Str) (t f : Nat) (s : Str) : Str := (ByteBridge.cmp (.ofNat t) (ByteBridge.lf s.length f) (w4 k) (w4 s) (w4 (s.drop 32))).bytes
def keyFileAt (k : Str) (t f : Nat) (s : Str) : Str := bytes (LedgerRules.BackendDecider.Out.root ⟨0, s.length, f, w4 k, w4 s, w4 (s.drop 32)⟩ t 0).toList
def proofAt (k : Str) (t f : Nat) (s : Str) : Str :=
  let y := CompiledCircuits.realC (.ofNat 64 t) (RecursiveGate.lfK s.length f) (encW (w4 k)) (encW (w4 s)) (encW (w4 (s.drop 32))); ofBv (y.1.l ++ y.2.l)
section
open TowerProofs
def towerAt (k : Str) (t f : Nat) (s : Str) : Str := let m := ((bv s).getD · 0)
  let z := BlakeCipher.call (.of ((bv k).getD · 0) 0) t s.length f (.of m 0) (.of m 4); let y := BlakeCipher.outp z.cv (Rows.E z); ofBv (y.lo.l ++ y.hi.l)
def registerAt (k : Str) (t f : Nat) (s : Str) : Str :=
  let z := Rows.mkIn (bv k) (.ofNat 64 t) (.ofNat 64 (s.length + 2 ^ 32 * f)) (bv s); ofBv (Rows.out8 z (Rows.E z))
def slotAt (k : Str) (t f : Nat) (s : Str) : Str :=
  let z := SlotProgramsModel.mkIn (.ofNat 64 t) (.ofNat 64 (s.length + 2 ^ 32 * f)) ((List.range 6).map fun i => BitVec.ofNat 128 (num (((k ++ s).drop (16 * i)).take 16)))
  (SlotProgramsModel.out4 z (Rows.E z)).flatMap fun q : BitVec 128 => (List.range 16).map fun i => .ofNat (q.toNat / 256 ^ i)
end
def runAt (k : Str) (t f : Nat) (s : Str) : Str := let l := words s
  let y := Blake3.real ⟨.ofNat t, .ofNat (s.length + 2 ^ 32 * f), Blake3.w4 (words k) 0, Blake3.w4 l 0, Blake3.w4 l 4⟩; y.1.bytes ++ y.2.bytes
def validatorAt (k : Str) (t f : Nat) (s : Str) : Str := let l := words s
  let y := ReadStatement.real ⟨.ofNat t, .ofNat (s.length + 2 ^ 32 * f), ReadStatement.w4 (words k) 0, ReadStatement.w4 l 0, ReadStatement.w4 l 4⟩; y.1.bytes ++ y.2.bytes
def terminalAt (k : Str) (t f : Nat) (s : Str) : Str := (TerminalVerifier.b3c (arr k) (arr (s ++ .replicate (64 - s.length) 0)) (.ofNat t) (.ofNat s.length) (.ofNat f)).toList
def primeAt (k : Str) (t f : Nat) (s : Str) : Str :=
  let y := PrimeDesign.CircuitLink.blake3.full (.ofNat 256 (num k), .ofNat 256 (num (s.take 32)), .ofNat 256 (num (s.drop 32)), .ofNat 64 t, .ofNat 64 (s.length + 2 ^ 32 * f))
  (W4.ofNat y.1.toNat).bytes ++ (W4.ofNat y.2.toNat).bytes
/-- The call with the counter in the eight bytes after the key, and the flags in the next byte. -/
def seek (c : Str → Nat → Nat → Str → Str) (s : Str) : Str := c (s.take 32) (num ((s.drop 32).take 8)) (num ((s.drop 40).take 1)) (s.drop 41)
def validatorCall : Str → Str := validatorAt ReadStatement.IV.bytes 0 11
def terminalCall : Str → Str := terminalAt TerminalVerifier.iv3.toList 0 11
def primeCall : Str → Str := primeAt ByteBridge.IV.bytes 0 11
def ledgerSeek : Str → Str := seek ledgerAt
def keyFileSeek : Str → Str := seek keyFileAt
def proofSeek : Str → Str := seek proofAt
def towerSeek : Str → Str := seek towerAt
def registerSeek : Str → Str := seek registerAt
def slotSeek : Str → Str := seek slotAt
def runSeek : Str → Str := seek runAt
def validatorSeek : Str → Str := seek validatorAt
def terminalSeek : Str → Str := seek terminalAt
def primeSeek : Str → Str := seek primeAt

/-! BLAKE2b -/
def registryKey (s : Str) : Str := bytes (LedgerRules.BackendDecider.b2 0x6765727170 (words s).toArray).toList
def towerBlock (s : Str) : Str := let w := ((bv s).getD · 0)
  let y := TowerProofs.GSeal.ImagePinning.gB ⟨.of w 1, ⟨w 0, w 13, w 14, w 15⟩, .of w 5, .of w 9⟩; ofBv (y.lo.l ++ y.hi.l)
def terminalBlock (s : Str) : Str := let w := ((words s).getD · 0)
  let ⟨a, b, c, d, e, f, g, h, _, _, _, _, _, _, _, _⟩ := TerminalVerifier.g2 ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩
  bytes [a, b, c, d, e, f, g, h]
/-- The string is cut into files of 1, 2, 4, 8, .. times 40 bytes. -/
def cut : Nat → Nat → Str → List ByteArray
  | 0, _, _ => []
  | _, _, [] => []
  | f + 1, n, s => arr (s.take n) :: cut f (2 * n) (s.drop n)
def validatorKey (s : Str) : Str := (ReadStatement.keyOf (cut 20 40 s)).bytes

/-! Keccak -/
def keccak (a : List U) : List U := (TowerProofs.KeccakPerm.fL (a.map (·.toBitVec))).map (⟨·⟩)
def shake128 : Str → Str := sponge keccak 168 0x1F
def shake256 : Str → Str := sponge keccak 136 0x1F
def validatorShake : Str → Str := sponge (ReadStatement.kec 24) 136 0x1F
def validatorTurbo : Str → Str := sponge (ReadStatement.kec 12) 168 0x1F
def childTurbo : Str → Str := sponge (fun a => (Words.keccak12 (a.map (·.toBitVec)).toArray).toList.map (⟨·⟩)) 168 0x1F
def trapdoorShake (s : Str) : Str := bytes (Words.shake256 8 s)
def wordSha3 (s : Str) : Str := ofBv (Words.sha3Sixteen ((bv s).getD · 0))
def authoritySha3 (s : Str) : Str := (WalletNet.sha3W (w4s s)).bytes
def ledgerTurbo (s : Str) : Str := let y := (TurboShake.hash (s.map (·.toFin))).val
  (W4.ofNat y).bytes ++ (W4.ofNat (y / 2 ^ 256)).bytes
/-- Bits over the field of two elements, the lowest of each byte first, and back. -/
def bits (s : Str) : List (ZMod 2) := s.flatMap fun b => (List.range 8).map fun i => if b.toNat.testBit i then 1 else 0
def ofBits (n : Nat) (f : Nat → ZMod 2) : Str := (List.range n).map fun i => .ofNat ((List.range 8).foldr (fun j a => (f (8 * i + j)).val + 2 * a) 0)
def onBits (S : List (ZMod 2)) : List (ZMod 2) := let a := S.toArray
  Fips202.str (Standards.Fips202.KECCAK_p 1600 24 (.ofFn fun i => a.getD i 0 = 1)).toList
/-- The sponge in its form on lists. -/
def fieldSponge (s : Str) : Str := let y := Fips202.Fast.sponge 1600 1088 onBits (bits s ++ [1, 1, 1, 1]) 1600
  ofBits 200 (y.getD · 0)
theorem field_eq : Fips202.sponge 1600 1088 onBits = Fips202.Fast.sponge 1600 1088 onBits := funext₂ fun _ _ =>
  Fips202.sponge_eq_fast (by omega) (by omega) (fun _ => by simp [onBits, Fips202.str]) ..
/-- One block of at most 167 bytes. -/
def windowTurbo (s : Str) : Str := (W4.ofNat (SpendWindowRules.turbo (num s) s.length 0x1F).toNat).bytes
def treeTurbo (s : Str) : Str := (sponge (fun a => l4 (QuadByteHash.p12 (a.take 21))) 168 0x1F s).take 32
def loggedTurbo (s : Str) : Str := (ByteValidator.H (s.map fun b => .ofNat 256 b.toNat)).map fun b => .ofNat b
section
open ByteValidator
/-- The logged validator's hash with the permutation on machine words. -/
def loggedChain : Nat → St → ByteValidator.Str → St
  | 0, a, _ => a
  | k + 1, a, s => loggedChain k (Fast.permF (absorb a s)) (s.drop 136)
theorem logged_eq : H = fun s => (List.range 8).flatMap fun i =>
    le 8 (loggedChain (s.length / 136 + 1) (.replicate 25 0) (Fast.pad s))[i]!.toNat := funext fun s => by
  have e (k a s) : (chain k a s).2 = loggedChain k a s := by
    induction k generalizing a s with
    | zero => rfl
    | succ k ih => rw [chain, loggedChain, ← ih, Fast.perm_fast]
  rw [H_lanes, ByteValidator.sponge, e, pad_eq_fast]
end

/-! SHA-256 -/
def poolSha : Str → Str := TransparentLane.sha256
def signerSha (s : Str) : Str := let o := SlhRows.Fast.sha256 (s.flatMap fun b => SlhRows.nb 8 b.toNat)
  (List.range 32).map fun i => .ofNat (SlhRows.toN ((o.drop (8 * i)).take 8))

def all : List (String × (Str → Str)) := [("ledgerHash", ledgerHash), ("keyFileHash", keyFileHash), ("keyFileKeyed", keyFileKeyed),
  ("keyFileDerive", keyFileDerive), ("proofKeyed", proofKeyed), ("headerKeyed", headerKeyed), ("childKeyed", childKeyed),
  ("updateKeyed", updateKeyed), ("towerHash", towerHash), ("towerWords", towerWords),
  ("towerKeyed", towerKeyed), ("validatorHash", validatorHash), ("validatorKeyed", validatorKeyed), ("validatorDerive", validatorDerive),
  ("runHash", runHash), ("runKeyed", runKeyed), ("towerChunk", towerChunk), ("leafKeyed", leafKeyed), ("cellKeyed", cellKeyed), ("leafDerive", leafDerive),
  ("cellDerive", cellDerive), ("chainSigner", chainSigner), ("byteSigner", byteSigner), ("primeSigner", primeSigner), ("signerSeed", signerSeed),
  ("validatorCall", validatorCall), ("terminalCall", terminalCall), ("primeCall", primeCall),
  ("ledgerSeek", ledgerSeek), ("keyFileSeek", keyFileSeek), ("proofSeek", proofSeek), ("towerSeek", towerSeek),
  ("registerSeek", registerSeek), ("slotSeek", slotSeek), ("runSeek", runSeek),
  ("validatorSeek", validatorSeek), ("terminalSeek", terminalSeek), ("primeSeek", primeSeek), ("registryKey", registryKey), ("towerBlock", towerBlock),
  ("terminalBlock", terminalBlock), ("validatorKey", validatorKey), ("shake128", shake128), ("shake256", shake256), ("validatorShake", validatorShake),
  ("validatorTurbo", validatorTurbo), ("treeTurbo", treeTurbo), ("loggedTurbo", loggedTurbo), ("poolSha", poolSha), ("signerSha", signerSha),
  ("childTurbo", childTurbo), ("trapdoorShake", trapdoorShake), ("wordSha3", wordSha3), ("authoritySha3", authoritySha3),
  ("ledgerTurbo", ledgerTurbo), ("windowTurbo", windowTurbo), ("fieldSponge", fieldSponge)]
end HashVectors
