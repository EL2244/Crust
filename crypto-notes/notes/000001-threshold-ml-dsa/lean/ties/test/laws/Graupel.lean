import Refine.GraupelReshare.Statement.Sha
/-! Prints values of the model on fixed inputs. The file code/graupel/core/laws/values.txt holds them, and tests/laws.rs
tests its own copy of these definitions against them. -/
open Graupel

/-- Value n of a fixed sequence below 2 ^ 16. -/
def mixed (n : ℕ) : ℕ := (n * n * 40503 + n * 2654435761 + 12345) % 2 ^ 32 / 2 ^ 16
def residuesAt (i r a : ℕ) : ZP := mixed (15360 * i + 256 * r + a)
def block : PlainBlock := fun j t π =>
  stepMaps π (residuesAt (2 * π) j.1 (slotPosition j.2 t), residuesAt (2 * π + 1) j.1 (slotPosition j.2 t))
def seed : GeneratorSeed := fun b r a => (mixed (15360 * b + 256 * r + a), mixed (50000 + 15360 * b + 256 * r + a))
def streams : Streams := fun i g r a =>
  let n := 256 * (48 * (8 * i.val + g.val) + r.val) + a.val
  (mixed n, mixed (800000 + n))
def parts : Parts := fun p k => (mixed (15360 * p + k) : ℤ) - 2 ^ 15
def small (first : ℕ) : Common.Pair :=
  (fun i => (mixed (first + i) % 9 : ℤ) - 4, fun i => (mixed (first + 1280 + i) % 9 : ℤ) - 4)
def text (n first : ℕ) : Common.Bytes := (List.range n).map fun k => .ofNat 256 (mixed (first + k))
/-- The opened value of rejectionTest, from its parts. -/
def opened (noise ratio : ℤ) (bits : ℕ) : Fin P4 := modP4 (noise + ratio + mask bits + 7661000000)
example b k c s γ : (rejectionTest b k c s γ).1 = opened (exponentialNoise b k) (logRatio (nonce b k) c s γ) (maskBits b k) := rfl
def line (title : String) (values : List ℤ) : IO Unit := IO.println (title ++ " " ++ " ".intercalate (values.map toString))
def digest (title : String) (x : Common.Bytes) : IO Unit := line title ((Fips204.Keccak.sha3 64 x).map fun b => (b.val : ℤ))

def main : IO Unit := do
  line "maps" ((List.range 769).flatMap fun φ => [step0 φ, step1 φ, quarter φ])
  line "slots" ([(0, 0), (37, 200)].flatMap fun (x : Fin 60 × Fin 256) =>
    let y := FieldP2.toSlot (slotValue (spotOf x.1 x.2).1 (spotOf x.1 x.2).2 parts)
    [y.1.val, y.2.val])
  line "residues" ([(0, 0, 0), (3, 21, 127), (7, 59, 250)].map fun (x : Fin 8 × Fin 60 × Fin 256) =>
    (residue seed streams x.1 x.2.1 x.2.2).val)
  line "nonces" ((List.finRange 7).flatMap fun k => (List.finRange 11).map fun j =>
    nonceCoefficient block k j (.ofNat 256 (37 * k + 23 * j)))
  line "masks" ((List.finRange 7).flatMap fun k => [maskBits block k, mask (maskBits block k)])
  line "noise" ((List.finRange 7).map (exponentialNoise block))
  line "ratio" [logRatio (small 0) (fun i => (mixed (9000 + i) % 3 : ℤ) - 1) (small 3000) fun i => mixed (9500 + i)]
  line "opened" ((List.range 8).map fun n => (opened (mixed n * 2 ^ 22) (-(mixed (n + 8) * 2 ^ 24)) (mixed (n + 16) % 4096)).val)
  line "windows" ((List.range 32).flatMap fun cell => (List.finRange 32).map fun g => (window (128 * cell + 77) g).toNat)
  digest "table" (Refine.GraupelReshare.Sha.tableString (text 128 0))
  digest "block" (Refine.Graupel.Sha.outer [(text 40 0, text 33 50), (text 0 0, text 300 100)] (text 24 500))
