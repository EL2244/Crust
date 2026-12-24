import Pingo.Relation.Statement.Equations

/-! # A test vector of the claim: the inputs

The inputs and the three values are those of the unit test of `X`, `Y` and `Z` in the Rust code of the relation. Entries and weights
are given by their places, so the test also reads the order of the entries and of the weights. A vector is read as a
polynomial at 3, modulo the prime. -/
noncomputable section
namespace Pingo.Relation.Witness.Vector
open Finset Coin

/-- The row 7 of 10 with four active signers. -/
def row : Row :=
  ⟨.ramp, 7, 10, 3, 4, 117500, 20750, 845, 160, 14, 511318, 591, 2807, 5632, 12161510283153236263, 15762766351191869321, 51⟩

def entry (i : ℕ) : ℤ := (1 - 2 * (i % 2 : ℕ)) * ((i * i + 1) * 3 ^ (i % 40) : ℕ)

def shared : Shared ℤ :=
  ⟨fun t => (7 * t.val * t.val : ℕ) - 900, fun e => entry e.index, fun e => entry e.index, fun l => (5 * l.val + 2 : ℕ)⟩

/-- The challenge has its coefficient `e` at the place `5 e + (e mod 3)`, for `e < 49`. -/
def pub : Public where
  c k := if k.val < 245 ∧ k.val % 5 = k.val / 5 % 3 then (if k.val % 5 = 0 then -1 else 1) else 0
  matrix i t := ((i.val * t.val * 31 + 7 * i.val + t.val) % 2 ^ 25 : ℕ) - 2 ^ 24
  shift := 123456789
  sent := 4321

def weights (ρ : Rule) : ℤ := ((ρ.index + 2) ^ 50 : ℕ)

def read (v : List ℤ) : ℤ := v.foldr (fun a s => (s * 3 + a) % (2 ^ 255 - 19)) 0

/-- The coefficients of `κ c`, at 24 bits each. -/
def kc (k : Fin 256) : ℤ := ((0x7f2fbd80b0dc8231fb81f6ac81bb6b8180388145137f4d807d55ed7d1ac87e9c11801d5a7fe2357fa71e7f6c157f311a80b2a982345481f9ad81bf308184dd814ab47f54397d5dda7d24057ea6ba80298b7ff00a7fb6b37f7d867f448380c826824c018213a681db9181a3c2816c397f787a7d84f37d4e127ed3d78059d480239b7feda87fb7fb7f82948109ef82919e825d3382292a81f58381c23e7fd2df7de3d47db18b7f3c0480c6d18095848064998034108003e98190a0831dc782eef082c0978292bc82655f807c047e93197e670c7ff7dd81891e815e61813422810a6180e11e8274d584091883e17983ba74839409836e38818c857fab5e7f8731811ffe82b9578296ce8274df82538a8232cf83cf2a856c2d854d6a852f5d85120684f565831cfe81453f812a9682cd03847018845767843f6c84282784119885b83b875fa2874b5f8737ee87254f87138285460b8379588369d785178886c5fd86b8c886ac6586a0d48696158848a489fc1389f3f489ecc389e68089e12b882048866045865d90865bad865a9c865a5d865af0865c55865e8c866195866570866a1d866f9c8675ed867d10868505884a488a106b8a1b00886a0786b9ee86c72386d52a86e40386f3ae8547af839c7483ae6b83c11883d47b83e89485b9df878bee87a25385fd0e84588d84713e848aa584a4c284bf95831ea2817e57819b2281b88781d68681f51f83d0ce85ad2585cdb68432818297f482ba7d82dda083015d8325b4818e297ff72a801d2580439e806a9580920a827679845b7484848d82f1c4815f87818a4481b57f81e138820d6f807da87eee517f1bd87f49c17f780c7fa6b9819244837e3f83ae3c82223b8096aa80c7f780f9a6812bb7815e2a7fd4837e4b307e7e9f7eb2547ee64f7f1a90810b9382fcea83322781ab4a8024c1805afa80917980c83e80ff497f7a1e7df52b7e2cde7e64bb7e9cc27ed4f380c9ca82bed982f7b28174557ff130802ab180645c809e3180d8307f55dd7dd3a67e0df97e485a7e82c97ebd4680b44d82ab7082e6418164c07fe35b801e808059b38094f4 >>> (24 * k.val)) % 2 ^ 24 : ℕ) - 2 ^ 23

theorem kc_eq : shared.kc pub = kc := funext (by decide +kernel)

end Pingo.Relation.Witness.Vector
