import Moulin.Statement.Size
import MoulinTracked.Statement.Rejection
/-! # A nonce with its signing constants

The signing layer of `Moulin` reads its nonce in four places: the block, the thresholds of the noise `E`, which follow the variance, the window of
the accept bit, and the widths of the dither. A kit names these. All else, from the key to the offsets, is that of `Moulin.Statement`. -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Finset Classical

/-- A block has a public part and a secret part and serves `m` attempts. The scales and lifts are those of `size`. -/
class Kit where
  (Pub Sec : Type)
  [finPub : Fintype Pub] [finSec : Fintype Sec] [nePub : Nonempty Pub] [neSec : Nonempty Sec]
  [msPub : MeasurableSpace Pub] [dmPub : DiscreteMeasurableSpace Pub]
  m : ℕ
  source : Rejection.Source Pub Sec m
  threshold : Fin 13 → ℕ
  size : Size
  (lo hi : ℕ) (d₁ d₂ : ℕ × ℕ)
attribute [instance_reducible, instance] Kit.finPub Kit.finSec Kit.msPub
attribute [instance] Kit.nePub Kit.neSec Kit.dmPub
variable [K : Kit]
/-- The row of `size` with the kit's window and dithers. Its bound `B` is not read. -/
def row : Row := { K.size.row with lo := K.lo, hi := K.hi, d₁ := K.d₁, d₂ := K.d₂ }
/-- The attempts of a block. -/
abbrev Slot := Fin K.m
/-- The noise `E` of `Moulin.Coin.E`, at the kit's thresholds. -/
def noise (u : Coin) : ℕ :=
  let below (i : Fin 12) (k : Fin 13) : ℕ := if (u.1 i).val < K.threshold k then 1 else 0
  ∑ i : Fin 11, 2 ^ (31 + i.val) * below i.castSucc (i.castLE (by decide)) + 2 ^ 42 * (below 11 11 + below 11 12) +
    ∑ j, 2 ^ (j.val % 31) * (u.2 j).toNat
/-- The constant of `Moulin.density`, at the kit's variance. -/
def density : ℝ :=
  let lam : ℝ := 1 / (6 * K.source.variance); let top := Real.exp (-(lam * 2 ^ 42))
  (∏ i : Fin 11, (1 - 1 / (1 + Real.exp (lam * 2 ^ (31 + i.val))))) * (1 / (1 + top + top ^ 2)) *
    ((∑ n : Fin (2 ^ 31), Real.exp (lam * n.val)) / 2 ^ 31) ^ 4 / 2 ^ 31
/-- `p₀(v)`, the public probability of acceptance. It reads no key. -/
def publicChance (v : Fp) : ℝ :=
  density * ∑ y : Fp with Accepts row v (v - y), Real.exp (-(y.val : ℝ) / (6 * K.source.variance))

/-! ## Three kits -/
/-- Lines in 18 directions. The dithers are those of the row for up to 40 signers. -/
@[reducible] def lines18 : Kit where
  Pub := Lines.p18.Public
  Sec := Lines.p18.Secret
  dmPub := ⟨fun s => s.toFinite.measurableSet⟩
  m := 238
  source := Rejection.source18
  threshold := ![35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762,
    33497135030854, 31817640115096, 28512002006738, 22302893581649, 14593915081228, 2585452528077]
  size := .small
  lo := 1348691429588
  hi := 10692616742653
  d₁ := (20, 715 * 2 ^ 44)
  d₂ := (19, 925 * 2 ^ 41)
/-- Lines in 35 directions, with wider dithers, which are meant to be split among several honest parties. -/
@[reducible] def lines35 : Kit where
  Pub := Lines.p35.Public
  Sec := Lines.p35.Secret
  dmPub := ⟨fun s => s.toFinite.measurableSet⟩
  m := 240
  source := Rejection.source35
  threshold := ![35169901046125, 35155430008313, 35126487966962, 35068604158426, 34952838734651, 34721325432219, 34258439147933,
    33333787853718, 31493414357675, 27882808206866, 21184173587000, 12685793914977, 1985080093353]
  size := .small
  lo := 1288059903825
  hi := 10805795590743
  d₁ := (20, 506 * 2 ^ 45)
  d₂ := (19, 505 * 2 ^ 43)
/-- The nonce of four attempts, with no public part, at either size. -/
@[reducible] def four (k : Size) : Kit where
  Pub := Unit
  Sec := Block
  m := 4
  source := ⟨fun _ => Block.nonce, variance, 160⟩
  threshold := threshold
  size := k
  lo := k.row.lo
  hi := k.row.hi
  d₁ := k.row.d₁
  d₂ := k.row.d₂
end MoulinTracked.Signer
