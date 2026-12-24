import MoulinCores.Statement.Vault
import SeedEngine.Statement.Points
import Common.Tools.Mean

/-! # Serac on messages: rings, points and terms

After a pass each signer holds points of degree `f` of the outputs of a batch and of the key. A value and the points of the `f` holders
`C⁺` fix all points, and the adversary names those of `C⁺`. In the second kind Release tests four *wires*, each in a ring `Λ t`. In the first
kind tags check the first two, and Release tests the others. This file defines these rings, the weighted points that a signer sends, and
the wires.

The protocol of proofs/serac.md holds points in a small ring and checks in a larger one. Here points lie in the larger ring, and that protocol is the case in
which positions and named points lie in the smaller one. Each value lies in a *slot* that the adversary names with its points. With one
slot at 0 this is plain Shamir sharing. A slot here is a position of the sharing, and not the slot of a block in `Profile`. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical

/-- The four wires of Release: the top, the low part, `Δ₁` and `Δ'`. The name `pass` is for the verdict `b(D) = 1`, and not for the pass of a batch. -/
inductive Tested | top | low | mask | pass
instance : Fintype Tested := ⟨{.top, .low, .mask, .pass}, fun t => by cases t <;> simp⟩

/-- The rings of a profile. A place of the top is held as `digits` values in `Digit`: four bits, or one value modulo 16. In the first three rings `up`
reads a value as an element, and `pr` takes an element back to what is sent. -/
structure Rings (p : Profile) where
  (Slot Digit Weights : Type) (digits : ℕ)
  Λ : Tested → Type
  [ring : ∀ t, CommRing (Λ t)] [fin : ∀ t, Fintype (Λ t)] [group : AddCommGroup Digit] [few : Fintype Digit]
  [slots : Inhabited Slot] [weights : Fintype Weights] [some : Nonempty Weights]
  pts : ∀ t, Points p.Party (Λ t)
  slot : ∀ t, Slot → Λ t
  split : ZMod 16 → Fin digits → Digit
  (upTop : Digit → Λ .top) (prTop : Λ .top →+ Digit)
  (upLow : Fq →+* Λ .low) (prLow : Λ .low →+ Fq)
  (upMask : Fp →+* Λ .mask) (prMask : Λ .mask →+ Fp)
  /-- The weights `χ` and `χ'` that a value of the hash gives. In the first kind they are the tag keys of a signer. -/
  (weighTop : Weights → Place × Fin digits → Λ .top) (weighLow : Weights → Place → Λ .low)
  /-- The `f + 1` keepers. -/
  keeper : p.Crew → Fin (p.f + 1) ↪ p.Party
attribute [instance] Rings.ring Rings.fin Rings.group Rings.few Rings.slots Rings.weights Rings.some

variable {p : Profile} (R : Rings p)
namespace Rings
/-- The premises of the second kind on the profile, the keepers and the rings, with the error `ε`. The rings of proofs/serac.md and proofs/cores.md meet them at
`ε = 2^-252`, led by `q^-11` (`Witness/Wire/Rings`). -/
structure Ok (ε : ℝ) : Prop where
  /-- The second kind. -/
  majority : 2 * p.f + 1 ≤ p.T
  /-- Keepers are signers. -/
  keepers : ∀ c n, R.keeper c n ∈ p.signers c
  /-- A slot differs from the position of each holder by a unit. -/
  slots : ∀ t s, (R.pts t).Slot (R.slot t s)
  /-- The digits fix the value. -/
  split : Injective R.split
  /-- `pr` undoes `up`. -/
  back : (∀ d, R.prTop (R.upTop d) = d) ∧ (∀ v, R.prLow (R.upLow v) = v) ∧ ∀ v, R.prMask (R.upMask v) = v
  /-- A nonzero wire times a uniform blind takes no value with a chance over `ε`. -/
  large : ∀ t (w y : R.Λ t), w ≠ 0 → mean (unif (R.Λ t)) (fun b => ind (b * w = y)) ≤ .ofReal ε
  /-- With `large`, a uniform key is guessed with a chance of at most `ε`. -/
  one : ∀ t, (1 : R.Λ t) ≠ 0
  /-- The weights take a false top or a false low part to zero with a chance of at most `ε`. -/
  top : ∀ d d' : Place × Fin R.digits → R.Digit, d ≠ d' →
    mean (unif R.Weights) (fun χ => ind (∑ e, R.weighTop χ e * (R.upTop (d e) - R.upTop (d' e)) = 0)) ≤ .ofReal ε
  low : ∀ δ : Vec 6 Fq, δ ≠ 0 → mean (unif R.Weights) (fun χ => ind (∑ i, R.weighLow χ i * R.upLow (δ i) = 0)) ≤ .ofReal ε

/-- The slot of a value, and the points that the adversary names. Only those of `C⁺` are read. -/
abbrev Held (t : Tested) := R.Slot × (p.Party → R.Λ t)
/-- One entry for each shared value that the steps after the message read: `top` for the digits of `W`, `point` for the value `x` on cores (`x'` in
proofs/serac.md, where `x` is the nonce), the key, `product` for `û`, `gamma` for `Γ` on 256 places (the 128 of that file are the case of points with the
symmetry of `Γ`), `mask` for `r̂`, and the cell bits. -/
structure Outputs (F : Tested → Type) where
  top : Place × Fin R.digits → F .top
  point : Place → F .low
  s₁ : Fin (5 * 256) → F .low
  s₂ : Place → F .low
  (product gamma : Fin 256 → F .mask)
  mask : F .mask
  cells : Fin 64 → F .pass
/-- The values. -/
abbrev Values := R.Outputs R.Λ
/-- The slots and the named points. -/
abbrev Holds := R.Outputs R.Held
instance : Zero R.Values := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One R.Values := ⟨⟨1, 1, 1, 1, 1, 1, 1, 1⟩⟩
instance (t : Tested) : Inhabited (R.Held t) := ⟨(default, 0)⟩
instance : Inhabited R.Holds := ⟨⟨default, default, default, default, default, default, default, default⟩⟩
variable {R}
/-- Applies `g` to each entry of `h` with its value. -/
def Outputs.zip (h : R.Holds) (v : R.Values) (g : ∀ t, R.Held t → R.Λ t → R.Λ t) : R.Values :=
  ⟨fun e => g _ (h.top e) (v.top e), fun i => g _ (h.point i) (v.point i), fun i => g _ (h.s₁ i) (v.s₁ i), fun i => g _ (h.s₂ i) (v.s₂ i),
    fun i => g _ (h.product i) (v.product i), fun i => g _ (h.gamma i) (v.gamma i), g _ h.mask v.mask, fun c => g _ (h.cells c) (v.cells c)⟩

/-! ## Linear forms in the outputs. They serve values and weighted points alike. -/
/-- `x - 16 c s₂`. -/
def Outputs.low (o : R.Values) (c : Chal) : Vec 6 (R.Λ .low) := o.point - 16 * scale (n := 6) c o.s₂
/-- `T(c) + r̂`. -/
def Outputs.masked (o : R.Values) (c : Chal) : R.Λ .mask :=
  ∑ i, c i * o.product i + gain p.k * ∑ i, (mul c (conj c) i : ℤ) * o.gamma i + o.mask
/-- `b(D)`. -/
def Outputs.passes (o : R.Values) (D : Fp) : R.Λ .pass := ∑ c : Fin 64 with (c.val - firstCell p.k D) % 64 ≤ 32, o.cells c
/-- `c s₁`, as it is sent. -/
def Outputs.shift (o : R.Values) (c : Chal) : Vec 5 Fq := fun i => R.prLow (scale (n := 5) c o.s₁ i)
variable (R)
/-- The digits of `W = w₁ - ⌊J/2^(r - 4)⌋`, where `lead` is the public part. -/
def digitsOf (lead w : High) (e : Place × Fin R.digits) : R.Digit := R.split (w e.1 - lead e.1) e.2
/-- The four wires on a view, where `one` holds the constant 1 in the slot of each entry. In proofs/serac.md the last ring has characteristic
2, where `1 - b` is `1 + b`. -/
def wires (χ : R.Weights) (lead : High) (v : View) (o one : R.Values) : ∀ t, R.Λ t
  | .top => ∑ e, R.weighTop χ e * (o.top e - R.upTop (R.digitsOf lead v.top e) * one.top e)
  | .low => ∑ i, R.weighLow χ i * (o.low v.chal i - R.upLow (v.low i) * one.point i)
  | .mask => o.masked v.chal - R.upMask v.mask * one.mask
  | .pass => one.cells 0 - o.passes v.mask

/-! ## What a signer computes from its points -/
variable (C' : Finset p.Party)
/-- The point of `j` of the value `v`. -/
def pointOf (j : p.Party) (t : Tested) (h : R.Held t) (v : R.Λ t) : R.Λ t := (R.pts t).fill (R.slot t h.1) C' v h.2 j
/-- The weighted points of `j` among the senders `O`. -/
def weighted (O : Finset p.Party) (j : p.Party) (h : R.Holds) (v : R.Values) : R.Values :=
  h.zip v fun t h v => (R.pts t).weight (R.slot t h.1) O j * R.pointOf C' j t h v
/-- For each wire and keeper the hidden values of a key and a blind. -/
abbrev Secrets := ∀ t, Fin (p.f + 1) → R.Λ t × R.Λ t
/-- For each wire and keeper what the adversary names: the key, which counts if the keeper lies in `C⁺`, the points of the key, and the points
of the blind in each slot. -/
abbrev Marks := ∀ t, Fin (p.f + 1) → R.Λ t × R.Held t × (R.Slot → p.Party → R.Λ t)
/-- The four keys of a keeper. -/
def keys (c : p.Crew) (s : R.Secrets) (m : R.Marks) (n : Fin (p.f + 1)) (t : Tested) : R.Λ t :=
  if R.keeper c n ∈ C' then (m t n).1 else (s t n).1
/-- The weighted point of `j` of key plus blind times wire, for each wire and keeper. A wire is a sum of outputs with public factors. So `j`
multiplies its point of each output by its point of the blind in the slot of this output and by its weight there, and sums these products
with the factors of the wire. -/
def blinded (c : p.Crew) (s : R.Secrets) (m : R.Marks) (χ : R.Weights) (lead : High) (v : View) (h : R.Holds) (o : R.Values)
    (j : p.Party) (t : Tested) (n : Fin (p.f + 1)) : R.Λ t :=
  let L (t : Tested) (a : R.Slot) := (R.pts t).weight (R.slot t a) (p.signers c) j
  let blind (t : Tested) (a : R.Slot) := L t a * R.pointOf C' j t (a, (m t n).2.2 a) (s t n).2
  L t (m t n).2.1.1 * R.pointOf C' j t (m t n).2.1 (R.keys C' c s m n t) +
    R.wires χ lead v (h.zip o fun t h x => blind t h.1 * R.pointOf C' j t h x) (h.zip 1 fun t h _ => blind t h.1) t
end Rings

end MoulinCores.Wire
