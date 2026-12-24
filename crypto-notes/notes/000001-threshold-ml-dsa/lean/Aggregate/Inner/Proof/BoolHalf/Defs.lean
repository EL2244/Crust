import Aggregate.Circuit.Proof.Chi.Check
import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Outer.Proof.Constraints.Aff
/-! # The Boolean half of the inner proof: true values behind the rounds

This module defines, for one slot with words `z` and a slot circuit, the bits and row values that the Boolean half of
the inner proof (section 8 of specs/aggregate-inner-proof.md) checks. The function `fac` gives the five factors of
each row of the zerocheck, built from the bits of the slot. Five statements at the end state the algebra on which the
proof of the rounds rests: the value of a table row, the equivalence of the packed check with the circuit, the weights
of the linear check, their affinity in each coordinate, and the carried claims. -/
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

/-- `wb z j b` is bit `b` of the slot word `z j`, counted from the lowest bit and read as 0 or 1 in the field `E`. It is 0
for a position `b` past the width of the word. -/
def wb {E : Type} [Field E] (z : ℕ → W) (j b : ℕ) : E := Chi.bit ((z j).getLsbD b)

def rowB (c : CCirc) (z : ℕ → W) (cr idx b : ℕ) : Bool := ((exprAt c cr idx).eval z).getLsbD b

def rowv {E : Type} [Field E] (c : CCirc) (z : ℕ → W) (ρ : ℕ) : E :=
  Chi.bit (rowB c z (ρ / 64 % 2) (ρ / 128) (ρ % 64))

def prev (c : CCirc) (z : ℕ → W) (t : ℕ) : Zerocheck.St :=
  if t % 24 = 0 then fun x y s => rowB c z 1 (32 * (t / 24) + (x + 5 * y)) s else state 8 z (t - 1)

def pb (c : CCirc) (sel : Bool) (z : ℕ → W) (th : ℕ) (s : Fin 64) : Chi.PairBits :=
  let g : ℕ → Fin 2 → Fin 16 → Bool := fun e b y =>
    decide (2 * th + b < 64) && rowB c z 0 (8 * (16 * (2 * th + b) + y) + e) s
  { B := fun b y x => decide (2 * th + b < 240) && Zerocheck.lin (prev c z (2 * th + b)) x y s
    O := fun b y x => decide (2 * th + b < 240) && state 8 z (2 * th + b) x y s
    rc := fun b y x => decide (2 * th + b < 240) &&
      (sel && rcBit (RC.getD ((2 * th + b) % 24) 0) x y s)
    a1 := g 0, b1 := g 1, c1 := g 2, a2 := g 3, b2 := g 4, c2 := g 5 }

def fac {E : Type} [Field E] (A : E) (c : CCirc) (sel : Bool) (z : ℕ → W) (k : Fin 5)
    (t y s : ℕ) : E :=
  if hs : s < 64 then
    if h : y < 5 then
      Chi.rowP A (pb c sel z (t / 2) ⟨s, hs⟩) ⟨t % 2, Nat.mod_lt _ two_pos⟩ (.inl ⟨y, h⟩) k
    else if h : 16 ≤ y ∧ y < 32 then
      Chi.rowP A (pb c sel z (t / 2) ⟨s, hs⟩) ⟨t % 2, Nat.mod_lt _ two_pos⟩ (.inr ⟨y - 16, by omega⟩) k
    else 0
  else 0

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E)

noncomputable def facAt (i : ℕ) (z : ℕ → W) : Fin 5 → ℕ → ℕ → ℕ → E :=
  fac (algebraMap K E B.A) (B.inSlot i) (decide (i < B.s)) z

noncomputable def inner (i : ℕ) (z : ℕ → W) (th s : ℕ) : E :=
  ∑ l ∈ range 2, eqv 1 (fun _ => B.r0) l * ∑ y ∈ range 32, B.zk y *
    (facAt B i z 0 (2 * th + l) y s * facAt B i z 1 (2 * th + l) y s +
      facAt B i z 2 (2 * th + l) y s * facAt B i z 3 (2 * th + l) y s +
      facAt B i z 4 (2 * th + l) y s)

def RowStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (i : ℕ)
    (z : ℕ → W) (ρ : ℕ), Form B.c → (∀ j, 2 ^ 13 ≤ j → z j = 0) → ρ < 2 ^ 20 →
    (rowv (B.inSlot i) z ρ : E) =
      ∑ j ∈ range (2 ^ 13), ∑ b ∈ range 64, slotTable E B.c ρ (64 * j + b) * wb z j b +
        (if i < B.s then 1 else 0) * slotTable E B.c ρ (2 ^ 19) + msgAt (B.msg i) (bitsOf ρ)

def InnerStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (B : Bool8 K E), B.Ok β →
    Set.InjOn B.f8 (Set.Iio 256) ∧
    ∀ i z, (B.inSlot i).check z ↔ ∀ th < 128, ∀ s < 64, inner B i z th s = 0

def LinStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)
    (i : ℕ) (z : ℕ → W), B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0 →
    let side : Fin 5 → E := fun k => ∑ t ∈ range (2 ^ 8), eqv 8 D.zt t * ∑ y ∈ range (2 ^ 5),
      eqv 5 D.zy y * ∑ s ∈ range 64, D.lag s * facAt B i z k t y s
    D.al 0 * side 0 + D.al 1 * side 1 + D.al 2 * side 2 + D.al 3 * side 3 +
      D.al 4 * ∑ t ∈ range (2 ^ 8), eqv 8 D.rt t * ∑ y ∈ range (2 ^ 5),
        B.zk y * ∑ s ∈ range 64, D.lag s * facAt B i z 4 t y s =
    ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), B.rr D (bitsOf (2 ^ 13 * b + j)) * wb z j b +
      ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * rowv (B.inSlot i) z ρ +
      (if i < B.s then 1 else 0) * B.kr D

def AffStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E),
    Front.AffOn (Set.Iio 19) (B.rr D) ∧ Front.AffOn (Set.Iio 20) (B.wrow D) ∧
    (∀ logLen ≤ 13, ∀ l : Link E, Front.AffOn (Set.Iio 19) (Bool8.linkWeight logLen l)) ∧
    (∀ p1w, Front.AffOn (Set.Iio 19) (B.sampleWeight p1w)) ∧
    ∀ w, Front.AffOn (Set.Iio 20) (msgAt (E := E) w)

def CarriedStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (B : Bool8 K E) (n lr0 : ℕ) (a : Tab K) (i : ℕ),
    (∀ z, β z = B.x ^ (z : ℕ)) →
    (∀ j < 2 ^ 13, ∀ b : Fin 64, (bitE β (slot n lr0 a i j) b : E) = wb (words β n lr0 a i) j b) ∧
    (∀ logLen ≤ 10, ∀ l : Link E,
      ∑ j ∈ range (2 ^ logLen), ∑ b : Fin 64, l.wt b j * bitE β (slot n lr0 a i (7168 + j)) b =
        ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13),
          Bool8.linkWeight logLen l (bitsOf (2 ^ 13 * b + j)) * wb (words β n lr0 a i) j b) ∧
    ∀ p1w : ℕ → E, ∑ j ∈ range (2 ^ 13), eqv 13 p1w j * algebraMap K E (slot n lr0 a i j) =
      ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13),
        B.sampleWeight p1w (bitsOf (2 ^ 13 * b + j)) * wb (words β n lr0 a i) j b

end Aggregate.Iop.Inner.BoolProof
