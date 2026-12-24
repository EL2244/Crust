import Aggregate.Inner.Proof.BoolHalf.Adj
import Aggregate.Inner.Proof.BoolHalf.Defs
import Aggregate.Unregistered.Statement.Inner.Bool
/-! # The Boolean half of the inner proof for unregistered keys: true values and algebraic steps

This module defines, slot by slot, the true values behind the rounds of the zerocheck and of the linear check. It
follows the paragraph on the Boolean half in section 5 of specs/unregistered-keys.md, which amends
section 8 of specs/aggregate-inner-proof.md. A slot has 2^17 words and 4,096 steps, each step has sixteen generic
rows, and the steps t with t mod 128 < 120 hold a round of Keccak. Five statements at the end give the algebra that
the proof of the round errors uses. These definitions serve that proof alone. -/
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc)
open Aggregate.Iop.Inner.BoolProof (rowB rowv lam)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

/-- Bit `b` of word `j` of the slot words `z`, as an element of the field `E`. -/
abbrev zb {E : Type} [Field E] (z : ℕ → W) (j b : ℕ) : E := BoolProof.wb z j b

/-- The first step of call `u` of the permutation in a slot: 128 floor(u / 5) + 24 (u mod 5). Each block of 128 steps
holds five calls of 24 rounds. -/
def tAt (u : ℕ) : ℕ := 128 * (u / 5) + 24 * (u % 5)

/-- The input state of call `u` of the permutation in the circuit `c`, on the words `z`. Bit `s` of lane (x, y) is bit `s`
of the input expression with index 32 u + x + 5 y. -/
def inp (c : CCirc) (z : ℕ → W) (u : ℕ) : Zerocheck.St := fun x y s => rowB c z 1 (32 * u + (x + 5 * y)) s

/-- The state that the round at step `t` reads. If (t mod 128) mod 24 = 0, it is the input state of call 5 floor(t / 128)
+ floor((t mod 128) / 24). Otherwise it is the state that the words `z` hold at step t - 1. -/
def prev (c : CCirc) (z : ℕ → W) (t : ℕ) : Zerocheck.St :=
  if t % 128 % 24 = 0 then inp c z (5 * (t / 128) + t % 128 / 24) else state 12 z (t - 1)

/-- The bits at position `s` that the check reads at the two steps t = 2 th + b, for b = 0, 1. If t mod 128 < 120, `B`
holds `Zerocheck.lin` of the state `prev c z t`, `O` holds the state at step t, and `rc` holds the bits of the round
constant with index (t mod 128) mod 24, or false if `sel` is false; otherwise all three are false. The fields `a1`,
`b1`, `c1`, `a2`, `b2`, `c2` hold the six expressions of generic row 16 t + y, for y < 16. -/
def pb (c : CCirc) (sel : Bool) (z : ℕ → W) (th : ℕ) (s : Fin 64) : Chi.PairBits :=
  let g : ℕ → Fin 2 → Fin 16 → Bool := fun e b y => rowB c z 0 (8 * (16 * (2 * th + b) + y) + e) s
  { B := fun b y x => decide ((2 * th + b) % 128 < 120) && Zerocheck.lin (prev c z (2 * th + b)) x y s
    O := fun b y x => decide ((2 * th + b) % 128 < 120) && state 12 z (2 * th + b) x y s
    rc := fun b y x => decide ((2 * th + b) % 128 < 120) &&
      (sel && rcBit (RC.getD ((2 * th + b) % 128 % 24) 0) x y s)
    a1 := g 0, b1 := g 1, c1 := g 2, a2 := g 3, b2 := g 4, c2 := g 5 }

/-- Factor `k` of row `y` of step `t` at bit position `s`, as `Chi.rowP` computes it from the bits of the pair of steps
that holds `t`. The rows y < 5 are rows of the Keccak state, and the rows 16 <= y < 32 are the generic rows y - 16 of
the step. The value is zero for every other `y` and for s >= 64. -/
def fac {E : Type} [Field E] (A : E) (c : CCirc) (sel : Bool) (z : ℕ → W) (k : Fin 5) (t y s : ℕ) : E :=
  if hs : s < 64 then
    if h : y < 5 then
      Chi.rowP A (pb c sel z (t / 2) ⟨s, hs⟩) ⟨t % 2, Nat.mod_lt _ two_pos⟩ (.inl ⟨y, h⟩) k
    else if h : 16 ≤ y ∧ y < 32 then
      Chi.rowP A (pb c sel z (t / 2) ⟨s, hs⟩) ⟨t % 2, Nat.mod_lt _ two_pos⟩ (.inr ⟨y - 16, by omega⟩) k
    else 0
  else 0

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

/-- The five factors of slot `i` on the words `z`, as functions of step, row and bit position. They take the image of
`B.A` in `E` and the circuit `inSlot B.s i`. The round constants count exactly when `i < B.s`. -/
noncomputable def facAt (i : ℕ) (z : ℕ → W) : Fin 5 → ℕ → ℕ → ℕ → E :=
  fac (algebraMap K E B.A) (inSlot B.s i) (decide (i < B.s)) z

/-- The packed check of slot `i` at the steps 2 th and 2 th + 1 and at bit position `s`. It sums f0 f1 + f2 f3 + f4 over
the two steps 2 th + l and the rows y < 32, where f0 to f4 are the factors `facAt`. Each term has the weight eq(r0, l)
zk[y], with r0 = `B.r0` and zk = `B.zk`. -/
noncomputable def inner (i : ℕ) (z : ℕ → W) (th s : ℕ) : E :=
  ∑ l ∈ range 2, eqv 1 (fun _ => B.r0) l * ∑ y ∈ range 32, B.zk y *
    (facAt B i z 0 (2 * th + l) y s * facAt B i z 1 (2 * th + l) y s +
      facAt B i z 2 (2 * th + l) y s * facAt B i z 3 (2 * th + l) y s +
      facAt B i z 4 (2 * th + l) y s)

/-- The part of the linear check's claim that comes from the five factors of slot `i`. For k < 4, factor k at step t, row
y and bit position s has the weight a_k eq(zt, t) eq(zy, y) lag[s], where a is `D.al`. Factor 4 has the weight a_4
eq(rt, t) zk[y] lag[s]. -/
noncomputable def sides (i : ℕ) (z : ℕ → W) : E :=
  let side : Fin 5 → E := fun k => ∑ t ∈ range (2 ^ 12), eqv 12 D.zt t * ∑ y ∈ range (2 ^ 5),
    eqv 5 D.zy y * ∑ s ∈ range 64, D.lag s * facAt B i z k t y s
  D.al 0 * side 0 + D.al 1 * side 1 + D.al 2 * side 2 + D.al 3 * side 3 +
    D.al 4 * ∑ t ∈ range (2 ^ 12), eqv 12 D.rt t * ∑ y ∈ range (2 ^ 5),
      B.zk y * ∑ s ∈ range 64, D.lag s * facAt B i z 4 t y s

/-- The share of the sixteen generic rows 16 t + g of step `t` in the linear check's claim, where the step weighs `q₀` on
side 0 and `q₁` on side 1. On side 1, bit s of a1, b1, a2 and b2 takes a_0, a_1, ax a_2 and a_3, each times lag[s]
`q₁` eq(zy, 16 + g), with ax = `B.g 1`. On side 0, bit s of c1 and c2 takes 1 and ax, each times lag[s] a_4 `q₀` zk[16
+ g]. -/
noncomputable def genAt (c : CCirc) (z : ℕ → W) (q₀ q₁ : E) (t : ℕ) : E :=
  ∑ g : Fin 16, ∑ s : Fin 64, D.lag s *
    (q₁ * eqv 5 D.zy (16 + g) *
      (D.al 0 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 0) s) +
        D.al 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 1) s) +
        B.g 1 * D.al 2 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 3) s) +
        D.al 3 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 4) s)) +
      D.al 4 * q₀ * B.zk (16 + g) *
        (Chi.bit (rowB c z 0 (8 * (16 * t + g) + 2) s) +
          B.g 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 5) s)))

/-- The share of the input state of call `u` of the permutation in the linear check's claim, where the call's first step
weighs `q₀` on side 0 and `q₁` on side 1. It is a_4 `q₀` times `lam` of the input state under the lane weights
`B.wb0`, plus `q₁` times `lam` of that state under `B.wb1 D`. -/
noncomputable def unitAt (c : CCirc) (z : ℕ → W) (q₀ q₁ : E) (u : ℕ) : E :=
  D.al 4 * q₀ * lam D B.wb0 (inp c z u) + q₁ * lam D (B.wb1 D) (inp c z u)

/-- The share of all expressions of the circuit `c` in the linear check's claim. It sums `genAt` over the 2^12 steps and
`unitAt` over the 160 calls of the permutation. A step t weighs eq(rt, t) on side 0 and eq(zt, t) on side 1, and a
call takes the weights of its first step. -/
noncomputable def rowsT (c : CCirc) (z : ℕ → W) : E :=
  ∑ t ∈ range (2 ^ 12), genAt B D c z (eqv 12 D.rt t) (eqv 12 D.zt t) t +
    ∑ u ∈ range 160, unitAt B D c z (eqv 12 D.rt (tAt u)) (eqv 12 D.zt (tAt u)) u

/-- The point r_x on the steps for side `x`: `D.rt` for side 0 and `D.zt` for side 1. -/
def rOf (x : Fin 2) : ℕ → E := if x = 0 then D.rt else D.zt

/-- The multilinear extension of a table `T` on the 2^(tl + 11) columns of a circuit with 2^tl steps. It is taken at `own
tl p`, that circuit's column point within `p`. That point is qb of the specification for the block circuit (tl = 7)
and qs for the signature circuit (tl = 8). -/
def ownExt (tl : ℕ) (T : ℕ → E) (p : ℕ → E) : E := ∑ u ∈ range (2 ^ (tl + 11)), eqv (tl + 11) (own tl p) u * T u

/-- The weight that the terms of the expressions put on the column point `p`. It sums wb_x bs_x Tb + ws_x pi_x F Ts over
the 2^20 rows and the two sides x, with wb_x and ws_x taken at the bits of the row. Here Tb and Ts extend that row of
the tables of `blockCirc` and `sigCirc` to `p`, pi_x is `top` of r_x, and F is `top p`. -/
noncomputable def mat (p : ℕ → E) : E :=
  ∑ ρ ∈ range (2 ^ 20), ∑ x : Fin 2,
    (wb B D x (bitsOf ρ) * (bs (rOf D x) p * ownExt 7 (tOf E blockCirc ρ) p) +
      ws B D x (bitsOf ρ) * top (rOf D x) * (top p * ownExt 8 (tOf E sigCirc ρ) p))

/-- The weighted sum of the constants of the expressions. It sums wb_x (1 + pi_x) Kb + ws_x pi_x Ks over the 2^20 rows and
the two sides x, with wb_x and ws_x taken at the bits of the row. Here Kb and Ks are that row's constants in
`blockCirc` and `sigCirc`, and pi_x is `top` of r_x. -/
noncomputable def kon : E :=
  ∑ ρ ∈ range (2 ^ 20), ∑ x : Fin 2,
    (wb B D x (bitsOf ρ) * ((1 + top (rOf D x)) * kOf E blockCirc ρ) +
      ws B D x (bitsOf ρ) * top (rOf D x) * kOf E sigCirc ρ)

/-- Let `K` be a field with a basis `β` of 64 elements over `ZMod 2`, let `E` be an extension of `K` of characteristic 2,
and let `B` satisfy `Consts B β`. Then `B.f8` is injective on the numbers below 256, so the points of the univariate
skip differ. Also, the words `z` meet the circuit `inSlot B.s i` exactly when `inner B i z th s` is zero for all th <
2^11 and s < 64. -/
def InnerStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (B : Bool8 K E), Consts B β →
    Set.InjOn B.f8 (Set.Iio 256) ∧
    ∀ i z, (inSlot B.s i).check z ↔ ∀ th < 2 ^ 11, ∀ s < 64, inner B i z th s = 0

/-- Let `E` be an extension of `K` of characteristic 2, and let `B.A` be a root of x^8 + x^4 + x^3 + x + 1. Then `sides B
D i z` is a sum of three parts, for all draws `D`, slots `i` and words `z`. The first part sums bit b of word j over b
< 64 and j < 2^17, weighted by `rr B D` at the bits of 2^17 b + j. The second part is `rowsT` on the circuit `inSlot
B.s i`, and the third is `kr B D` if `i < B.s` and zero otherwise. So RR and Kr of the specification are the weights
on the states and on the constants of the rounds. -/
def StepStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)
    (i : ℕ) (z : ℕ → W), B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0 →
    sides B D i z =
      ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), rr B D (bitsOf (2 ^ 17 * b + j)) * zb z j b +
        rowsT B D (inSlot B.s i) z + (if i < B.s then 1 else 0) * kr B D

/-- Let `E` be an extension of `K` of characteristic 2, and let the words `z j` be zero for j >= 2^17. Then `rowsT` on the
circuit `inSlot B.s i` is a sum of two parts. The first part sums bit b of word j over b < 64 and j < 2^17, weighted
by `mat B D` at the bits of 2^17 b + j. The second part is `kon B D` if `i < B.s` and zero otherwise. So the
expressions of a slot reduce to the tables of the block circuit and of the signature circuit. -/
def SplitStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)
    (i : ℕ) (z : ℕ → W), (∀ j, 2 ^ 17 ≤ j → z j = 0) →
    rowsT B D (inSlot B.s i) z =
      ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), mat B D (bitsOf (2 ^ 17 * b + j)) * zb z j b +
        (if i < B.s then 1 else 0) * kon B D

/-- For every extension of fields `E` over `K` and all `B` and `D`, the closed forms of the weights are affine in each
coordinate, in the sense of `Front.AffOn`. This holds on the coordinates below 23 for `rr B D`, `mat B D`, each
`linkWeight q l` and each `sampleWeight B p1w`. It holds on the coordinates below 20 for `wb B D x` and `ws B D x` on
each side `x`. -/
def AffStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E),
    Front.AffOn (Set.Iio 23) (rr B D) ∧ Front.AffOn (Set.Iio 23) (mat B D) ∧
    (∀ x, Front.AffOn (Set.Iio 20) (wb B D x)) ∧ (∀ x, Front.AffOn (Set.Iio 20) (ws B D x)) ∧
    (∀ q (l : Link E), Front.AffOn (Set.Iio 23) (linkWeight q l)) ∧
    ∀ p1w, Front.AffOn (Set.Iio 23) (sampleWeight B p1w)

/-- Let `E` be an extension of `K` of characteristic 2, and let the basis `β` of `K` over `ZMod 2` be the powers 0 to 63
of `B.x`. The statement makes three claims on slot `i` of a table `a`, which match the five carried claims with the
weights that make up known in the specification. For j < 2^17, bit b of the slot's word j in the basis `β` equals `zb`
of `words β n lr0 a i` at j and b. For each of the four links `q` and each `l`, the sum of the bits of the 2^(`linkLen
q`) words from `linkBase q` on under the weights `l.wt` equals the sum of all the slot's bits under `linkWeight q l`,
taken at the bits of 2^17 b + j. For each point `p1w`, the extension of the slot's 2^17 words at `p1w` equals the sum
of all the slot's bits under `sampleWeight B p1w`, taken at the same points. -/
def CarriedStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (B : Bool8 K E) (n lr0 : ℕ) (a : Tab K) (i : ℕ),
    (∀ z, β z = B.x ^ (z : ℕ)) →
    (∀ j < 2 ^ 17, ∀ b : Fin 64, (bitE β (slot n lr0 a i j) b : E) = zb (words β n lr0 a i) j b) ∧
    (∀ (q : Fin 4) (l : Link E),
      ∑ j ∈ range (2 ^ linkLen q), ∑ b : Fin 64, l.wt b j * bitE β (slot n lr0 a i (linkBase q + j)) b =
        ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17),
          linkWeight q l (bitsOf (2 ^ 17 * b + j)) * zb (words β n lr0 a i) j b) ∧
    ∀ p1w : ℕ → E, ∑ j ∈ range (2 ^ 17), eqv 17 p1w j * algebraMap K E (slot n lr0 a i j) =
      ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17),
        sampleWeight B p1w (bitsOf (2 ^ 17 * b + j)) * zb (words β n lr0 a i) j b

end Aggregate.Iop.Inner.Any.BoolK
