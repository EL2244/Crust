import GyreHelped.Engine.Statement.Check
import GyreHelped.Engine.Statement.Circuit
import GyreHelped.Statement.Layer
import GyreHelped.Witness.Lock
import Gyre.Circuit.Statement
/-! # Key generation in helped Gyre's engine: the key circuit, the products and the test of form

Key generation runs two batches on all `M` helpers with **one lane**, so a held value is a point of a sharing of degree `h`
(`D₀ = h` when `κ = 1`), and the value of a sharing is its value at 0, the one lane. Before the first batch each holder `i`
deals its lasting key `Kᵢ` (a vector of `ℓ` elements of the lock field `F`, dealt by its coordinates over `ℤ/q`) and each helper
deals a *blind* of sixteen values, each in two *forms*: a *share*, of degree `h` with the value at 0, and at each *level* `κ'` a
polynomial of degree `κ' + h - 1` that takes the value at each of the first `κ'` lanes `0, -1, …, -(κ' - 1)`. Signing hands off
tags that helpers compute from the level form, so the two forms must carry the same key. A level is named by its count of lanes
`κ'`. How the dealings reach the helpers is the dealing's part of the engine; this file says what a helper does with its points.

**Batch 1: the key** (`circuit`). It draws `s₁` and `s₂` with the distribution of FIPS 204 for ML-DSA-65 and the 32 bytes of the
seed `ρ`, in two rounds. A *bit* is `(1 + a/β)/2` for a uniform `a` whose square opens, with `β` the root of that square in
`[0, (q - 1)/2]`. A *trit* keeps `t²` for a uniform `t` and opens `t³`; with `r` the inverse of `(t³)^1862315`, a cube root of `t³`,
the value `(r t - r² t²)/1898495` lies in `{-1, 0, 1}` and is uniform, since `1898495² = -3`. Coefficient `c` of the key is
`3 t_{2c} + t_{2c+1}`, uniform on `[-4, 4]`. Draws whose opened value is 0 are skipped, and 8 spare draws of each kind stand in for
them. An opened value that is no square or no cube, or spares that run out, leave the circuit with no result (*void*); round 2
runs all the same. The circuit also keeps 16 random sharings unopened, for the coin of the test of form. Its tape lists the
fresh values first (264 for bits, 5,640 for trits, 16 for the coin) and then the masks of the 5,640 kept squares, 11,560 random
sharings in all, and it asks 11,544 shows.

**The test of form** (`formPlan`). After batch 1 the 16 kept sharings open at degree `h` and give a coin `δ` in the field with
`q^16` elements, and an echo on the coin follows: else a coordinator could give each helper a coin list of its own, through
that helper's true points, and each would open a combination of the keys under a coin of its own. Each helper then opens, as one list, its point of the *share combination* `∑_a (blind of a) + ∑_u δ^(u+1) R_u`
over all dealt key values `R_u` in the share form, at degree `h`, and at each level the same combination in the level form, at
degree `κ' + h - 1`. Each of the sixteen coordinates must fit its degree, and at each level the level's polynomial must take at
each of the first `κ'` lanes the value of the share's polynomial at 0. A dealing that is not of this form on the honest helpers
passes with chance at most `n/q^16` for `n` dealt values (`FormSound`), by the combination lemma of the batch check.

**Batch 2: the products** (`products`). Each holder's tags need the vector `σᵢ` of the signing layer (GyreHelped.Layer),
`σᵢₖ = ⟨Kᵢ, Σₖ⟩` for the key columns `Σₖ`, which is linear in `s₁` and in `Kᵢ` but not in both. A *slot structure* (`Slots`)
writes it through 256 products in `F`: `σᵢₖ = ∑_p w_{k,p} K_{i, slot p} Σ̂_p`, where `Σ̂_p` is linear in `s₁` and the weights `w` are
public. A *slot* here is one of the 256 positions of the number-theoretic transform, not a lane. For the design's field the
slots are the 256 roots of `X^256 + 1`, `Σ̂_p` holds the values of `8 s₁` and `16 A s₁` at root `p`, and `w_{k,p}` is the `k`-th power
of root `p`. Batch 2 keeps each product by its `d` coordinates in a basis of `F`: coordinate `c` of `x y` is `∑_a x_a (∑_b m_{abc} y_b)`
for the structure constants `m` of the basis, a show of `d` pairs. It reads `Kᵢ` in the share form, and asks `N · 256 · d` kept
shows with one mask each.

**The rest of key generation** (`rest`), after batch 1 passes: the test of form; then `ρ` opens as a sealed list of its 32
bytes (a helper stops unless each is below 256), `t = A s₁ + s₂` as a sealed list of its 1,536 values, and batch 2 runs. After its
last echo a helper sends the echo on the key, and its plan ends with what it holds (`Held`): its points of `s₁`, of each `σᵢ` (in
the signing layer's coefficient form, where the design's implementation holds them at the positions of the transform) and of
each holder's key at each level, and `ρ` and `t`. In setting A a helper keeps these. In setting B the message of that last echo
to each holder carries, under a MAC from the helper, the key's name, `ρ`, all of `t`, the helper's points of `s₁` and `σ` less
its mask and the points of its mask, and the helper then erases them; a holder takes `ρ`, `t` and the key's name only when it
holds such a message from each of the `M` helpers, since a holder told a false `t` would open locks on a false `ψ'`. The game
states that rule. A helper takes every dealing of key generation before batch 1 begins (`plan`).

**The claims.** `Generates`: in the clear, a bijection on tapes and key draws keeps every opening of batch 1, the coin sharings
and voidness, and gives any drawn key and seed. `Products`: batch 2 in the clear gives the signing layer's `σᵢ` of the clear key
and `s₁`. `Counts`: each circuit asks the stated number of shows and reads its tape only below its count of random sharings.
`Natural`: both circuits and the whole plan commute with linear maps of held values, given that the batch does. `FormSound`: the
test of form is sound on any set of helpers, given the check's combination lemma. `Exists`: the design's lock field has a slot
structure with a basis of eleven elements, and batch 1 can be live.

Where the design's text (`proofs/gyre-helped.md` and `specs/gyre-helped.md`) and its implementation differ, this follows the text; where the text is silent, the implementation: a
void batch 1 still runs round 2, and a helper refuses a byte of `ρ` above 255. -/
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField)
open scoped BigOperators

variable {S S' α : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']

/-- The geometry of key generation's batches: the key's `M` helpers, at most `h` corrupt, with one lane. -/
abbrev geo (M h : ℕ) : Geometry := ⟨M, h, 1⟩

/-! ## Batch 1: the key -/

/-- The places of batch 1's tape: draws for bits from 0, for trits from 264, the coin's sharings from 5,904, and the masks of
the kept squares from 5,920. -/
def bitPlace (i : ℕ) : ℕ := i
def tritPlace (i : ℕ) : ℕ := 264 + i
def coinPlace (i : ℕ) : ℕ := 5904 + i
def maskPlace (i : ℕ) : ℕ := 5920 + i
/-- The count of batch 1's random sharings, which its degree test covers. -/
def tapeLen : ℕ := 11560
/-- The count of batch 1's shows: 264 opened squares and 5,640 kept squares, then 5,640 opened cubes. -/
def showLen : ℕ := 11544

/-- What batch 1 gives a helper: its points of `s₁`, `s₂`, the 32 bytes of `ρ`, and the 16 kept sharings of the coin. -/
structure Out1 (S : Type) where (s1 : Vec 5 S) (s2 : Vec 6 S) (rho : Fin 32 → S) (coins : Fin 16 → S)
/-- Batch 1's result read through a map of held values. -/
def Out1.map (f : S → S') (o : Out1 S) : Out1 S' := ⟨f ∘ o.s1, f ∘ o.s2, f ∘ o.rho, f ∘ o.coins⟩

/-- The value of the one lane. -/
def lane (o : Fin 1 → Fq) : Fq := o 0

section Circuit
variable (pub : (Fin 1 → Fq) →ₗ[Fq] S)
/-- Bits from draws `a` and the lanes `o` of their opened squares: `(1 + a/β)/2` with `β` the root of the square. Zeros are skipped.
There is no result if an opened value among the first `n` is no square, or if fewer than `m` of them are nonzero. -/
def bits (n m : ℕ) (a : ℕ → S) (o : ℕ → Fq) : Option (ℕ → S) :=
  if Gyre.Circuit.AllSquares n o then
    (Gyre.Circuit.places n m (o · ≠ 0)).map fun p i =>
      (2 : Fq)⁻¹ • (pub (fun _ => 1) + (Gyre.Circuit.root (o (p i)))⁻¹ • a (p i))
  else none
/-- Trits from draws `t`, their kept squares `sq` and the lanes `o` of their opened cubes: `(r t - r² t²)/1898495` with `r` the inverse
of `o^1862315`. Zeros are skipped. There is no result if an opened value among the first `n` is no cube, or if fewer than `m` are
nonzero. -/
def trits (n m : ℕ) (t sq : ℕ → S) (o : ℕ → Fq) : Option (ℕ → S) :=
  if Gyre.Circuit.AllCubes n o then
    (Gyre.Circuit.places n m (o · ≠ 0)).map fun p i =>
      let r := (o (p i) ^ 1862315)⁻¹
      (1898495 : Fq)⁻¹ • (r • t (p i) - r ^ 2 • sq (p i))
  else none
/-- **Batch 1.** Round 1 opens the squares of the 264 draws for bits and keeps the squares of the 5,640 draws for trits, each as
the show of the square less its mask; round 2 opens the cubes. The first 256 bits give `ρ`, eight to a byte, low bit first. The
first 5,632 trits give the 2,816 coefficients, `s₁` the first 1,280 and `s₂` the next 1,536. Round 2 runs also when round 1 has
no result. -/
def circuit (τ : ℕ → S) : Circ 1 S (Option (Out1 S)) :=
  .ask (((List.range 264).map fun i => (⟨[(τ (bitPlace i), τ (bitPlace i))], 0⟩ : Show S)) ++
      (List.range 5640).map fun i => ⟨[(τ (tritPlace i), τ (tritPlace i))], -τ (maskPlace i)⟩) fun o₁ =>
    let sq (i : ℕ) : S := kept pub (τ (maskPlace i)) (o₁.getD (264 + i) 0)
    .ask ((List.range 5640).map fun i => ⟨[(τ (tritPlace i), sq i)], 0⟩) fun o₂ =>
      .ret <| (bits pub 264 256 (fun i => τ (bitPlace i)) fun i => lane (o₁.getD i 0)).bind fun bit =>
        (trits 5640 5632 (fun i => τ (tritPlace i)) sq fun i => lane (o₂.getD i 0)).map fun trit =>
          ⟨fun c => Gyre.Circuit.small trit c, fun c => Gyre.Circuit.small trit (1280 + c),
            fun b => Gyre.Circuit.number bit (8 * b) 8, fun i => τ (coinPlace i)⟩
end Circuit

/-! ## Slots and batch 2: the products -/

/-- A *slot structure* of a lock field: a basis of `F` over `ℤ/q` with `d` elements, and for each of 256 slots (positions of the
number-theoretic transform) a place `slot p` of a holder's key and a value `Σ̂_p` linear in `s₁` for each matrix, with public
weights `w` such that the signing layer's `σₖ = ⟨K, Σₖ⟩` is `∑_p w_{k,p} K_{slot p} Σ̂_p` for every key `K`, matrix and secret. -/
structure Slots (L : LockField) where
  (d : ℕ) (basis : Module.Basis (Fin d) Fq L.F)
  (slot : Fin 256 → Fin L.ℓ) (base : Mat → Vec 5 Fq →ₗ[Fq] (Fin 256 → L.F)) (weight : Fin 256 → Fin 256 → Fq)
  (sigma_eq : ∀ (A : Mat) (s : Pair) (K : Fin L.ℓ → L.F) (k : Fin 256),
    Layer.sigma L A s K k = ∑ p, weight k p • (K (slot p) * base A (modq s.1) p))

namespace Slots
variable {L : LockField} (sl : Slots L)
/-- The element of `F` with the coordinates `x`. -/
def elt (x : Fin sl.d → Fq) : L.F := sl.basis.equivFun.symm x
/-- The coordinates of an element of `F`. -/
def coords (y : L.F) : Fin sl.d → Fq := sl.basis.equivFun y
/-- The structure constants: coordinate `c` of `basis a · basis b`. -/
def mulCoef (a b c : Fin sl.d) : Fq := sl.basis.equivFun (sl.basis a * sl.basis b) c
/-- A helper's point of `Σ̂_p`, by coordinates, from its points of `s₁`: each coordinate is a public linear form in `s₁`. -/
def baseAt (A : Mat) (s1 : Vec 5 S) (p : Fin 256) (c : Fin sl.d) : S :=
  ∑ x, sl.basis.equivFun (sl.base A (Pi.single x 1) p) c • s1 x
/-- Coordinate `c` of the product of two held elements of `F`, less the mask `r`, as a show of `d` pairs. -/
def mulShow (x y : Fin sl.d → S) (r : S) (c : Fin sl.d) : Show S :=
  ⟨(List.finRange sl.d).map fun a => (x a, ∑ b, sl.mulCoef a b c • y b), -r⟩
end Slots

/-- The place in batch 2's tape of the mask of coordinate `c` of holder `i`'s product at slot `p`. -/
def prodPlace (d i p c : ℕ) : ℕ := (i * 256 + p) * d + c

section Products
variable (pub : (Fin 1 → Fq) →ₗ[Fq] S) {L : LockField} (sl : Slots L) (N : ℕ)
/-- The shows of batch 2, unmasked: for each holder `i`, slot `p` and coordinate `c`, coordinate `c` of `K_{i, slot p} Σ̂_p`, in that
order, so show `(i · 256 + p) · d + c`. -/
def prodShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) : List (Show S) :=
  (List.finRange N).flatMap fun i => (List.finRange 256).flatMap fun p => (List.finRange sl.d).map fun c =>
    sl.mulShow (K i (sl.slot p)) (base p) 0 c
/-- **Batch 2.** One round of kept shows: each show of `prodShows` less its own mask from the tape, at the show's place. The
result is each kept product, by holder, slot and coordinate. -/
def products (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ : ℕ → S) :
    Circ 1 S (Fin N → Fin 256 → Fin sl.d → S) :=
  (Circ.ask ((prodShows sl N K base).mapIdx fun u x => ⟨x.pairs, x.lin - τ u⟩) fun o =>
    .ret (o.mapIdx fun u ou => kept pub (τ u) ou)).bind fun l =>
      .ret fun i p c => l.getD (prodPlace sl.d i p c) 0
/-- The signing layer's `σᵢ` by coordinates, from the products `x`: `σᵢₖ = ∑_p w_{k,p} x_{i,p}`. -/
def sigmaOf (x : Fin N → Fin 256 → Fin sl.d → S) (i : Fin N) (k : Fin 256) (c : Fin sl.d) : S :=
  ∑ p, sl.weight k p • x i p c
end Products

/-! ## The test of form -/

/-- What a helper holds of the dealings of key generation: its point of each holder's key `Kᵢ`, by element and coordinate, in
the share form and in the level form at each level `κ'`, and its point of each helper's blind in both forms. -/
structure Forms (S : Type) (N M ℓ d : ℕ) where
  (key : Fin N → Fin ℓ → Fin d → S) (keyAt : ℕ → Fin N → Fin ℓ → Fin d → S)
  (blind : Fin M → Ext S) (blindAt : ℕ → Fin M → Ext S)
/-- The dealings read through a map of held values. -/
def Forms.map {N M ℓ d : ℕ} (f : S → S') (F : Forms S N M ℓ d) : Forms S' N M ℓ d :=
  ⟨fun i a c => f (F.key i a c), fun l i a c => f (F.keyAt l i a c), fun a k => f (F.blind a k), fun l a k => f (F.blindAt l a k)⟩

/-- The dealt key values in order, holder by holder, element by element, coordinate by coordinate, and zero past the end. -/
def flat {N ℓ d : ℕ} (x : Fin N → Fin ℓ → Fin d → S) (u : ℕ) : S :=
  if h : u < N * ℓ * d then
    let v := finProdFinEquiv.symm (⟨u, h⟩ : Fin (N * ℓ * d))
    let w := finProdFinEquiv.symm v.1
    x w.1 w.2 v.2
  else 0

section Form
variable {N M ℓ d : ℕ} (F : Forms S N M ℓ d)
/-- The share combination: the blinds plus `∑_u δ^(u+1) R_u` over the dealt key values in the share form. -/
def Forms.shareComb (δ : Ext Fq) : Ext S := combine (∑ a, F.blind a) (flat F.key) (N * ℓ * d) δ
/-- The combination at level `κ'`, in the level form. -/
def Forms.levelComb (l : ℕ) (δ : Ext Fq) : Ext S := combine (∑ a, F.blindAt l a) (flat (F.keyAt l)) (N * ℓ * d) δ
end Form

/-- The lane test of the test of form, on the opened polynomials: sixteen of the share combination, then sixteen for each
level in the order of the list. At each level `κ'` and in each coordinate, the level's polynomial takes at each of the first `κ'`
lanes the value of the share's polynomial at 0. -/
def LaneTest (levels : List ℕ) (ps : List Fq[X]) : Prop :=
  ∀ e < 16, ∀ i < levels.length, ∀ s < levels.getD i 0,
    (ps.getD (16 + 16 * i + e) 0).eval (-(s : Fq)) = (ps.getD e 0).eval 0

/-- **The test of form** at one helper, with the kept coin sharings `coins` of batch 1: they open at degree `h` and give the
coin `δ`; an echo follows, so that every honest helper holds the same coin lists and coin before any combination opens; the
share combination at degree `h` and each level's combination at degree `κ' + h - 1` open as one list; the helper
stops unless the lane test holds, and else goes on with `k`. -/
def formPlan {N M ℓ d : ℕ} (h : ℕ) (levels : List ℕ) (F : Forms S N M ℓ d) (coins : Fin 16 → S) (k : Plan 1 S α) :
    Plan 1 S α :=
  .list ((List.ofFn coins).map (·, h)) fun _ => .coin .form fun δ => .echo <|
    .list ((List.ofFn (F.shareComb δ)).map (·, h) ++ levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1))
      fun ps => if LaneTest levels ps then k else .stop

/-- The points at the helpers `J` of one value in its two forms are *well formed*: the share's points lie on a polynomial `P` of
degree at most `h`, and at each level `κ'` the level's points lie on a polynomial `Q` of degree at most `κ' + h - 1` that takes the
value `P(0)` at each of the first `κ'` lanes. -/
def Formed {M : ℕ} (h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) (x : (Fin M → Fq) × (ℕ → Fin M → Fq)) : Prop :=
  ∃ P : Fq[X], P.natDegree ≤ h ∧ (∀ j ∈ J, P.eval (helperPt j) = x.1 j) ∧
    ∀ l ∈ levels, ∃ Q : Fq[X], Q.natDegree ≤ l + h - 1 ∧ (∀ j ∈ J, Q.eval (helperPt j) = x.2 l j) ∧
      ∀ s < l, Q.eval (-(s : Fq)) = P.eval 0

/-! ## The rest of key generation -/

/-- What a helper holds at the end of key generation: its points of `s₁`, of each holder's `σᵢ` (the signing layer's form, by
coordinates) and of each holder's key at each level `κ'`, and the opened `ρ` and `t`. -/
structure Held (S : Type) (N ℓ d : ℕ) where
  (s1 : Vec 5 S) (sigma : Fin N → Fin 256 → Fin d → S) (levels : ℕ → Fin N → Fin ℓ → Fin d → S) (rho : Rho) (t : Vec 6 Fq)
/-- What a helper holds, read through a map of held values. -/
def Held.map {N ℓ d : ℕ} (f : S → S') (x : Held S N ℓ d) : Held S' N ℓ d :=
  ⟨f ∘ x.s1, fun i k c => f (x.sigma i k c), fun l i a c => f (x.levels l i a c), x.rho, x.t⟩

/-- The seed from the values of its 32 bytes. -/
def rhoOf (v : Fin 32 → Fq) : Rho := fun b => Fin.ofNat 256 (v b).val
/-- The value at 0 of each polynomial of a list of `n`. -/
def atZero (n : ℕ) (ps : List Fq[X]) (i : Fin n) : Fq := (ps.getD i 0).eval 0

/-- **The rest of key generation** at one helper, after batch 1 with the result `o`, on the key's `M` helpers (`h` corrupt),
with the levels `levels`, the helper's points `F` of the dealings, batch 2's tapes `τ₂` and `τ₂'`, and what the helper holds of
public values `pub`. A void batch 1 stops. Else: the test of form; `ρ` as a sealed list of its 32 bytes at degree `h`, then a stop
unless each byte is below 256; `t = A s₁ + s₂` for `A = ExpandA(ρ)` as a sealed list of its 1,536 values; batch 2 on the share
form of each key and `Σ̂` from `s₁`; and after its last echo, the echo on the key and the end. -/
def rest {L : LockField} (sl : Slots L) (N M h : ℕ) (levels : List ℕ) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₂ τ₂' : ℕ → S) :
    Option (Out1 S) → Plan 1 S (Held S N L.ℓ sl.d)
  | none => .stop
  | some o => formPlan h levels F o.coins <|
    .sealed ((List.ofFn o.rho).map (·, h)) fun pr =>
      if ∀ b, (atZero 32 pr b).val < 256 then
        let A := expandA (rhoOf (atZero 32 pr))
        .sealed ((List.ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)).map (·, h)) fun pt =>
          (batch (geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ₂ τ₂'
              (products pub sl N F.key (sl.baseAt A o.s1) τ₂)).bind fun x =>
            .echo (.pass ⟨o.s1, sigmaOf sl N x, F.keyAt, rhoOf (atZero 32 pr), atZero (6 * 256) pt⟩)
      else .stop

/-- **Key generation at one helper.** Its first take is of every dealing of key generation, each holder's key and each helper's
blind in both forms, whose points are `F`; so a helper holds all of them before batch 1 begins, and before the echo that frees
the coin of the test of form. Then batch 1 on its tapes `τ₁` and `τ₁'`, and the rest. -/
def plan {L : LockField} (sl : Slots L) (N M h : ℕ) (levels : List ℕ) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S) : Plan 1 S (Held S N L.ℓ sl.d) :=
  .take <| (batch (geo M h) pub tapeLen showLen τ₁ τ₁' (circuit pub τ₁)).bind (rest sl N M h levels expandA pub F τ₂ τ₂')

/-! ## The claims -/

/-- Batch 1's tape in the clear: the lanes of its random sharings. -/
abbrev Tape := Fin tapeLen → Fq
/-- A tape as the lanes of the program's sharings, zero past its end. -/
def clear (τ : Tape) (i : ℕ) : Fin 1 → Fq := fun _ => Gyre.Circuit.nth τ i
/-- Batch 1's result in the clear with the key and the seed of a draw, and the same coin sharings. -/
def Out1.drawn (k : Gyre.Circuit.KeyDraw) (o : Out1 (Fin 1 → Fq)) : Out1 (Fin 1 → Fq) :=
  ⟨fun i _ => modq k.key.1 i, fun i _ => modq k.key.2 i, fun b _ => ((k.2.2 b).val : Fq), o.coins⟩

/-- **Batch 1 draws the key** (in the clear). A bijection on tapes and key draws keeps every opening of batch 1 and the coin's
sharings, and gives the drawn key and seed in place of the tape's, with the same voidness. So for a uniform tape, given all
openings and the coin's sharings, `s₁` and `s₂` are uniform on `[-4, 4]` and `ρ` is uniform. Further, the bytes of a drawn seed
read back as that seed, and the product `A v` that a helper forms on held values is, on values, the product of the ring. -/
def Generates : Prop :=
  (∃ Ψ : Tape × Gyre.Circuit.KeyDraw ≃ Tape × Gyre.Circuit.KeyDraw, ∀ τ k,
    (circuit LinearMap.id (clear (Ψ (τ, k)).1)).opened = (circuit LinearMap.id (clear τ)).opened ∧
    (circuit LinearMap.id (clear (Ψ (τ, k)).1)).run.2 = (circuit LinearMap.id (clear τ)).run.2.map (Out1.drawn k) ∧
    ∀ i < 16, Gyre.Circuit.nth (Ψ (τ, k)).1 (coinPlace i) = Gyre.Circuit.nth τ (coinPlace i)) ∧
  (∀ k : Gyre.Circuit.KeyDraw, rhoOf (fun b => ((k.2.2 b).val : Fq)) = k.2.2) ∧
  ∀ (A : Mat) (v : Vec 5 Fq), Gyre.Circuit.matAct A v = A.app v

/-- **Batch 2 gives the signing layer's `σ`** (in the clear). On the lanes of each holder's key and of `s₁`, the products read
through the weights are the coordinates of each `σᵢ`, for any tape. -/
def Products : Prop := ∀ (L : LockField) (sl : Slots L) (N : ℕ) (A : Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F)
    (τ : ℕ → Fin 1 → Fq) (i : Fin N) (k : Fin 256) (c : Fin sl.d),
  sigmaOf sl N (products LinearMap.id sl N (fun i a c _ => sl.coords (K i a) c)
    (sl.baseAt A fun x _ => modq s.1 x) τ).run.2 i k c = fun _ => sl.coords (Layer.sigma L A s (K i) k) c

/-- **Counts and reads.** Along any answers of the right lengths batch 1 asks `showLen` shows and batch 2 `N · 256 · d`, and each
reads its tape only below its count of random sharings: `tapeLen` for batch 1, `N · 256 · d` for batch 2. -/
def Counts : Prop :=
  (∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S),
    (circuit pub τ).Asks showLen) ∧
  (∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S),
    (∀ i < tapeLen, τ i = τ' i) → circuit pub τ = circuit pub τ') ∧
  (∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (L : LockField) (sl : Slots L) (N : ℕ)
      (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ : ℕ → S),
    (products pub sl N K base τ).Asks (N * 256 * sl.d)) ∧
  ∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (L : LockField) (sl : Slots L) (N : ℕ)
      (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ τ' : ℕ → S),
    (∀ i < N * 256 * sl.d, τ i = τ' i) → products pub sl N K base τ = products pub sl N K base τ'

/-- **The programs of key generation commute with linear maps of held values.** A linear map `f` sends batch 1 and batch 2 to the
same circuits on the mapped tapes and inputs, with the mapped public map and results; and, given that the plan of a batch
commutes with linear maps (`Check.Natural`), it sends the whole plan of key generation to the plan on the mapped points. So each
helper's steps are those of the lanes, read through the interpolation of honest points, and a residue sees residues alone. -/
def Natural : Prop :=
  (∀ {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S')
      (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S),
    circuit (f ∘ₗ pub) (f ∘ τ) = (circuit pub τ).map f (Option.map (Out1.map f))) ∧
  (∀ {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S')
      (pub : (Fin 1 → Fq) →ₗ[Fq] S) (L : LockField) (sl : Slots L) (N : ℕ) (K : Fin N → Fin L.ℓ → Fin sl.d → S)
      (base : Fin 256 → Fin sl.d → S) (τ : ℕ → S),
    products (f ∘ₗ pub) sl N (fun i a c => f (K i a c)) (fun p c => f (base p c)) (f ∘ τ) =
      (products pub sl N K base τ).map f fun x i p c => f (x i p c)) ∧
  (Check.Natural →
    ∀ {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S')
      (L : LockField) (sl : Slots L) (N M h : ℕ) (levels : List ℕ) (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S)
      (F : Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S),
    (plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂').map f (Held.map f) =
      plan sl N M h levels expandA (f ∘ₗ pub) (F.map f) (f ∘ τ₁) (f ∘ τ₁') (f ∘ τ₂) (f ∘ τ₂'))

/-- **Soundness of the test of form**, for any set `J` of helpers (the honest ones, whose opened points are true). If one of `n`
dealt values, or a coordinate of the blinds' sum, is not well formed on `J`, then at most `n` coins `δ` make all sixteen
coordinates of the combination well formed on `J`. It follows from the check's combination lemma (`Check.Combination`), since
well-formed points make a subspace. Well formed on `J` fixes the polynomials, and so ties a level to the share, when `J` has more
than `κ' + h - 1` members, as the `M - h` honest helpers do when `κ' + 2h ≤ M`. -/
def FormSound : Prop := Check.Combination →
  ∀ (M h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) (R : ℕ → (Fin M → Fq) × (ℕ → Fin M → Fq))
    (mask : Ext ((Fin M → Fq) × (ℕ → Fin M → Fq))) (n : ℕ),
  ((∃ u < n, ¬ Formed h levels J (R u)) ∨ ∃ k, ¬ Formed h levels J (mask k)) →
    #{δ : Ext Fq | ∀ k, Formed h levels J (combine mask R n δ k)} ≤ n

/-- **The premises can be met.** The design's lock field (`Witness.designLock`) has a slot structure with a basis of eleven
elements, and batch 1 in the clear has a result on some tape. -/
def Exists : Prop :=
  (∃ sl : Slots Witness.designLock, sl.d = 11) ∧ ∃ τ : Tape, (circuit LinearMap.id (clear τ)).run.2 ≠ none
end GyreHelped.Engine.Key
