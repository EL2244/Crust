import Aggregate.Flat.Statement.Rounds
open Aggregate.Iop

/-!
# Flat aggregates with a digest: the relation and the rounds over the two primes

The statement also shows a digest of the signatures: two polynomials modulo a prime `p` of 41 bits and `Z^4096 + 1`.
Rounds over an extension of `ℤ/p` run beside the ring rounds over an extension of `ℤ/q`. If the digest is rounded, ten
slots after the signers hold the digits of what rounding dropped. The two fields and the nonces are parameters.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K)

/-! ## The statement -/

/-- The prime of the digest. -/
abbrev p : ℕ := 2 ^ 41 - 1318911

/-- A statement with a digest: for each half the polynomial of signer `j`'s key and the shown polynomial. -/
structure Digested extends Pub where
  rounded : Bool
  mat : Fin 2 → ℕ → ℕ → ZMod p
  shown : Fin 2 → ℕ → ZMod p

/-- The plane at place `t` of a coefficient's digits: those of `z`, then the hints and the signs of `c`. -/
def planeAt (t : ℕ) : ℕ := if t < 100 then t else if t < 106 then 122 + 24 * (t - 100) else 144 + t
/-- Digit `v mod 16` of coefficient `v / 16`. It has seven places, of the first 108. -/
def digit7 (L : ℕ → W) (v : ℕ) : ℤ :=
  ∑ e ∈ range 7, if 7 * (v % 16) + e < 108 then 2 ^ e * Decode.plane L (planeAt (7 * (v % 16) + e)) (v / 16) else 0
/-- The half and the weight of error digit `f`. -/
def dropped (f : ℕ) : Fin 2 × ℕ :=
  [(0, 1), (0, 2 ^ 7), (0, 4000), (1, 1), (1, 2 ^ 7), (1, 2 ^ 14), (1, 2 ^ 21), (1, 65523616)].getD (f / 16) (0, 0)

namespace Digested
variable (S : Digested)
/-- The slots in use. -/
def slots : ℕ := S.s + if S.rounded then 10 else 0
/-- The statement with all slots in use counted. It serves the proofs alone. -/
def all : Pub := { S.toPub with s := S.slots }
/-- The shown polynomials, with the weighted error digits, are the sums of the products of keys and digits. -/
def Opens (z : ℕ → ℕ → W) : Prop := ∀ (h : Fin 2), ∀ v < 4096,
  S.shown h v + (∑ f ∈ range 128, if S.rounded ∧ (dropped f).1 = h ∧ f % 16 = v % 16 then
    (dropped f).2 * digit7 (Decode.blk (z (S.s + f / 14))) (16 * (v / 16) + f % 14) else 0 : ℤ) =
  ∑ j ∈ range S.s, ∑ t ∈ range 4096, S.mat h j t *
    (if t ≤ v then digit7 (Decode.blk (z j)) (v - t) else -digit7 (Decode.blk (z j)) (v + 4096 - t) : ℤ)
/-- The table is a witness. -/
def Holds (T : ℕ → K) : Prop := S.toPub.Holds T ∧ S.Opens (slotOf S.n T)
/-- The sizes that occur. -/
def Ok : Prop := (S.n, S.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ 1 ≤ S.s ∧ S.slots ≤ 2 ^ S.n
end Digested

/-! ## The fields -/

/-- An extension `R` of degree `d` with generator `x`: coordinates as numbers, the words of an element in a message and
in a draw, and a bound on the chance of each drawn value. -/
structure Ext (R : Type) where
  (d reads draws : ℕ)
  x : R
  coord : R → ℕ → ℕ
  read : (Fin reads → Word) → R
  draw : (Fin draws → Word) → R
  ε : ℚ
namespace Ext
variable {R : Type} [CommRing R] (A : Ext R)
/-- The element with the given coordinates. -/
def of (v : ℕ → ℕ) : R := ∑ t ∈ range A.d, (v t : R) * A.x ^ t
/-- The powers of `x` below `d` are a basis over `ℤ/m`, with `k ≤ d`, and draws are spread. -/
def Ok (m k : ℕ) [Algebra (ZMod m) R] : Prop := k ≤ A.d ∧ (∀ f t, A.coord f t < m) ∧ (∀ f, A.of (A.coord f) = f) ∧
  (∀ v : ℕ → ZMod m, ∑ t ∈ range A.d, algebraMap _ R (v t) * A.x ^ t = 0 → ∀ t < A.d, v t = 0) ∧
  ∀ f, Compressed.chance {w | A.draw w = f} ≤ A.ε
end Ext
/-- The claim after a round that sends the coefficients of degree 0 and 2. -/
def after {R : Type} [CommRing R] (c m₀ m₂ x : R) : R := m₀ + x * (c - m₀ - m₀ - m₂ + x * m₂)
/-- A run of draws under a nonce, or under none; its step; and the chance that the nonce passes. -/
def drawn {S : Type} (g : Option ℕ) (C : Type) [Fintype C] [Nonempty C] (k : C → Prot S) : Prot S :=
  g.elim (draw C k) fun g => ground g C k
@[inherit_doc drawn]
def drawnStep {C : Type} (g : Option ℕ) (d : Decode C) : Step := g.elim (.draw d) fun _ => .draw (Decode.word.pair d)
@[inherit_doc drawn]
def passing (g : Option ℕ) : ℚ := g.elim 1 Iop.pass

/-! ## The rounds -/

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Ext F) (B : Ext G)

/-- Rounds over both fields on the listed coordinates. -/
def bothRounds (g : Option ℕ) (step : ℕ → F → F → F → F → F) :
    List ℕ → (F × (ℕ → F)) × G × (ℕ → G) → Prot ((F × (ℕ → F)) × G × (ℕ → G))
  | [], st => ret st
  | k :: ks, st =>
      send (((Fin A.reads → Word) × (Fin A.reads → Word)) × (Fin B.reads → Word) × (Fin B.reads → Word)) fun m =>
      drawn g ((Fin A.draws → Word) × (Fin B.draws → Word)) fun x => bothRounds g step ks
        ((step k st.1.1 (A.read m.1.1) (A.read m.1.2) (A.draw x.1), Function.update st.1.2 k (A.draw x.1)),
          after st.2.1 (B.read m.2.1) (B.read m.2.2) (B.draw x.2), Function.update st.2.2 k (B.draw x.2))
/-- Rounds over the digest's field alone. They take no nonce. -/
def digitRounds : List ℕ → G × (ℕ → G) → Prot (G × (ℕ → G))
  | [], st => ret st
  | k :: ks, st => send ((Fin B.reads → Word) × (Fin B.reads → Word)) fun m => draw (Fin B.draws → Word) fun x =>
      digitRounds ks (after st.1 (B.read m.1) (B.read m.2) (B.draw x), Function.update st.2 k (B.draw x))

/-- What the rounds leave: the sums of the link rows as integers, the weights of the twelve segments, and the points on
slots, coefficients and digits. -/
structure Sums (F G : Type) where
  V : ℕ → ℕ → ℕ
  (weight xs xu : ℕ → F)
  (ys yu yg : ℕ → G)

namespace Digested
variable (S : Digested)
/-- The weights of the segments `z_0` to `z_4`, `c` and `y_0` to `y_5`. -/
def weight (ρ xs xu : ℕ → F) (m : ℕ) : F :=
  let om (i : ℕ) := eqR 8 ρ i * ∏ b ∈ range 8, (1 - xu b + xu b * algebraMap _ F (zeta i ^ 2 ^ b))
  let side (f : ℕ → Fin 6 → Fin 256 → ZMod 8380417) := ∑ j ∈ range S.s, eqR S.n xs j *
    ∑ k : Fin 6, A.x ^ k.val * ∑ i : Fin 256, om i * algebraMap _ F (f j k i)
  if h : m < 5 then side fun j k => S.A j k ⟨m, h⟩ else if m = 5 then -side S.t
  else -(∑ i ∈ range 256, om i) * algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (m - 6)
/-- What digit `g` of coefficient `u` in slot `j` adds to the digest, read at the point `ρ`. -/
def factor (ρ : G) (j u g : ℕ) : G :=
  if j < S.s then ∑ t ∈ range 4096, (algebraMap _ G (S.mat 0 j t) + B.x * algebraMap _ G (S.mat 1 j t)) *
    if 16 * u + g + t < 4096 then ρ ^ (16 * u + g + t) else -ρ ^ (16 * u + g + t - 4096)
  else let f := 14 * (j - S.s) + g
    if S.rounded ∧ g < 14 ∧ f < 128 then -(((dropped f).2 : G) * B.x ^ (dropped f).1.val * ρ ^ (16 * u + f % 16)) else 0

/-- The rounds after the first draws bind the bits of a slot, of a coefficient and of a digit, from the top. Then the
prover sends the sums. -/
def rounds (g : Option ℕ) (tf ρ : ℕ → F) (ρ' : G) : Prot (Sums F G) :=
  (bothRounds A B g (fun k c m₁ m₂ x => c - tf k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range S.n).reverse ((0, 0),
    ∑ v ∈ range 4096, ρ' ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v)), 0)).bind fun a =>
  (bothRounds A B g (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)).bind fun b =>
  (digitRounds B (List.range 4).reverse (b.2.1, 0)).bind fun c =>
  send (Fin (2 ^ S.r) → Fin (A.d + B.d) → Word) fun v =>
  let V (y t : ℕ) : ℕ := (point (point v y) t).val
  let w := S.weight A ρ a.1.2 b.1.2
  let set := ∑ j ∈ range S.s, eqR S.n a.1.2 j
  check (∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => b.1.2 (4 + k)) a.1.2) y * A.of (V y) =
    b.1.1 + 524091 * set * ∑ m ∈ range 5, w m - set * ∑ k ∈ range 6, w (6 + k)) <|
  check ((∑ j ∈ range (2 ^ S.n), ∑ u ∈ range 256, ∑ g ∈ range 16,
      eqR S.n a.2.2 j * eqR 8 b.2.2 u * eqR 4 c.2 g * S.factor B ρ' j u g) *
    ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => b.2.2 (4 + k)) a.2.2) y * B.of (fun t => V y (A.d + t)) = c.1) <|
  ret ⟨V, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
@[inherit_doc rounds]
def roundSteps (g : Option ℕ) : List Step :=
  let two (n : ℕ) := (Decode.pi n Decode.word).pair (Decode.pi n Decode.word)
  (List.range (S.n + 8)).flatMap (fun _ => [.msg ((two A.reads).pair (two B.reads)),
    drawnStep g ((Decode.pi A.draws Decode.word).pair (Decode.pi B.draws Decode.word))]) ++
  (List.range 4).flatMap (fun _ => [.msg (two B.reads), .draw (Decode.pi B.draws Decode.word)]) ++
  [.msg (Decode.pi (2 ^ S.r) (Decode.pi (A.d + B.d) Decode.word))]
/-- The first draws in two runs, or in one. -/
def ringTwo (g₁ g₂ : ℕ) (g : Option ℕ) : Prot (Sums F G) :=
  ground g₁ (Fin S.n → Fin A.draws → Word) fun tf =>
  ground g₂ ((Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
  S.rounds A B g (point (A.draw ∘ tf)) (point (A.draw ∘ d.1)) (B.draw d.2)
@[inherit_doc ringTwo]
def ringOne (g₁ : ℕ) (g : Option ℕ) : Prot (Sums F G) :=
  ground g₁ ((Fin S.n → Fin A.draws → Word) × (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
  S.rounds A B g (point (A.draw ∘ d.1)) (point (A.draw ∘ d.2.1)) (B.draw d.2.2)

/-! ## What the sums should be -/

variable (o : Sums F G)
/-- The integers that a set bit at leaf `l` adds to coordinate `t` of its row's sums over the two fields. -/
def power (l t : ℕ) : ℕ :=
  let x := l / 4 % 2 ^ (S.high + 4)
  let π := l % 4 + 4 * (l / 2 ^ S.wide)
  if x < 16 * ((S.slots + 2 ^ (S.r - 4) - 1) / 2 ^ (S.r - 4)) then
    if t < A.d then (part π).elim 0 fun a =>
      a.2 * A.coord (o.weight a.1 * eqR (S.high + 4) (cat 4 o.xu fun k => o.xs (S.r - 4 + k)) x) t
    else ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i => 2 ^ (i % 7) *
      B.coord (eqR 4 o.yg (i / 7) * eqR (S.high + 4) (cat 4 o.yu fun k => o.ys (S.r - 4 + k)) x) (t - A.d)
  else 0
/-- All sums of each row are those of the table. -/
def Summed (z : ℕ → ℕ → W) : Prop := ∀ y < 2 ^ S.r, ∀ t < A.d + B.d,
  o.V y t = ∑ j ∈ range (2 ^ S.wide), ∑ l ∈ range 64, if S.data z j y l then S.power A B o (64 * j + l) t else 0
end Digested

/-- If a slot breaks a ring row, or the digest does not open, the rounds leave false sums. It holds for any two fields, of degree at least 6 over `ℤ/q` and at least 2 over `ℤ/p`,
and grinding values of at most 56 whose lines meet the error `κ`. -/
def DigestRingSound : Prop := ∀ {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (A : Ext F) (B : Ext G) (S : Digested) (z : ℕ → ℕ → W) (κ : ℚ) (g₁ g₂ : ℕ) (g : Option ℕ), A.Ok 8380417 6 → B.Ok p 2 → S.Ok →
  g₁ ≤ 56 → g₂ ≤ 56 → (∀ a ∈ g, a ≤ 56) → 2 * A.ε * passing g ≤ κ → 2 * B.ε ≤ κ →
  (∃ j < S.s, ¬ S.Ring j (z j)) ∨ ¬ S.Opens z →
  let R (o : Sums F G) := (∀ y t, o.V y t < 2 ^ 64) → S.Summed A B o z
  (10 * A.ε * Iop.pass g₁ ≤ κ → 8 * A.ε * Iop.pass g₂ ≤ κ → 4095 * B.ε * Iop.pass g₂ ≤ κ →
    Doomed (ENNReal.ofReal κ) R (S.ringTwo A B g₁ g₂ g)) ∧
  (18 * A.ε * Iop.pass g₁ ≤ κ → 4095 * B.ε * Iop.pass g₁ ≤ κ → Doomed (ENNReal.ofReal κ) R (S.ringOne A B g₁ g))

end Aggregate.Flat
