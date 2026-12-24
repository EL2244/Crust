import Nunatak.Statement.Adder
import Common.Oracle
/-! # The dealt adder against a corrupt party, and its relations

The adder of the secure rounding (`Nunatak.Adder`) is proved there for parties that follow it. This file states
what the preprocessing needs of it when one party is corrupt: the honest parties' moves as pure functions of what each
party holds, the honest signer as a party that a corrupt signer talks to, what a corrupt signer learns when it lies, and
the relations by which the distributed proofs check each bit that a party sends.

**The parties.** The dealer knows pieces `A` and `B`, the first signer pieces `A` and `C`, and the second signer pieces
`B` and `C`. Seed `A` is shared by the dealer and the first signer, and seed `B` by the dealer and the second signer. The
dealer deals each bit to the second signer (`dealt`, Algorithm 4 of the design): the first signer's half comes from seed
`A`, and the second signer receives the other half. Every dealt half goes to the second signer, as the design requires.
Each signer then runs Algorithm 5 on its own values (`local₁`, `local₂`): it forms its share of the carry out of the
first digit (`start`), sends one bit at each place from `w` to `n - 1` (`send`), and moves to the next place once it has
the other signer's bit (`move`). The output bits are the sums of the two bits sent at the top places.

**Coordinates.** A batch runs the adder on a vector of coordinates at once, indexed by any finite type `ι`. The moves are
the same in every coordinate, and a party's message at a place holds one bit for each coordinate. A corrupt signer picks
its bits at a place for all coordinates together, from all that it has received.

**What is covered.** For a corrupt second signer (and, in the mirror, a corrupt first signer), the claims give the distribution of
what it receives, for every program that it runs, with any draws of its own:

1. `CutHides` and `CutSim`: until its first false bit, what it receives depends on the hidden index only through the
   output, and has the distribution that a simulator holding the output gives. `CutReal`, `CutSame` and `SimSame` tie
   the hosts that stop at the first false bit to those that do not.
2. `LieHides`: if the top bits of the hidden index are uniform, what it receives, before and after a lie, has the
   distribution that the simulator gives with a uniform output.
3. `HonestHolds`, `DealerFixed`, `SignerFixed`, `RelRounds` and `RelDesign`: each bit sent satisfies a relation of degree
   two between the two parties that did not send it, honest messages satisfy all of them, and if all hold then all
   messages are honest and both signers output the rounding.

**What is not covered.** Pads and MACs on the links, the distributed proof that checks the relations, and the link to
the ideal preprocessing are stated elsewhere. A corrupt dealer is covered only through the relations: nothing here
bounds what it learns, and it receives nothing in the adder. The corrupt signer's pieces, and so the indices that it
holds, are fixed before the run, as the design fixes them from its keys and the batch's name; a corrupt signer that chose
them during the adder is not covered. Steps of radix 4 are not covered. -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder

/-! ## What each party holds and sends -/

/-- The first signer's values for one coordinate: the bits of the index `I_A`, its half of each dealt bit and of each
mask, all from seed `A`, and the constant 1, since it adds each public constant. -/
def local₁ {n : ℕ} (iA : ℕ) (sA : Seed n) : Local n := ⟨bit iA, sA, 1⟩

/-- The dealer's halves for the second signer, for one coordinate (Algorithm 4). At each dealt slot it is the dealt value
plus the first signer's half from seed `A`, and it is 0 elsewhere. The dealt values are the carries of `I_A + I_B`, the
products of the first digit, and the products `m_i a_i`, where the mask `m_i = m_i⁽¹⁾ + m_i⁽²⁾` takes one half from each
seed. -/
def dealt (S : Shape) (iA iB : ℕ) (sA sB : Seed S.n) : Slot S.n → Bit := fun l =>
  if Dealt S l then dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) (fun i => maskAt sA i + maskAt sB i) l + sA l
  else 0

/-- The second signer's values for one coordinate, given the halves `h` that it received from the dealer: the bits of the
index `I_B`, its half of each mask from seed `B`, the received halves at the other slots, and the constant 0. -/
def local₂ {n : ℕ} (iB : ℕ) (sB : Seed n) (h : Slot n → Bit) : Local n :=
  ⟨bit iB, fun l => match l with | .mask i => sB (.mask i) | l => h l, 0⟩

/-- A signer's share of the carry out of the first digit, into place `w` (Algorithm 5, step 1). Both signers know
`r = I_C + 1` by its bits. -/
def start (S : Shape) (L : Local S.n) (r : ℕ → Bit) : Bit := L.firstDigit r S.w

/-- The bit that a signer sends at place `p`, from its share `c` of the carry into place `p`: in a binary step its share
plus its half of the mask, and at a top place its share of the sum bit. It sends nothing (0) in the first digit. -/
def send (S : Shape) (L : Local S.n) (r : ℕ → Bit) (p : ℕ) (c : Bit) : Bit := L.sends r S p c

/-- A signer's share of the carry into place `p + 1`, from its share `c` of the carry into place `p` and the bit `theirs`
that the other signer sent at place `p`. The two bits sent at a place add up to the masked carry in a binary step, and to
the sum bit at a top place. -/
def move (S : Shape) (L : Local S.n) (r : ℕ → Bit) (p : ℕ) (c theirs : Bit) : Bit :=
  if p < S.b then L.step r p (send S L r p c + theirs) else L.topCarry r p (send S L r p c + theirs) c

/-- A signer's share of the carry into each place from `w` on, when the other signer sent the bits `theirs`, by place. -/
def shareAt (S : Shape) (L : Local S.n) (r : ℕ → Bit) (theirs : ℕ → Bit) : ℕ → Bit
  | 0 => start S L r
  | p + 1 => if p + 1 ≤ S.w then start S L r else move S L r p (shareAt S L r theirs p) (theirs p)

/-- The bits that a signer sends, by place, when the other signer sent the bits `theirs`. -/
def sent (S : Shape) (L : Local S.n) (r : ℕ → Bit) (theirs : ℕ → Bit) (p : ℕ) : Bit :=
  send S L r p (shareAt S L r theirs p)

/-- The output, read as a number, from the bits `o` by place: the sum of `o_p 2^(p - b)` over the top places. Each signer
takes `o_p` to be the sum of the two bits sent at place `p`. -/
def outValue (S : Shape) (o : ℕ → Bit) : ℕ := ∑ j ∈ range (S.n - S.b), (o (S.b + j)).val * 2 ^ j

/-! ## Relations

Each bit that a party sends satisfies one relation `∑ u_t v_t + l₁ + l₂ = 0` over `ℤ/2` between the other two parties
(the table Relations of section 4 of the design). The first verifier knows the factors `u_t` and the constant `l₁`, and
the second the factors `v_t` and `l₂`. A verifier's part of a relation is the pair of its list of factors, in the order of
the products, and its constant, and it is a function of that verifier's own values alone. In the dealer's proof the first
verifier is the first signer and the second verifier the second signer. In a signer's proof the first verifier is the
dealer, which knows all of that signer's values, and the second verifier is the other signer, which knows `r`, the opened
bits and the bits that the signer sent. The lists give the relations of one coordinate in the order of the design. -/

/-- The relation `∑ u_t v_t + l₁ + l₂ = 0` holds for the first verifier's part `(u, l₁)` and the second's `(v, l₂)`, which
have as many factors. -/
def Holds (P₁ P₂ : List Bit × Bit) : Prop :=
  P₁.1.length = P₂.1.length ∧ (List.zipWith (· * ·) P₁.1 P₂.1).sum + P₁.2 + P₂.2 = 0

section Rows
variable {n : ℕ}

/-- The first signer's part of the relation of the dealt carry `k_{i+1} = maj(A_i, B_i, k_i)`: the factors `A_i, k_i⁽¹⁾`
and the constant `k_{i+1}⁽¹⁾ + A_i k_i⁽¹⁾`. -/
def carryRel₁ (L : Local n) (i : ℕ) : List Bit × Bit :=
  ([L.own i, carryAt L.half i], carryAt L.half (i + 1) + L.own i * carryAt L.half i)

/-- The second signer's part of the relation of the dealt carry `k_{i+1}`: the factors `B_i + k_i⁽²⁾, B_i` and the
constant `k_{i+1}⁽²⁾ + B_i k_i⁽²⁾`. -/
def carryRel₂ (L : Local n) (i : ℕ) : List Bit × Bit :=
  ([L.own i + carryAt L.half i, L.own i], carryAt L.half (i + 1) + L.own i * carryAt L.half i)

/-- The first verifier's part of the relation of a dealt product `x = y z`, from its halves `(y⁽¹⁾, z⁽¹⁾, x⁽¹⁾)`: the
factors `y⁽¹⁾, z⁽¹⁾` and the constant `x⁽¹⁾ + y⁽¹⁾ z⁽¹⁾`. -/
def prodRel₁ (t : Bit × Bit × Bit) : List Bit × Bit := ([t.1, t.2.1], t.2.2 + t.1 * t.2.1)

/-- The second verifier's part of the relation of a dealt product `x = y z`, from its halves `(y⁽²⁾, z⁽²⁾, x⁽²⁾)`: the
factors `z⁽²⁾, y⁽²⁾` and the constant `x⁽²⁾ + y⁽²⁾ z⁽²⁾`. -/
def prodRel₂ (t : Bit × Bit × Bit) : List Bit × Bit := ([t.2.1, t.1], t.2.2 + t.1 * t.2.1)

/-- A signer's halves of the products of the first digit, as triples `(y, z, x)` with `x = y z`: for two places `a₀a₁`, and
for three places `a₀a₁`, `a₀a₂`, `a₁a₂` and `a₀a₁a₂ = (a₀a₁) a₂`. -/
def firstTriples (L : Local n) (w : ℕ) : List (Bit × Bit × Bit) :=
  if w = 2 then [(L.a 0, L.a 1, L.half (.first 0))]
  else [(L.a 0, L.a 1, L.half (.first 0)), (L.a 0, L.a 2, L.half (.first 1)), (L.a 1, L.a 2, L.half (.first 2)),
    (L.half (.first 0), L.a 2, L.half (.first 3))]

/-- A signer's halves of the products of the binary steps, at places `w` to `b - 1`: `(m_i, a_i, m_i a_i)`. -/
def stepTriples (S : Shape) (L : Local S.n) : List (Bit × Bit × Bit) :=
  (List.range (S.b - S.w)).map fun j => (maskAt L.half (S.w + j), L.a (S.w + j), prodAt L.half (S.w + j))

/-- The first signer's parts of the dealer's relations for one coordinate, in the order of the design: the carries
`k_1, …, k_{n-1}`, the products of the first digit, and the products of the binary steps. `L₁` holds the first signer's
bits of `I_A` and its halves from seed `A`. -/
def dealerRel₁ (S : Shape) (L₁ : Local S.n) : List (List Bit × Bit) :=
  (List.range (S.n - 1)).map (carryRel₁ L₁) ++ (firstTriples L₁ S.w ++ stepTriples S L₁).map prodRel₁

/-- The second signer's parts of the dealer's relations for one coordinate, in the same order. `L₂` holds the second
signer's bits of `I_B`, the halves that it received at the dealt slots and its halves of the masks. -/
def dealerRel₂ (S : Shape) (L₂ : Local S.n) : List (List Bit × Bit) :=
  (List.range (S.n - 1)).map (carryRel₂ L₂) ++ (firstTriples L₂ S.w ++ stepTriples S L₂).map prodRel₂

/-- A signer's halves of the bits and products of the first digit, `a_S` for the nonempty sets `S` of its places, in the
order of `S` read as a number: `a₀, a₁, a₀a₁` for two places, and `a₀, a₁, a₀a₁, a₂, a₀a₂, a₁a₂, a₀a₁a₂` for three. -/
def firstHalves (L : Local n) (w : ℕ) : List Bit :=
  if w = 2 then [L.a 0, L.a 1, L.half (.first 0)]
  else [L.a 0, L.a 1, L.half (.first 0), L.a 2, L.half (.first 1), L.half (.first 2), L.half (.first 3)]

/-- The coefficients of the carry out of the first digit, in the order of `firstHalves`: the coefficients of
`[a + ρ ≥ 2^w]` as a polynomial over `ℤ/2` in the bits of the digit `a`, where `ρ` is the digit of `r`. For three places
and `ρ = 0, …, 7` these are the bytes 0x00, 0x80, 0x40, 0xE0, 0x10, 0x98, 0x54, 0xFE of the design, bit `S` for `a_S`. -/
def firstCoeffs (r : ℕ → Bit) (w : ℕ) : List Bit :=
  if w = 2 then [r 0 * r 1, r 1, r 0]
  else [r 0 * r 1 * r 2, r 1 * r 2, r 0 * r 2, r 2, r 0 * r 1, r 1, r 0]

set_option linter.unusedVariables false in
/-- The dealer's parts of a signer's relations for one coordinate, from that signer's values `L`, one relation for each
bit that the signer sends, at places `w` to `n - 1`: the first step reads the halves of the first digit and the mask at
`w`; the step at place `i + 1` reads `a_i`, `m_i`, the product `m_i a_i` and the mask at `i + 1`; and a top place `i` reads
`a_{b-1}`, `m_{b-1}` and the product `m_{b-1} a_{b-1}` of the last binary step, and `a_i`. The part is the same for both
signers; `ε` names the signer (0 for the first and 1 for the second). -/
def signerRel₁ (S : Shape) (ε : Fin 2) (L : Local S.n) : List (List Bit × Bit) :=
  (firstHalves L S.w, maskAt L.half S.w) ::
    ((List.range (S.b - S.w - 1)).map fun j =>
      (([L.a (S.w + j), maskAt L.half (S.w + j)], prodAt L.half (S.w + j) + maskAt L.half (S.w + j + 1)) :
        List Bit × Bit)) ++
    (List.range (S.n - S.b)).map fun j =>
      (([L.a (S.b - 1), maskAt L.half (S.b - 1), prodAt L.half (S.b - 1)], L.a (S.b + j)) : List Bit × Bit)

/-- The constant 1 of the first signer (`ε = 0`) and 0 of the second (`ε = 1`): only the first signer adds public constants. -/
def oneOf (ε : Fin 2) : Bit := if ε = 0 then 1 else 0

/-- The values `(α_i, β_i)` at the top place `i = b + j`, from the bits `r` and the opened bits `e`: `β_b = 1`, `α_b = 0`,
and with `t_i = e_i + r_i`, `β_{i+1} = (1 + t_i) β_i` and `α_{i+1} = t_i r_i + (1 + t_i) α_i`. A signer's share of the carry
into a top place `i` is `β_i` times its share of the carry into place `b`, plus `α_i` for the first signer. -/
def alphaBeta (S : Shape) (r e : ℕ → Bit) : ℕ → Bit × Bit
  | 0 => (0, 1)
  | j + 1 => ((e (S.b + j) + r (S.b + j)) * r (S.b + j) + (1 + e (S.b + j) + r (S.b + j)) * (alphaBeta S r e j).1,
      (1 + e (S.b + j) + r (S.b + j)) * (alphaBeta S r e j).2)

/-- The other signer's parts of the relations of signer `ε` for one coordinate, from `r`, the opened bits `e` (the sum of
the two bits sent at each place: the masked carry in a binary step, the sum bit at a top place) and the bits `sent` of
signer `ε`, by place. With `one = 1` for the first signer and 0 for the second: the first step has the coefficients of
`firstCoeffs` and the bit sent; the step at `i + 1` has `r_i + e_i, r_i` and the bit sent plus `one · r_i e_i`; and a top place
`i` has `β_i (r_{b-1} + e_{b-1}), β_i r_{b-1}, β_i` and the bit sent plus `one · (r_i + α_i + β_i r_{b-1} e_{b-1})`. -/
def signerRel₂ (S : Shape) (ε : Fin 2) (r e sent : ℕ → Bit) : List (List Bit × Bit) :=
  (firstCoeffs r S.w, sent S.w) ::
    ((List.range (S.b - S.w - 1)).map fun j =>
      (([r (S.w + j) + e (S.w + j), r (S.w + j)], sent (S.w + j + 1) + oneOf ε * (r (S.w + j) * e (S.w + j))) :
        List Bit × Bit)) ++
    (List.range (S.n - S.b)).map fun j =>
      (([(alphaBeta S r e j).2 * (r (S.b - 1) + e (S.b - 1)), (alphaBeta S r e j).2 * r (S.b - 1), (alphaBeta S r e j).2],
        sent (S.b + j) + oneOf ε * (r (S.b + j) + (alphaBeta S r e j).1 +
          (alphaBeta S r e j).2 * r (S.b - 1) * e (S.b - 1))) : List Bit × Bit)
end Rows

/-! ## Claims on the relations -/

/-- The bits that the two signers send at place `p` in a run in which both follow the adder, from their values `L₁` and `L₂`:
first the first signer's, then the second signer's. -/
def honest (S : Shape) (r : ℕ → Bit) (L₁ L₂ : Local S.n) (p : ℕ) : Bit × Bit :=
  (send S L₁ r p (shares S r L₁ L₂ p).1, send S L₂ r p (shares S r L₁ L₂ p).2)

/-- All relations of the three parties hold for one coordinate: the dealer's, between the two signers, and each signer's,
between the dealer and the other signer. The second signer's values are formed with the halves `h` that it received, and
`t₁`, `t₂` are the bits that the two signers sent, by place. -/
def AllHold (S : Shape) (iA iB iC : ℕ) (sA sB h : Seed S.n) (t₁ t₂ : ℕ → Bit) : Prop :=
  List.Forall₂ Holds (dealerRel₁ S (local₁ iA sA)) (dealerRel₂ S (local₂ iB sB h)) ∧
  List.Forall₂ Holds (signerRel₁ S 0 (local₁ iA sA)) (signerRel₂ S 0 (bit (iC + 1)) (fun p => t₁ p + t₂ p) t₁) ∧
  List.Forall₂ Holds (signerRel₁ S 1 (local₂ iB sB h)) (signerRel₂ S 1 (bit (iC + 1)) (fun p => t₁ p + t₂ p) t₂)

/-- **The shape.** The numbers of products of the relations depend on the shape alone, and both verifiers' parts have
them: 2 for each of the dealer's relations, and for a signer's relations `2^w - 1` in the first step, 2 in each later
binary step and 3 at each top place. -/
def Shapes : Prop := ∀ (S : Shape) (L : Local S.n) (ε : Fin 2) (r e t : ℕ → Bit), S.Ok →
  (dealerRel₁ S L).map (·.1.length) = List.replicate (S.n - 1 + firstCount S.w + (S.b - S.w)) 2 ∧
  (dealerRel₂ S L).map (·.1.length) = List.replicate (S.n - 1 + firstCount S.w + (S.b - S.w)) 2 ∧
  (signerRel₁ S ε L).map (·.1.length) = (2 ^ S.w - 1) :: List.replicate (S.b - S.w - 1) 2 ++ List.replicate (S.n - S.b) 3 ∧
  (signerRel₂ S ε r e t).map (·.1.length) = (2 ^ S.w - 1) :: List.replicate (S.b - S.w - 1) 2 ++ List.replicate (S.n - S.b) 3

/-- **Honest messages satisfy their relations.** For all indices and seeds, when the three parties follow the adder, all
relations hold, with the halves that the dealer dealt and the bits that the two signers sent. -/
def HonestHolds : Prop := ∀ (S : Shape) (iA iB iC : ℕ) (sA sB : Seed S.n), S.Ok → S.w < S.b →
  AllHold S iA iB iC sA sB (dealt S iA iB sA sB) (fun p => (honest S (bit (iC + 1)) (local₁ iA sA)
    (local₂ iB sB (dealt S iA iB sA sB)) p).1) (fun p => (honest S (bit (iC + 1)) (local₁ iA sA)
    (local₂ iB sB (dealt S iA iB sA sB)) p).2)

/-- **The dealer's relations fix its halves.** If all of the dealer's relations of a coordinate hold, between the first
signer's parts from its own values and the second signer's parts from its values with any received halves `h`, then `h` is
the honest dealer's halves at every dealt slot: the carries of `I_A + I_B` and the products of the bits of the sum and of
the masks, each plus the first signer's half. -/
def DealerFixed : Prop := ∀ (S : Shape) (iA iB : ℕ) (sA sB h : Seed S.n), S.Ok →
  List.Forall₂ Holds (dealerRel₁ S (local₁ iA sA)) (dealerRel₂ S (local₂ iB sB h)) →
  ∀ l, Dealt S l → h l = dealt S iA iB sA sB l

/-- **A signer's relations hold exactly for its honest bits.** All relations of signer `ε` of a coordinate hold, between
the dealer's parts from that signer's values `L` and the other signer's parts from `r`, the opened bits `e` and the bits `t`
that it sent, if and only if at each place from `w` to `n - 1` it sent the bit of an honest signer with the values `L` that
reads the other signer's bits `e + t`. So the relations of an honest signer hold whatever the other signer sent, and a
signer whose relations hold sent honest bits. The constant of `L` is that of signer `ε`. -/
def SignerFixed : Prop := ∀ (S : Shape) (ε : Fin 2) (L : Local S.n) (r e t : ℕ → Bit), S.Ok → S.w < S.b →
  L.one = oneOf ε → (List.Forall₂ Holds (signerRel₁ S ε L) (signerRel₂ S ε r e t) ↔
    ∀ p, S.w ≤ p → p < S.n → t p = sent S L r (fun q => e q + t q) p)

/-- **All relations give the rounding.** If all relations of the three parties hold for a coordinate, for any halves that
the second signer received and any bits that the two signers sent, then at each top place the sum of the two bits sent,
which both signers output, is the bit of `I_A + I_B + I_C + 1`. -/
def RelRounds : Prop := ∀ (S : Shape) (iA iB iC : ℕ) (sA sB h : Seed S.n) (t₁ t₂ : ℕ → Bit), S.Ok → S.w < S.b →
  AllHold S iA iB iC sA sB h t₁ t₂ → ∀ p, S.b ≤ p → p < S.n → t₁ p + t₂ p = bit (iA + iB + iC + 1) p

/-- **The design's sizes.** Under all relations, at the sizes of the design (19 places at precision 16 for the nonce, 18
places at precision 14 for `w₁`, first digits of three places), the output is the rounding `rnd` of `Statement.Round` of the
three pieces; and on the side of `w₁`, with `η_A` and `η_B` added to the top four bits of `I_A` and `I_B`, it is
`w₁ + η_A + η_B` modulo 16. -/
def RelDesign : Prop :=
  (∀ (x1 x2 x3 : ZMod (8 * q)) (sA sB h : Seed 19) (t₁ t₂ : ℕ → Bit),
    AllHold ⟨19, 16, 3⟩ (index 8 16 x1) (index 8 16 x2) (index 8 16 x3) sA sB h t₁ t₂ →
    outValue ⟨19, 16, 3⟩ (fun p => t₁ p + t₂ p) = (rnd 8 16 x1 x2 x3).val) ∧
  (∀ (x1 x2 x3 : ZMod (16 * q)) (ηA ηB : ZMod 16) (sA sB h : Seed 18) (t₁ t₂ : ℕ → Bit),
    AllHold ⟨18, 14, 3⟩ (index 16 14 x1 + 2 ^ 14 * ηA.val) (index 16 14 x2 + 2 ^ 14 * ηB.val) (index 16 14 x3)
      sA sB h t₁ t₂ →
    ((outValue ⟨18, 14, 3⟩ (fun p => t₁ p + t₂ p) : ℕ) : ZMod 16) = rnd 16 14 x1 x2 x3 + ηA + ηB)

/-! ## The honest parties as a host of a corrupt signer

A corrupt signer talks to the honest parties by calls, each answered by one bit for each coordinate. `dealt l` reads the
dealer's halves at slot `l` (only the second signer receives halves; the first signer's call reads 0). `peek` reads the
honest signer's bits at the current place. `reply v` sends the corrupt signer's bits `v` at the current place, after which
the honest signer moves on and the answer is its bits at the next place. The corrupt signer thus sees the honest signer's
bits at a place before it picks its own, and all of the dealer's halves at any time. The corrupt signer is any program
over these calls, with draws of its own (`Common.Prog`). Each host answers without draws, from a state drawn at the start,
so that a larger host can serve it place after place. -/

/-- A call of the corrupt signer to the honest parties. -/
inductive Call (n : ℕ) (ι : Type)
  /-- read the dealer's halves at slot `l` -/
  | dealt (l : Slot n)
  /-- read the honest signer's bits at the current place -/
  | peek
  /-- send the corrupt signer's bits `v` at the current place; the answer is the honest signer's bits at the next place -/
  | reply (v : ι → Bit)

/-- The answer to every call: one bit for each coordinate. -/
abbrev Ans {n} (ι : Type) (_ : Call n ι) : Type := ι → Bit

/-- A signer over a vector of coordinates: its values and `r` in each coordinate, the current place `p`, and its share of
the carry into place `p` in each coordinate. -/
structure Signer (ι : Type) (n : ℕ) where
  loc : ι → Local n
  r : ι → ℕ → Bit
  p : ℕ
  c : ι → Bit

namespace Signer
variable {ι : Type} (S : Shape)

/-- The signer at the first place after the first digit. -/
def init (loc : ι → Local S.n) (r : ι → ℕ → Bit) : Signer ι S.n := ⟨loc, r, S.w, fun x => start S (loc x) (r x)⟩

/-- Its bits at the current place, and 0 from place `n` on. -/
def bits (A : Signer ι S.n) : ι → Bit := fun x => if A.p < S.n then send S (A.loc x) (A.r x) A.p (A.c x) else 0

/-- The signer once the other signer's bits `v` at the current place are known; from place `n` on it stays. -/
def next (A : Signer ι S.n) (v : ι → Bit) : Signer ι S.n :=
  if A.p < S.n then { A with p := A.p + 1, c := fun x => move S (A.loc x) (A.r x) A.p (A.c x) (v x) } else A
end Signer

/-- The distribution of a program's result and of an observation `obs` of the host's last state, when the host `h` answers the
program's calls, without draws, from a state drawn from `st`. -/
def lawObs {Q σ α O : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) (st : PMF σ) (obs : σ → O)
    (A : Prog Q R α) : PMF (α × O) :=
  st.bind fun s => (lawWith (fun x s => PMF.pure (h x s)) A s).map fun r => (r.1, obs r.2)

section Host
variable {ι : Type} [Fintype ι] (S : Shape)

/-- The honest parties against a corrupt signer: the halves `h` that the corrupt signer may read (those of the dealer for a
corrupt second signer, and 0 for a corrupt first signer), and the honest signer. -/
def host : (x : Call S.n ι) → (ι → Slot S.n → Bit) × Signer ι S.n → (ι → Bit) × ((ι → Slot S.n → Bit) × Signer ι S.n)
  | .dealt l, s => (fun x => s.1 x l, s)
  | .peek, s => (s.2.bits S, s)
  | .reply v, s => ((s.2.next S v).bits S, (s.1, s.2.next S v))

/-- The start against a corrupt second signer, for indices `I_A, I_B, I_C` and seeds, in each coordinate: the dealer's
halves, and the first signer at the first place. -/
def start₂ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : (ι → Slot S.n → Bit) × Signer ι S.n :=
  (fun x => dealt S (iA x) (iB x) (sA x) (sB x), Signer.init S (fun x => local₁ (iA x) (sA x)) fun x => bit (iC x + 1))

/-- The start against a corrupt first signer: no halves, and the second signer, with the dealer's halves, at the first
place. -/
def start₁ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : (ι → Slot S.n → Bit) × Signer ι S.n :=
  (fun _ _ => 0, Signer.init S (fun x => local₂ (iB x) (sB x) (dealt S (iA x) (iB x) (sA x) (sB x)))
    fun x => bit (iC x + 1))

/-- The state of the honest parties with a record of the corrupt signer's first false bit: the halves that it may read,
the honest signer, the corrupt signer as it should be (reading the honest signer's bits), and the place of its first false
bit, if any. -/
structure Cut (ι : Type) (n : ℕ) where
  h : ι → Slot n → Bit
  hon : Signer ι n
  dev : Signer ι n
  cut : Option ℕ

/-- The honest parties with a record of the first false bit. A bit is false if in some coordinate it differs from the bit
of the corrupt signer as it should be. With `stop` false the answers are those of `host`. With `stop` true the answers to
`peek` and `reply` are 0 from the first false bit on: this is the cut host. It reads the corrupt signer's values to see a
false bit, so it is a device of the proofs and not a party. -/
def cutHost (stop : Bool) : (x : Call S.n ι) → Cut ι S.n → (ι → Bit) × Cut ι S.n
  | .dealt l, s => (fun x => s.h x l, s)
  | .peek, s => (if stop && s.cut.isSome then 0 else s.hon.bits S, s)
  | .reply v, s =>
    let s' : Cut ι S.n := ⟨s.h, s.hon.next S v, s.dev.next S (s.hon.bits S),
      if s.cut.isNone ∧ s.hon.p < S.n ∧ v ≠ s.dev.bits S then some s.hon.p else s.cut⟩
    (if stop && s'.cut.isSome then 0 else s'.hon.bits S, s')

/-- The start of the cut host against a corrupt second signer. -/
def cutStart₂ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : Cut ι S.n :=
  ⟨(start₂ S iA iB iC sA sB).1, (start₂ S iA iB iC sA sB).2,
    Signer.init S (fun x => local₂ (iB x) (sB x) (dealt S (iA x) (iB x) (sA x) (sB x))) (fun x => bit (iC x + 1)), none⟩

/-- The start of the cut host against a corrupt first signer. -/
def cutStart₁ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : Cut ι S.n :=
  ⟨(start₁ S iA iB iC sA sB).1, (start₁ S iA iB iC sA sB).2,
    Signer.init S (fun x => local₁ (iA x) (sA x)) (fun x => bit (iC x + 1)), none⟩

/-- **The record changes no answer.** With `stop` false the host with the record gives every program the distribution of `host`. -/
def CutReal : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (iA iB iC : ι → ℕ) (st : PMF ((ι → Seed S.n) × (ι → Seed S.n)))
    {α : Type} (A : Prog (Call S.n ι) (Ans ι) α),
  lawObs (cutHost S false) (st.map fun s => cutStart₂ S iA iB iC s.1 s.2) (fun _ => ()) A =
    lawObs (host S) (st.map fun s => start₂ S iA iB iC s.1 s.2) (fun _ => ()) A ∧
  lawObs (cutHost S false) (st.map fun s => cutStart₁ S iA iB iC s.1 s.2) (fun _ => ()) A =
    lawObs (host S) (st.map fun s => start₁ S iA iB iC s.1 s.2) (fun _ => ()) A

/-- **Identical until the first false bit.** For every program, the distribution of its result on the runs with no false bit, and
the chance of a false bit, are the same whether or not the host stops at the first false bit: for every function `φ` of
the result, its mean over the runs with no false bit is the same. -/
def CutSame : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (st : PMF (Cut ι S.n)) {α : Type}
    (A : Prog (Call S.n ι) (Ans ι) α) (φ : α → ENNReal), (∀ s ∈ st.support, s.cut = none) →
  ∑' r, lawObs (cutHost S true) st (fun s => s.cut) A r * (if r.2 = none then φ r.1 else 0) =
    ∑' r, lawObs (cutHost S false) st (fun s => s.cut) A r * (if r.2 = none then φ r.1 else 0)

/-- **Hiding until the first false bit** (proofs/nunatak.md, section 2.7, after the proof of Lemma 5). Against a corrupt second signer,
fix in each coordinate its index `I_B`, the index `I_C` and its seed `B`, and let seed `A` be uniform. Two values of `I_A`
with the same output bits in every coordinate give one distribution of the result of every program of the corrupt signer, jointly
with the place of its first false bit, when the host stops at that bit. The mirror holds for a corrupt first signer, with
seed `B` uniform and two values of `I_B`. After a false bit the honest signer's later bits depend on the low bits of
`I_A + I_B`, so no such claim holds for the host that does not stop; `LieHides` covers that host. -/
def CutHides : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (iC : ι → ℕ) {α : Type} (A : Prog (Call S.n ι) (Ans ι) α),
  S.Ok →
  (∀ (iA iA' iB : ι → ℕ) (sB : ι → Seed S.n),
    (∀ x p, S.b ≤ p → p < S.n → bit (iA x + iB x + iC x + 1) p = bit (iA' x + iB x + iC x + 1) p) →
    lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sA => cutStart₂ S iA iB iC sA sB) (fun s => s.cut) A =
      lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sA => cutStart₂ S iA' iB iC sA sB) (fun s => s.cut) A) ∧
  (∀ (iA iB iB' : ι → ℕ) (sA : ι → Seed S.n),
    (∀ x p, S.b ≤ p → p < S.n → bit (iA x + iB x + iC x + 1) p = bit (iA x + iB' x + iC x + 1) p) →
    lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sB => cutStart₁ S iA iB iC sA sB) (fun s => s.cut) A =
      lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sB => cutStart₁ S iA iB' iC sA sB) (fun s => s.cut) A)

/-- The simulator's state: in each coordinate fresh bits `u` and the output `g`, whose bit `p - b` is the output bit at
place `p`; the corrupt signer as it should be, reading the simulator's bits; whether the corrupt signer is the second
signer, which reads halves; and the place of the corrupt signer's first false bit, if any. -/
structure Sim (ι : Type) (n : ℕ) where
  u : ι → Seed n
  g : ι → ℕ
  dev : Signer ι n
  two : Bool
  cut : Option ℕ

/-- The simulator's bits at the current place: at a binary step the fresh bit at that place's mask slot, and at a top
place `p` the bit that gives the output bit `g_{p-b}` with the corrupt signer's bit as it should be. -/
def simBits (s : Sim ι S.n) : ι → Bit := fun x =>
  if s.dev.p < S.b then maskAt (s.u x) s.dev.p
  else if s.dev.p < S.n then bit (s.g x) (s.dev.p - S.b) + s.dev.bits S x else 0

/-- The simulator as a host: the halves are fresh bits at the dealt slots (0 for a corrupt first signer), the bits of the
steps are fresh, and the bits of the top places give the output with the corrupt signer's bits as they should be, whatever
it sent. It reads only the corrupt signer's values and the output. It records the first false bit, and with `stop` true
it answers 0 to `peek` and `reply` from that bit on, as the cut host does. -/
def simHost (stop : Bool) : (x : Call S.n ι) → Sim ι S.n → (ι → Bit) × Sim ι S.n
  | .dealt l, s => (fun x => if s.two && decide (Dealt S l) then s.u x l else 0, s)
  | .peek, s => (if stop && s.cut.isSome then 0 else simBits S s, s)
  | .reply v, s =>
    let s' : Sim ι S.n := ⟨s.u, s.g, s.dev.next S (simBits S s), s.two,
      if s.cut.isNone ∧ s.dev.p < S.n ∧ v ≠ s.dev.bits S then some s.dev.p else s.cut⟩
    (if stop && s'.cut.isSome then 0 else simBits S s', s')

/-- The simulator's start against a corrupt second signer with index `I_B`, index `I_C` and seed `B`: the corrupt signer as it
should be holds the simulator's fresh bits at the dealt slots as its received halves. -/
def simStart₂ (iB iC : ι → ℕ) (sB : ι → Seed S.n) (u : ι → Seed S.n) (g : ι → ℕ) : Sim ι S.n :=
  ⟨u, g, Signer.init S (fun x => local₂ (iB x) (sB x) fun l => if Dealt S l then u x l else 0)
    (fun x => bit (iC x + 1)), true, none⟩

/-- The simulator's start against a corrupt first signer with index `I_A`, index `I_C` and seed `A`. -/
def simStart₁ (iA iC : ι → ℕ) (sA : ι → Seed S.n) (u : ι → Seed S.n) (g : ι → ℕ) : Sim ι S.n :=
  ⟨u, g, Signer.init S (fun x => local₁ (iA x) (sA x)) (fun x => bit (iC x + 1)), false, none⟩

/-- **The simulator is the same until the first false bit.** For every program, the distribution of its result on the
runs with no false bit, and the chance of a false bit, are the same whether or not the simulator stops at the first false
bit: for every function `φ` of the result, its mean over the runs with no false bit is the same. With `CutReal`,
`CutSame` and `CutSim`, the hosts that do not stop give the same distribution on the runs with no false bit. -/
def SimSame : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (st : PMF (Sim ι S.n)) {α : Type}
    (A : Prog (Call S.n ι) (Ans ι) α) (φ : α → ENNReal), (∀ s ∈ st.support, s.cut = none) →
  ∑' r, lawObs (simHost S true) st (fun s => s.cut) A r * (if r.2 = none then φ r.1 else 0) =
    ∑' r, lawObs (simHost S false) st (fun s => s.cut) A r * (if r.2 = none then φ r.1 else 0)

/-- **The simulator until the first false bit.** Against a corrupt second signer, with seed `A` uniform, the host that
stops at the first false bit gives every program of the corrupt signer the distribution of its result, jointly with the
place of its first false bit, that the simulator gives when it also stops at the first false bit and holds the true output
`g = ⌊(I_A + I_B + I_C + 1) / 2^b⌋` in each coordinate. The simulator reads only the corrupt signer's values and `g`. The
mirror holds for a corrupt first signer, with seed `B` uniform. -/
def CutSim : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (iA iB iC : ι → ℕ) {α : Type}
    (A : Prog (Call S.n ι) (Ans ι) α), S.Ok →
  (∀ sB : ι → Seed S.n,
    lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sA => cutStart₂ S iA iB iC sA sB) (fun s => s.cut) A =
      lawObs (simHost S true) ((unif (ι → Seed S.n)).map fun u => simStart₂ S iB iC sB u
        fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) (fun s => s.cut) A) ∧
  (∀ sA : ι → Seed S.n,
    lawObs (cutHost S true) ((unif (ι → Seed S.n)).map fun sB => cutStart₁ S iA iB iC sA sB) (fun s => s.cut) A =
      lawObs (simHost S true) ((unif (ι → Seed S.n)).map fun u => simStart₁ S iA iC sA u
        fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) (fun s => s.cut) A)

/-- Fresh uniform bits in one coordinate, as a corrupt signer would receive them: the bits of a seed at the dealt slots as
halves (0 elsewhere), and as bits by place the seed's bits at the mask slots of the binary steps and the bits of a number
below `2^(n - b)` at the top places (0 elsewhere). -/
def freshView (S : Shape) (ug : Seed S.n × Fin (2 ^ (S.n - S.b))) : (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun l => if Dealt S l then ug.1 l else 0,
    fun p => if S.w ≤ p ∧ p < S.b then maskAt ug.1 p else if S.b ≤ p ∧ p < S.n then bit ug.2.val (p - S.b) else 0)

/-- **Fresh bits under lies, in one coordinate.** Fix the low `b` bits `lo` of the
hidden index, any bits `r` of `I_C + 1`, the corrupt signer's index and seed, and any bits `t` that the corrupt signer
sends, by place. With the honest pair's seed and the top bits `U` of the hidden index `lo + 2^b U` uniform, what the corrupt
signer receives in the coordinate has the distribution of fresh uniform bits (`freshView`), one for each bit sent: for a
corrupt second signer, the dealer's halves and the first signer's bits at places `w` to `n - 1`; for a corrupt first
signer, the second signer's bits there. The claim is for bits `r` and `t` fixed before the draw. -/
def Uniform : Prop := ∀ (S : Shape) (lo : ℕ) (r t : ℕ → Bit), S.Ok → S.w < S.b → lo < 2 ^ S.b →
  (∀ (iB : ℕ) (sB : Seed S.n),
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun su => (dealt S (lo + 2 ^ S.b * su.2.val) iB su.1 sB,
      fun p => if S.w ≤ p ∧ p < S.n then sent S (local₁ (lo + 2 ^ S.b * su.2.val) su.1) r t p else 0)) =
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (freshView S)) ∧
  (∀ (iA : ℕ) (sA : Seed S.n),
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun su => fun p => if S.w ≤ p ∧ p < S.n then
      sent S (local₂ (lo + 2 ^ S.b * su.2.val) su.1 (dealt S iA (lo + 2 ^ S.b * su.2.val) sA su.1)) r t p else 0) =
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun ug => (freshView S ug).2))

/-- **Hiding under lies** (Lemma 5 of proofs/nunatak.md). Against a corrupt second signer, fix in each coordinate its index
`I_B`, the index `I_C`, its seed `B` and the low `b` bits `lo` of `I_A`, and let seed `A` and the top bits `U` of `I_A = lo + 2^b U`
be uniform, for a shape with a binary step before the top places. Then every program of the corrupt signer, which may lie at any place, has the distribution of its result that it has
against the simulator with fresh uniform bits and a uniform output. The mirror holds for a corrupt first signer, with seed
`B` and the top bits of `I_B` uniform. This is a claim on the distribution of what the corrupt signer receives alone: after a false
bit, what it receives and the true output are not tied together as in the simulator, where what it receives fixes the
output. In the design the top bits are uniform because the
hidden piece is uniform, or, on the side of `w₁`, because of the mask `η`. -/
def LieHides : Prop := ∀ (S : Shape) {ι : Type} [Fintype ι] (lo iC : ι → ℕ) {α : Type} (A : Prog (Call S.n ι) (Ans ι) α),
  S.Ok → S.w < S.b → (∀ x, lo x < 2 ^ S.b) →
  (∀ (iB : ι → ℕ) (sB : ι → Seed S.n),
    lawObs (host S) ((unif ((ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))))).map fun su =>
        start₂ S (fun x => lo x + 2 ^ S.b * (su.2 x).val) iB iC su.1 sB) (fun _ => ()) A =
      lawObs (simHost S false) ((unif ((ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))))).map fun ug =>
        simStart₂ S iB iC sB ug.1 fun x => (ug.2 x).val) (fun _ => ()) A) ∧
  (∀ (iA : ι → ℕ) (sA : ι → Seed S.n),
    lawObs (host S) ((unif ((ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))))).map fun su =>
        start₁ S iA (fun x => lo x + 2 ^ S.b * (su.2 x).val) iC sA su.1) (fun _ => ()) A =
      lawObs (simHost S false) ((unif ((ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))))).map fun ug =>
        simStart₁ S iA iC sA ug.1 fun x => (ug.2 x).val) (fun _ => ()) A)
end Host
end Nunatak.Engine.Adder
