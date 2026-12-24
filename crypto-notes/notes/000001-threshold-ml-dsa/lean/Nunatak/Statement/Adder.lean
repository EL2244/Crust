import Nunatak.Statement.Round
import Common.Prog
import Mathlib.Tactic.DeriveFintype
/-! # The adder of the secure rounding, for one coordinate

The rounding of a sum of three pieces (`Statement.Round`) is the top `κ` bits of `I(X_A) + I(X_B) + I(X_C) + 1` modulo
`2^(b + κ)`. Three parties compute it for each coordinate. The *dealer* knows pieces `A` and `B`, the first *evaluator*
knows pieces `A` and `C`, and the second evaluator knows pieces `B` and `C`. The dealer adds the indices of `A` and `B` in
the clear. What remains is a binary addition of the number `a = I(X_A) + I(X_B)`, which the dealer knows, and the number
`r = I(X_C) + 1`, which both evaluators know. At its end both evaluators learn the top bits of `a + r`.

A bit `x` is *shared* when the first evaluator holds `x₁` and the second `x₂` with `x = x₁ + x₂` in `ℤ/2`. Seed `A` is
shared by the dealer and the first evaluator, and seed `B` by the dealer and the second evaluator. To *deal* a bit `x`
that it knows, the dealer takes the first evaluator's half `x₁` from seed `A` and sends `x₂ = x + x₁` to the second
evaluator. A *mask* `m = m₁ + m₂` takes `m₁` from seed `A` and `m₂` from seed `B`, and costs nothing to send.

1. *Dealt carries.* The dealer deals the carries `k₁, …, k_{n-1}` of `I(X_A) + I(X_B)`. So the first evaluator holds
   `A_i + k_i⁽¹⁾` and the second `B_i + k_i⁽²⁾`, which are shares of the bit `a_i = A_i + B_i + k_i` of `a`.
2. *First digit.* The dealer deals every product of two or more of the bits of `a` in the first digit, which covers two
   or three places. The carry out of the digit is a sum of these products and of single bits of `a`, with coefficients
   that both evaluators read from `r`, so each evaluator computes a share of it.
3. *Binary steps.* At each place from the end of the first digit to `b - 1`, the evaluators hold shares of the carry `c`
   into the place. Each sends its share plus its half of a fresh mask `m`, so both learn `e = c + m`. The dealer has dealt
   the product `m a_p`, and the next carry is again a sum of shares and public values.
4. *Top bits.* At each place from `b` on, the evaluators exchange their shares of the sum bit `s_p = a_p + r_p + c_p` with
   no mask, and both learn it. The carry out is then a sum of shares and public values.

The dealer receives nothing. Both evaluators output the bits `s_b, …, s_{n-1}` (`Correct`, `Rounds`). Each evaluator
receives only fresh uniform bits under a mask, and the top bits, which it outputs anyway (`Fresh`, `Hides`). The count of
bits sent is `4b - 6 + 3κ` (`Count`). On the side of `w₁` the masks `η_A` and `η_B` are added to the top bits of
`I(X_A)` and `I(X_B)`, by the dealer and by the evaluator that holds the piece. This is the same adder on other inputs, and it
outputs `w₁ + η_A + η_B` (`Masked`). Each evaluator lacks one of the masks, which the design draws uniformly, so the output
is meant to hide `w₁`; `Masked` states the value alone, and no claim here states this hiding. Every dealt half goes to the
second evaluator. A half sent to the first evaluator would escape the hash that
fixes the dealer's proof of correct dealing, and a few hundred such bits can cancel any error, so the design forbids it.

**What is not covered.** The claims are for parties that follow the adder, with uniform seeds, over private links. A
dealer that flips one dealt half flips an output bit, and nothing here notices. A dealer that reads the link between the
evaluators learns carries of `I(X_C)` and the output, since it knows both halves of each mask. The design pads each link
and checks each bit by a distributed proof. Neither is stated here, and no claim ties the adder to the ideal
preprocessing of the games. Steps of radix 4 are not covered. -/
noncomputable section
namespace Nunatak.Adder
open Classical Common Finset

/-- A bit, in `ℤ/2`: exclusive or is `+` and and is `*`. -/
abbrev Bit := ZMod 2

/-- The bit at place `i` of a number. -/
def bit (x i : ℕ) : Bit := ((x / 2 ^ i : ℕ) : Bit)

/-- The majority of three bits, which is the carry out of a place of a binary addition. -/
def maj (x y z : Bit) : Bit := x * y + x * z + y * z

/-- The carries of the sum of two numbers, given by their bits: none into place 0, and into place `i + 1` the majority of
the two bits and the carry at place `i`. -/
def carries (x y : ℕ → Bit) : ℕ → Bit
  | 0 => 0
  | i + 1 => maj (x i) (y i) (carries x y i)

/-- The shape of one adder: `n` places in all (`n_b` in proofs/nunatak.md), of which the top `n - b` are output (`κ`), and a
first digit of `w` places. Binary steps run at places `w` to `b - 1`, and top bits at places `b` to `n - 1`. -/
structure Shape where
  n : ℕ
  b : ℕ
  w : ℕ

/-- A shape that the adder runs: a first digit of two or three places, within the `b` low places. -/
def Shape.Ok (S : Shape) : Prop := (S.w = 2 ∨ S.w = 3) ∧ S.w ≤ S.b ∧ S.b ≤ S.n

/-- The slots of the dealer's dealt bits and of the masks. -/
inductive Slot (n : ℕ)
  /-- the carry `k_i` of `I(X_A) + I(X_B)` -/
  | carry (i : Fin n)
  /-- a product of bits of `a` for the first digit -/
  | first (j : Fin 4)
  /-- the mask of the binary step at place `i` -/
  | mask (i : Fin n)
  /-- the product `m a_i` for the binary step at place `i` -/
  | prod (i : Fin n)
  deriving DecidableEq, Fintype

/-- A seed: one bit for each slot. Seed `A` gives the first evaluator's half of each dealt bit and of each mask, and seed
`B` the second evaluator's half of each mask. -/
abbrev Seed (n : ℕ) := Slot n → Bit

section Read
variable {n : ℕ} (f : Slot n → Bit) (i : ℕ)
/-- The bit of `f` at the carry slot of place `i`: 0 at place 0, where nothing is dealt, and beyond the last place. -/
def carryAt : Bit := if h : 0 < i ∧ i < n then f (.carry ⟨i, h.2⟩) else 0
/-- The bit of `f` at the mask slot of place `i`, and 0 beyond the last place. -/
def maskAt : Bit := if h : i < n then f (.mask ⟨i, h⟩) else 0
/-- The bit of `f` at the product slot of place `i`, and 0 beyond the last place. -/
def prodAt : Bit := if h : i < n then f (.prod ⟨i, h⟩) else 0
end Read

/-- The bits of `a = I_A + I_B` as the dealer forms them: `a_i = A_i + B_i + k_i`. -/
def aBits (iA iB i : ℕ) : Bit := bit iA i + bit iB i + carries (bit iA) (bit iB) i

/-- The number of products dealt for a first digit of `w` places: all products of two or more of its `w` bits, one for
two places and four for three. -/
def firstCount (w : ℕ) : ℕ := 2 ^ w - w - 1

/-- The products for the first digit, from the bits `a`: `a₀a₁`; and for three places also `a₀a₂`, `a₁a₂` and `a₀a₁a₂`. -/
def firstProducts (a : ℕ → Bit) (j : Fin 4) : Bit :=
  match j.val with
  | 0 => a 0 * a 1
  | 1 => a 0 * a 2
  | 2 => a 1 * a 2
  | _ => a 0 * a 1 * a 2

/-- The slots at which the dealer deals a bit: the carries `k₁, …, k_{n-1}`, the products of the first digit, and one
product for each binary step. -/
def Dealt (S : Shape) : Slot S.n → Prop
  | .carry i => 0 < i.val
  | .first j => j.val < firstCount S.w
  | .mask _ => False
  | .prod i => S.w ≤ i.val ∧ i.val < S.b

/-- The bit that the dealer deals at each slot, from the bits `a` of `I_A + I_B`, its carries `k` and the masks `m`. -/
def dealtValue {n : ℕ} (a k m : ℕ → Bit) : Slot n → Bit
  | .carry i => k i
  | .first j => firstProducts a j
  | .mask _ => 0
  | .prod i => m i * a i

/-- What one evaluator holds: the bits `own` of the index that it shares with the dealer (`I_A` for the first evaluator,
`I_B` for the second), its half of each dealt bit and of each mask, by slot, and `one`, which is 1 for the first evaluator
and 0 for the second, so that exactly one of them adds each public constant. Both evaluators run the code below on
their own values. -/
structure Local (n : ℕ) where
  own : ℕ → Bit
  half : Slot n → Bit
  one : Bit

namespace Local
variable {n : ℕ} (L : Local n) (r : ℕ → Bit)

/-- The share of the bit `a_i`: its own bit plus its half of the dealt carry `k_i`. -/
def a (i : ℕ) : Bit := L.own i + carryAt L.half i

/-- The share of the carry out of a first digit of `w` places, from the shares of its bits and of the dealt products,
with coefficients read from `r`. For two places the carry is `r₁a₁ + r₀r₁a₀ + r₀a₀a₁`, and for three places
`r₀r₁r₂a₀ + r₁r₂a₁ + r₂a₂ + r₀r₂a₀a₁ + r₀r₁a₀a₂ + r₁a₁a₂ + r₀a₀a₁a₂`. -/
def firstDigit (w : ℕ) : Bit :=
  if w = 2 then r 1 * L.a 1 + r 0 * r 1 * L.a 0 + r 0 * L.half (.first 0)
  else r 0 * r 1 * r 2 * L.a 0 + r 1 * r 2 * L.a 1 + r 2 * L.a 2 + r 0 * r 2 * L.half (.first 0) +
    r 0 * r 1 * L.half (.first 1) + r 1 * L.half (.first 2) + r 0 * L.half (.first 3)

/-- The share of the carry out of a binary step at place `p`, once both evaluators know `e = c + m`: the carry
`maj(a_p, r_p, c) = (r_p + e) a_p + r_p m + m a_p + r_p e`, where `m a_p` was dealt. -/
def step (p : ℕ) (e : Bit) : Bit := (r p + e) * L.a p + r p * maskAt L.half p + prodAt L.half p + r p * e * L.one

/-- The share of the sum bit `s_p = a_p + r_p + c_p` at a top place, from the share `c` of the carry into it. -/
def top (p : ℕ) (c : Bit) : Bit := L.a p + r p * L.one + c

/-- The share of the carry out of a top place, once both evaluators know `s = s_p`. With `t = s + r_p = a_p + c_p`, the
carry is `r_p` if `t = 1` and `c_p` if `t = 0`. -/
def topCarry (p : ℕ) (s c : Bit) : Bit := (s + r p) * r p * L.one + (1 + s + r p) * c

/-- The bit that an evaluator with share `c` of the carry into place `p` sends to the other: in a binary step its share
plus its half of the mask, at a top place its share of `s_p`, and nothing (0) in the first digit. -/
def sends (S : Shape) (L : Local S.n) (p : ℕ) (c : Bit) : Bit :=
  if S.w ≤ p ∧ p < S.b then c + maskAt L.half p else if S.b ≤ p then L.top r p c else 0
end Local

/-- The shares of the carry into place `p`, the first evaluator's and the second's, for `w ≤ p ≤ n`. -/
def shares (S : Shape) (r : ℕ → Bit) (L₁ L₂ : Local S.n) : ℕ → Bit × Bit
  | 0 => (L₁.firstDigit r S.w, L₂.firstDigit r S.w)
  | p + 1 =>
    if p + 1 ≤ S.w then (L₁.firstDigit r S.w, L₂.firstDigit r S.w)
    else
      let c := shares S r L₁ L₂ p
      if p < S.b then
        let e := (c.1 + maskAt L₁.half p) + (c.2 + maskAt L₂.half p)
        (L₁.step r p e, L₂.step r p e)
      else
        let s := L₁.top r p c.1 + L₂.top r p c.2
        (L₁.topCarry r p s c.1, L₂.topCarry r p s c.2)

/-- All that is sent in one run. The dealer receives nothing. -/
structure Run (n : ℕ) where
  /-- the dealer's halves to the second evaluator, by slot, and 0 where nothing is dealt -/
  dealer : Slot n → Bit
  /-- the first evaluator's bits to the second, by place -/
  fromE₁ : Fin n → Bit
  /-- the second evaluator's bits to the first, by place -/
  fromE₂ : Fin n → Bit

/-- One run of the adder on the indices `iA`, `iB`, `iC` of the three pieces and the seeds `sA`, `sB`. -/
def run (S : Shape) (iA iB iC : ℕ) (sA sB : Seed S.n) : Run S.n :=
  let m (i : ℕ) : Bit := maskAt sA i + maskAt sB i
  let toE₂ : Slot S.n → Bit := fun l =>
    if Dealt S l then dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) m l + sA l else 0
  let r := bit (iC + 1)
  let L₁ : Local S.n := ⟨bit iA, sA, 1⟩
  let L₂ : Local S.n := ⟨bit iB, fun l => match l with | .mask i => sB (.mask i) | l => toE₂ l, 0⟩
  { dealer := toE₂
    fromE₁ := fun p => L₁.sends r S p (shares S r L₁ L₂ p).1
    fromE₂ := fun p => L₂.sends r S p (shares S r L₁ L₂ p).2 }

/-- The bit at place `p` that both evaluators output: the sum of the two bits exchanged there. -/
def Run.out {n : ℕ} (ρ : Run n) (p : Fin n) : Bit := ρ.fromE₁ p + ρ.fromE₂ p

/-- The output read as a number: the sum of `out_p 2^(p - b)` over the places `p` from `b` on. -/
def Run.value (S : Shape) (ρ : Run S.n) : ℕ :=
  ∑ p : Fin S.n, if S.b ≤ p.val then (ρ.out p).val * 2 ^ (p.val - S.b) else 0

/-- **Correctness.** For all indices and all seeds, the bit that the evaluators output at each place from `b` on is that
bit of `I_A + I_B + I_C + 1`. -/
def Correct : Prop := ∀ (S : Shape) (iA iB iC : ℕ) (sA sB : Seed S.n), S.Ok →
  ∀ p : Fin S.n, S.b ≤ p.val → (run S iA iB iC sA sB).out p = bit (iA + iB + iC + 1) p

/-- **The rounding.** On the indices at precision `b` of three pieces of `ℤ/2^κ q`, the evaluators output the rounding
`rnd (2^κ) b` of `Statement.Round`, for every `κ` and every shape with `n = b + κ`. -/
def Rounds : Prop := ∀ (κ b w : ℕ) (x1 x2 x3 : ZMod (2 ^ κ * q)) (sA sB : Seed (b + κ)), Shape.Ok ⟨b + κ, b, w⟩ →
  Run.value ⟨b + κ, b, w⟩ (run ⟨b + κ, b, w⟩ (index (2 ^ κ) b x1) (index (2 ^ κ) b x2) (index (2 ^ κ) b x3) sA sB) =
    (rnd (2 ^ κ) b x1 x2 x3).val

/-- The numbers of the design: the nonce rounds `ℤ/8q` at precision 16 (19 places), and `w₁` rounds `ℤ/16q` at precision
14 (18 places), each with a first digit of three places. The second clause is the adder with no masks `η`, whose output
`w₁` the signers must not learn before the message. The design runs the masked form, `Masked`. -/
def Design : Prop :=
  (∀ (x1 x2 x3 : ZMod (8 * q)) (sA sB : Seed 19),
    Run.value ⟨19, 16, 3⟩ (run ⟨19, 16, 3⟩ (index 8 16 x1) (index 8 16 x2) (index 8 16 x3) sA sB) =
      (rnd 8 16 x1 x2 x3).val) ∧
  (∀ (x1 x2 x3 : ZMod (16 * q)) (sA sB : Seed 18),
    Run.value ⟨18, 14, 3⟩ (run ⟨18, 14, 3⟩ (index 16 14 x1) (index 16 14 x2) (index 16 14 x3) sA sB) =
      (rnd 16 14 x1 x2 x3).val)

/-- **The masked high bits.** With `η_A` and `η_B` added to the top four bits of the indices of `A` and `B`, the evaluators
output `w₁ + η_A + η_B` modulo 16. -/
def Masked : Prop := ∀ (x1 x2 x3 : ZMod (16 * q)) (ηA ηB : ZMod 16) (sA sB : Seed 18),
  ((Run.value ⟨18, 14, 3⟩ (run ⟨18, 14, 3⟩ (index 16 14 x1 + 2 ^ 14 * ηA.val) (index 16 14 x2 + 2 ^ 14 * ηB.val)
    (index 16 14 x3) sA sB) : ℕ) : ZMod 16) = rnd 16 14 x1 x2 x3 + ηA + ηB

/-- What the second evaluator receives under a mask: the dealer's halves, and the first evaluator's bits in the steps. -/
def Run.masked₂ (S : Shape) (ρ : Run S.n) : (Slot S.n → Bit) × (Fin S.n → Bit) :=
  (ρ.dealer, fun p => if p.val < S.b then ρ.fromE₁ p else 0)
/-- What the first evaluator receives under a mask: the second evaluator's bits in the steps. -/
def Run.masked₁ (S : Shape) (ρ : Run S.n) : Fin S.n → Bit := fun p => if p.val < S.b then ρ.fromE₂ p else 0
/-- A seed read at the dealt slots, and at the mask slots of the binary steps, with 0 elsewhere. -/
def fresh₂ (S : Shape) (u : Seed S.n) : (Slot S.n → Bit) × (Fin S.n → Bit) :=
  (fun l => if Dealt S l then u l else 0, fun p => if S.w ≤ p.val ∧ p.val < S.b then u (.mask p) else 0)
/-- A seed read at the mask slots of the binary steps, with 0 elsewhere. -/
def fresh₁ (S : Shape) (u : Seed S.n) : Fin S.n → Bit := fun p => if S.w ≤ p.val ∧ p.val < S.b then u (.mask p) else 0

/-- **Fresh bits.** Whatever the indices and the seed that an evaluator holds, what it receives under a mask is
distributed as fresh uniform bits, one for each bit sent. For the second evaluator, with seed `A` uniform, these are the
dealer's halves and the first evaluator's bits in the steps; for the first evaluator, with seed `B` uniform, the second
evaluator's bits in the steps. -/
def Fresh : Prop := ∀ (S : Shape) (iA iB iC : ℕ), S.Ok →
  (∀ sB : Seed S.n, (unif (Seed S.n)).map (fun sA => (run S iA iB iC sA sB).masked₂ S) = (unif (Seed S.n)).map (fresh₂ S)) ∧
  (∀ sA : Seed S.n, (unif (Seed S.n)).map (fun sB => (run S iA iB iC sA sB).masked₁ S) = (unif (Seed S.n)).map (fresh₁ S))

/-- **Privacy.** All that an evaluator receives depends on the index that it lacks only through the output. For the second
evaluator, with its own index `I_B`, `I_C` and seed `B` fixed and seed `A` uniform, any two values of `I_A` that give the
same output bits give the same distribution of the dealer's halves and the first evaluator's bits. Likewise for the first
evaluator, with seed `B` uniform, and `I_B`. The dealer receives nothing. -/
def Hides : Prop := ∀ (S : Shape) (iC : ℕ), S.Ok →
  (∀ (iA iA' iB : ℕ) (sB : Seed S.n),
    (∀ p, S.b ≤ p → p < S.n → bit (iA + iB + iC + 1) p = bit (iA' + iB + iC + 1) p) →
    (unif (Seed S.n)).map (fun sA => ((run S iA iB iC sA sB).dealer, (run S iA iB iC sA sB).fromE₁)) =
      (unif (Seed S.n)).map (fun sA => ((run S iA' iB iC sA sB).dealer, (run S iA' iB iC sA sB).fromE₁))) ∧
  (∀ (iA iB iB' : ℕ) (sA : Seed S.n),
    (∀ p, S.b ≤ p → p < S.n → bit (iA + iB + iC + 1) p = bit (iA + iB' + iC + 1) p) →
    (unif (Seed S.n)).map (fun sB => (run S iA iB iC sA sB).fromE₂) =
      (unif (Seed S.n)).map (fun sB => (run S iA iB' iC sA sB).fromE₂))

/-- **The count.** Nothing is sent outside the dealt slots, and in the first digit neither evaluator sends; the dealer
sends one bit at each dealt slot, and each evaluator one bit at each place from `w` on. In all this is `4b - 6 + 3κ` bits,
with `κ = n - b`, for a first digit of two or three places. -/
def Count : Prop := ∀ S : Shape, S.Ok →
  (∀ (iA iB iC : ℕ) (sA sB : Seed S.n),
    (∀ l, ¬ Dealt S l → (run S iA iB iC sA sB).dealer l = 0) ∧
    ∀ p : Fin S.n, p.val < S.w → (run S iA iB iC sA sB).fromE₁ p = 0 ∧ (run S iA iB iC sA sB).fromE₂ p = 0) ∧
  #{l : Slot S.n | Dealt S l} + 2 * #{p : Fin S.n | S.w ≤ p.val} = 4 * S.b + 3 * (S.n - S.b) - 6
end Nunatak.Adder
