import Cost.Statement.Terms
import Rime.Counted.Claim
/-! # Rime with counted reductions: witnesses

The hypotheses of the claims can be met, with ML-DSA-87 as code (Stocked). The sampler in the proof cuts the Gaussian
at 64 widths and is no program. Wins shows only that the game can be won: its adversary guesses, against a broken
identity scheme that calls no hash and is not ML-DSA-87. It tests no term of the bound. The quantum parts of Wins and Slot are classical in substance: no clause
asks for a query in superposition.

No witness runs key generation or a session, forges a signature of ML-DSA-87, or has a right side under 1. At the
counts of counts_met with 2^72 moves and 2^81 classical queries, one term of the right side alone is about 2^-30 at 2
of 2 with Gaussian pieces and about 2^-22 at 4 of 5 with the standard's pieces, and at 2^128 queries the bound is void
(computed, not proved). The cap on the bits of queries is met only by an adversary that makes none. No clause bounds
the length of a move of key generation, of recovery or of an output. That the codes are one to one is proved, and that
they compute nothing is read from their definitions. No witness concerns the table of numbers, the prices or the
programs. -/
open Cost Rime.Model
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Witness
open Classical Finset Function Common Rime Cost.Circuit
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Coded Output Signs Replies Ans)
open Cost.Data (code)

/-- The hypotheses of Given, gathered. -/
def Hyps (x : Caps) (D : Val → PMF ℤ) : Prop := x.ρ ∈ Rime.rows ∧ x.S.Ok x.b ∧ Short x ∧ Bound.Fit (G := x.G) x.U x.dl ∧
  1 / 2 ^ 1000 ≤ x.ε ∧ Samples x D ∧ x.W.qG + x.W.qRun + x.W.qOff + x.W.qC + x.W.qS + x.N + x.B + x.b + x.lam + x.tries + x.q < 2 ^ 256
/-- These are all the hypotheses of Given. -/
def Opened : Prop := ∀ claim, Given claim → ∀ x D, Hyps x D → claim x D
/-- The hypotheses of Later are met at the orders 1,024 and the largest counts that the world allows, with the count qH
that Printed asks for. -/
def Chosen (x : Caps) : Prop := ∀ claim, Later x claim → ∃ e k, claim 1024 1024 e k ∧ k.qH = x.q ∧ k.qRun = x.W.qRun ∧
  k.qG = x.W.qG ∧ k.qOff = (x.W.qOff - 1) / 2 ∧ k.qC = x.W.qC ∧ k.qS = x.W.qS
/-- A claim for each row, corrupt set of fewer than t parties, honest party h, ML-KEM, F and counts that sum to under
2^254, with one offer or more. -/
def Worlds (P : ∀ ρ : Row, World ρ.n → Kit → Fin 256 → Bool → Prop) : Prop := ∀ ρ ∈ Rime.rows, ∀ (W₀ : World ρ.n) k suite weak,
  #W₀.C < ρ.t → W₀.h ∉ W₀.C → 1 ≤ W₀.qOff → W₀.qG + W₀.qRun + W₀.qOff + W₀.qC + W₀.qS < 2 ^ 254 → P ρ W₀ k suite weak
/-- In each such world the hypotheses hold with ML-DSA-87 as code, at all caps that sum to under 2^254. -/
def Stocked : Prop := Worlds fun ρ W₀ k suite weak => ∀ N B tries q, N + B + tries + q < 2 ^ 254 → 1 ≤ tries → ∃ U dl D,
  let x : Caps := ⟨ρ, W₀, k, suite, Shake.Stock.scheme _, U, dl, weak, N, B, 16206, 2 ^ 15, tries, q, 1 / 2 ^ 1000⟩
  Hyps x D ∧ Chosen x

/-- A quantum adversary of the game. -/
abbrev Quantum (x : Caps) := Quantum.Attacker (Keys x.ρ x.W) (Call x) (Shake.Replies x.ρ x.W Bytes x.L) (Shake.Output x.ρ x.W Bytes)
/-- In each such world some identity scheme that calls no hash has an adversary that makes no query, meets Brief and the
premises on classical and on quantum adversaries, and wins with a chance above 0 under both notions, both readings of
the cap on runs, and as printed. In the proof Verify always passes and the adversary guesses. -/
def Wins : Prop := Worlds fun ρ W₀ k suite weak => ∃ S U dl D,
  let x : Caps := ⟨ρ, W₀, k, suite, S, U, dl, weak, 1, 2 ^ 21, 0, 0, 1, 0, 1 / 2 ^ 1000⟩
  Hyps x D ∧ Chosen x ∧ ∃ Q : Quantum x, Brief x Q.shadow ∧ Q.Caps Sum.isLeft 1 0 0 0 ∧
    (∀ i, Law.Calls Sum.isLeft (Q.shadow i) 0 ∧ Writes Sum.isLeft (Q.shadow i) 0) ∧ ∀ e n least,
    0 < (Shake.game e x.C x.S n least weak).chance Q.shadow ∧ 0 < Shake.Least.printed e x.C x.S n least weak Q.shadow
/-- A quantum adversary that makes one query and gives a named output. The clause asks for no superposition, and the
output does not depend on the answer. -/
def Slot : Prop := ∀ (x : Caps) (a : Shake.Output x.ρ x.W Bytes), (Data.code a).size ≤ x.B → ∃ Q : Quantum x,
  Q.Caps Sum.isLeft 1 1 1 0 ∧ ¬ Q.Caps Sum.isLeft 1 0 1 0 ∧ Brief x Q.shadow ∧
  ∀ i, ¬ Law.Calls Sum.isLeft (Q.shadow i) 0 ∧ Leaves (· = a) (Q.shadow i)

/-- The code of a type is one to one. -/
def Inj (α : Type) [Data α] : Prop := Injective (Data.code : α → Val)
/-- The codes are one to one: the adversary's values, those of the five problems, and those of the library. -/
def Apart : Prop := ∀ x : Caps,
  (Inj (Keys x.ρ x.W) ∧ Inj (Call x) ∧ (∀ z, Inj (Shake.Replies x.ρ x.W Bytes x.L z)) ∧ Inj (Shake.Output x.ρ x.W Bytes)) ∧
  (Inj (B 2592) ∧ Inj (Hash ⊕ Signed × Key) ∧ (∀ z, Inj (Signs x.L Bytes z)) ∧ Inj (Option (Signed × Bytes))) ∧
  (Inj (B 1568 × B 1568 × Key) ∧ Inj (B 1568) ∧ Inj (Option Key) ∧ Inj Bool ∧ Inj Use ∧ (∀ u : Use, Inj u.Ans) ∧
    Inj (Mat × Vec 6 Fq) ∧ Inj Bytes ∧ Inj Out ∧ Inj Solution) ∧
  Inj (Bool × Fin 5 × ℤ) ∧ Inj (Key × Bytes × Bytes × Key) ∧ Inj (B 2592 × Bytes × Bytes × Bytes) ∧ Inj (Option Bytes) ∧
    Inj Dig ∧ Inj (B 1568 × B 3168) ∧ Inj (B 1568 × Key) ∧ Inj (B 3168 × B 1568) ∧ Inj (Key × ℕ × ℕ × Dig) ∧ Inj Block
/-- Each input of a reduction and each reply from below lies within the bounds that Fast names. -/
def Fits : Prop := ∀ x D, Hyps x D → let input (α : Type) [Data α] := ∀ i : α, (Data.code i).size ≤ 2 ^ 18
  let reply (α : Type) [Data α] := ∀ r : α, (Data.code r).size ≤ 2 ^ 23
  (input (B 2592) ∧ input (B 1568 × B 1568 × Key) ∧ input Unit ∧ input (Mat × Vec 6 Fq)) ∧
  (∀ z, reply (Signs x.L Bytes (.inl z))) ∧ (∀ xi c m r, Leaves (fun s => (Data.code s).size ≤ 2 ^ 23) (x.S.sign xi c m r)) ∧
  reply (Option Key) ∧ (∀ u : Use, reply u.Ans) ∧ reply Out

/-- Each query lies in each register of its kind that holds its string. A string of n bytes is a number of 8 n + 1 bits. -/
def Sites : Prop := ∀ (x : Caps) (y : Bytes) w, 8 * y.length + 1 ≤ w →
  ∀ z ∈ [(.inl (.inl y) : Call x), .inl (.inr y)], (site (kind x z) w).Holds (Data.code z)
/-- The shapes of answer hold each reply of an oracle. -/
def Answers : Prop := ∀ (x : Caps) (z : Hash) (r : Shake.Replies x.ρ x.W Bytes x.L (.inl z)), (answer x (kind x (.inl z))).Holds (Data.code r)
/-- The lent shapes hold the values of the private streams and the replies of the hashes below, and no call below is laid
in the other three games. -/
def Lends : Prop := ∀ x : Caps,
  (∀ D y i j t u, (lends x i).out (some j) t = some u → ∀ v, t.Holds v → ∀ w ∈ ((library x D y i).law j v).support, u.Holds w) ∧
  (∀ t u, (lends x 0).out none t = some u → ∀ z, t.Holds (Data.code z) → ∀ r : Signs x.L Bytes z, u.Holds (Data.code r)) ∧
  (∀ i ∈ [1, 2, 3], ∀ t, (lends x i).out none t = none) ∧ ∀ t u, (lends x 4).out none t = some u → ∀ r : Out, u.Holds (Data.code r)
/-- The library does lend these shapes. -/
def Gives : Prop := ∀ x : Caps, (∀ i t, (lends x i).out (some 2) t = some (answer x 0) ∧ (lends x i).out (some 3) t = some (answer x 1)) ∧
  (∀ j < 2, ∀ w, (lends x 0).out none (site j w) = some (answer x j)) ∧ ∀ t, (lends x 4).out none t = some (answer x 2)
/-- The pass forward: the shape that the layout gives holds each result of a run whose calls are codes. -/
def Sound : Prop := ∀ (x : Caps) D y a g c t v (z : Laid), t.Holds v →
  let sound (i : ℕ) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ q, Data (R' q)] := z ∈ lay (lends x i) a g c t →
    Ends R' (library x D y i) (2 ^ 23) (fun _ _ => True) (run (library x D y i) c v) 0 →
    Ends R' (library x D y i) (2 ^ 23) (fun r _ => z.out.Holds r.1) (run (library x D y i) c v) 0
  sound 0 (Signs x.L Bytes) ∧ sound 1 Decaps ∧ sound 2 Use.Ans ∧ sound 3 Nothing ∧ sound 4 fun _ : Bytes => Out
/-- The pass back: in each of the five libraries the needed part of a result follows from what the layout pays to read,
and the permutations that a circuit pays cover the wires that it reads of an answer. -/
def Back : Prop := ∀ x : Caps, (∀ D y, let E := library x D y
    Follows (lends x 0) (Signs x.L Bytes) (E 0) (2 ^ 23) ∧ Follows (lends x 1) Decaps (E 1) (2 ^ 23) ∧
    Follows (lends x 2) Use.Ans (E 2) (2 ^ 23) ∧ Follows (lends x 3) Nothing (E 3) (2 ^ 23) ∧
    Follows (lends x 4) (fun _ : Bytes => Out) (E 4) (2 ^ 23)) ∧
  ∀ j (d : Need), d.cut (answer x j).width ≤ (if j = 0 then 1344 else 1088) * perms x j d + 1
/-- The gains of classical and of quantum adversaries meet the two premises on signs in the first branch of Against. -/
def Gained : Prop := let met (v : Gains) := Keygen.Pos v ∧ ∀ k n m μ, 0 ≤ v.freshX k n m μ
  (∀ q, met (Gains.counted q)) ∧ ∀ q d h, met (Gains.quantum q d h)
/-- All clauses of this file, with the claim that a cap on queries gives the premise Bounds. -/
def Claims : Prop := (Opened ∧ Stocked) ∧ (Wins ∧ Slot) ∧ (Hop.Meets ∧ Gained) ∧ (Apart ∧ Fits) ∧ (Sites ∧ Answers) ∧
  (Lends ∧ Gives) ∧ Sound ∧ Back
end Rime.Counted.Witness
