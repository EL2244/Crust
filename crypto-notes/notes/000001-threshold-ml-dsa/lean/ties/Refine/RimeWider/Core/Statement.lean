import Refine.RimeWider.Statement.Sums
import Pingo.Ramp.Statement.Embeds
import CorrelatedParts.Statement.Signer
/-! # The two lattice steps of the proof for the ramp, at the rows of the specification

Theorem 2 of proofs/rime-wider.md has two steps that read numbers of a row. Game 9 replaces accept bits by coins and released sums by draws
that do not read the hidden pieces, and Game 11 replaces the image of the key by a uniform vector. These claims hold both steps at the
numbers, tables and integer tests that the code computes.

* `Hidden` is Lemmas 5 and 10, on the four rows with all holder sets. The draws, the game and the reduction are those of `Pingo.Ramp`,
  whose rows serve for their sizes alone. The reduction there takes 22 squared steps of the grid, so the errors have variances up to
  `ρ² - 2⁻¹⁵`, where that file has `ρ² - 2⁻¹⁸`. Its margins are priced at `ρ² - 2⁻¹⁰`, which lies in this range (`Met`).
* `Released` is Lemma 9 (a) and (d) with Theorem 1 of proofs/rime-wider-tables.md, on all five rows and for each count of honest signers
  from `T - f` to `T`. `Splits` gives the split of the honest rests that it asks for. It holds at the row's own `V`, and at the orders 181 and 255.
  `Lost` adds up many calls.

Draws are exact, pads are rounded normal values (`RoomLocal.padNear`), coins are uniform and `A` is uniform or good. No game with sessions joins the two
claims, and masks, key generation and the family of 30,000 holder sets in `Hidden` stay on paper. -/
noncomputable section
namespace Refine.RampCore
open Classical Common Real
open Refine.RimeWider (Row nine KeyCheck Accepts Fills Parties share rest cut estimate)
open Finset hiding image
open scoped ENNReal
open AllLive (Filter shift)
open CorrelatedParts (Good)
open JointTest (around keyOnly)
open Pingo (mlweC)
open Pingo.Ramp (spread Reader reading rounding advantage int frac)

/-! ## The hidden sum -/
/-- The group size, variances and weights of a row. -/
def key (ρ : Row) : Pingo.Ramp :=
  ⟨ρ.s, (ρ.piece.1.1, ρ.piece.2.1), (ρ.noise.1.1, ρ.noise.2.1), match ρ.estimates with | .weighed β₀ β₁ β₂ => [β₀, β₁, β₂] | _ => []⟩
/-- A row of Pingo with the sizes of `ρ`. -/
def Sized (ρ : Row) (τ : Pingo.Coin.Row) : Prop := τ ∈ Pingo.Coin.rows ∧ τ.N = ρ.N ∧ τ.active = ρ.T ∧ τ.f = ρ.f
/-- Deviations of the errors of MLWE. -/
def Narrow (a : ℝ × ℝ) : Prop := 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 ^ 2 ≤ 7.04 ^ 2 - 1 / 2 ^ 15 ∧ a.2 ^ 2 ≤ 1.403 ^ 2 - 1 / 2 ^ 15
/-- **Lemmas 5 and 10.** Fix a set `U` of `f` parties.
1. The variance `ϱ²` lies within 0.01% above `7.04²` and `1.403²`, in squared steps of `2⁻¹⁰`.
2. Given the pieces of `U` and all estimates, the hidden sum is a Gaussian vector of variance `ϱ²` on the grid, within `exp 2⁻²¹⁰` both ways.
3. A game that reads the draws through these values, and through the fraction and the image of the hidden sum plus a shift of its choice, is
   bounded by MLWE with continuous errors and the same game on uniform values.
4. So is key-only forgery under the sum of all pieces, with SelfTargetMSIS of ML-DSA-65 as the second term. -/
def Hidden : Prop := ∀ ρ ∈ nine.take 4, let K := key ρ; (∃ τ, Sized ρ τ) ∧ ∀ τ, Sized ρ τ → ∀ U : Finset (Fin τ.N), #U = ρ.f →
  let ϱ := K.onRow τ spread
  (ϱ.1 / (1024 * 7.04) ^ 2 ∈ Set.Icc 1 1.0001 ∧ ϱ.2 / (1024 * 1.403) ^ 2 ∈ Set.Icc 1 1.0001) ∧
  (∀ Ψ : K.Draw τ → Pair → ℝ≥0∞,
    let dealt := mean (K.draw τ) fun d => Ψ (d.opened U) (d.hidden U)
    let fresh := mean (K.draw τ) fun d => mean (around (√ϱ.1, √ϱ.2) ((d.opened U).centre U)) (Ψ (d.opened U))
    dealt ≤ .ofReal (exp (2⁻¹ ^ 210)) * fresh ∧ fresh ≤ .ofReal (exp (2⁻¹ ^ 210)) * dealt) ∧
  ∀ a, Narrow a →
    (∀ (Q : Type) (R : Q → Type) (E : Env Q R) (G : Reader K τ Q R), E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 14) *
      (mlweC a (reading E rounding (G.reduce U a)) + E.Pr do G.ideal U (← sample (unif _)) (← sample (unif _)))) ∧
    ∀ shape B, keyOnly ((K.deal τ shape).map fun d => (K.seen U d.1, d.2)) B ≤
      (1 + 2⁻¹ ^ 14) * (advantage U a (JointTest.accepting B) + World.rom.stmsis65 (JointTest.solving (K.blind U) B))

/-! ## Accept bits and released sums -/
section
variable (ρ : Row) (A : Mat) (c : Rime.Challenge)
/-- A nonce given its image `w`, with its accept bit on the scaled rest `r`. -/
def tested (r : Pair) (w : Vec 6 Fq) : PMF (Pair × Bool) := do
  let y ← given (gauss₂ √(32 * ρ.V) √ρ.V) (Common.image A · = w); let pad ← RoomLocal.rounded; let coin ← unif (Rime.B 8)
  pure (y, decide (Accepts ρ y c r pad (List.ofFn coin)))
/-- `Z = ∑ ȳᵢ + c s`, given the images and that all `h` honest signers accept. -/
def released {h : ℕ} (r : Fin h → Pair) (w : Fin h → Vec 6 Fq) (s : Pair) : PMF Pair :=
  (each h fun i => given (tested ρ A c (r i) (w i)) (·.2 = true)).map fun y => ∑ i, (y i).1 + shift c s
/-- The Gaussian of covariance `h Σ` around `-c o / D` on the coset of `u`. -/
def target (h : ℕ) (o : Pair) (u : Vec 6 Fq) : PMF Pair :=
  given (Ladder.gaussAt √(h * (32 * ρ.V)) √(h * ρ.V) (fun j => -(shift c o).1 j / ρ.D, fun j => -(shift c o).2 j / ρ.D)) (Common.image A · = u)
end
/-- Table 1 of proofs/rime-wider-tables.md: `10⁴ p`, and each order with `-100 log₂ Ξ*`. -/
def printed : List (ℕ × List (ℕ × ℕ)) := [(7794, [(181, 6127), (255, 5939)]), (7911, [(181, 6102), (255, 5936)]),
  (8039, [(181, 6104), (255, 5966)]), (8092, [(181, 6132), (255, 6008)]), (7818, [(181, 6190), (255, 6066)])]
/-- **Lemma 9 with the certified tables.** For a good matrix, a challenge that passes the filter and rests that pass the key check, an
accept bit lies within the Rényi sum `1 + 2⁻⁸⁹` of a coin whose bias `p` is a number of the row. If the scaled rests of `h` honest signers sum to
`D s + o`, the released sum lies within `1 + Ξ*` of a Gaussian that reads `o` and the image of `s` alone. -/
def Released : Prop := ∀ x ∈ (nine.take 5).zip printed, let ρ := x.1
  ∃ p : ℝ, |p - x.2.1 / 10 ^ 4| ≤ 1 / 10 ^ 4 ∧ ∀ A o, Good A → Filter (sampleInBall o) → let c := sampleInBall o; ∀ a ∈ x.2.2,
    (∀ r w, KeyCheck ρ r → renyi a.1 ((tested ρ A c r w).map (·.2)) (MomentMatching.coin (.ofReal p)) ≤ 1 + 1 / 2 ^ 89) ∧
    ∀ h ∈ Icc (ρ.T - ρ.f) ρ.T, ∀ (r : Fin h → Pair) w s o', (∀ i, KeyCheck ρ (r i)) → ∑ i, r i = ρ.D • s + o' →
      renyi a.1 (released ρ A c r w s) (target ρ A c h o' (∑ i, w i + scale c (Common.image A s))) ≤ 1 + .ofReal (2 ^ (-(a.2 : ℝ) / 100))

/-- **Lemma 4, with the known part written out.** Let `C` be the corrupt set, `U` any set around it, and `s` the sum of the pieces that no party of `U` holds. The rests of the
honest signers of `S` are as many as `Released` asks, and they sum to `D ⌊s⌋ + o`, where `o` reads the fraction of `s`, the other pieces and the estimates. -/
def Splits : Prop := ∀ φ, ∀ ρ ∈ nine.take 5, Fills φ ρ → ∀ S, ρ.Quorum S → ∀ C U : Parties, C ⊆ U → ∀ p ζ : ℕ → Pair,
  let s := ∑ m ∈ range (ρ.holders φ).length with Disjoint (ρ.holders φ)[m]! U, p m
  let others (m : ℕ) := if Disjoint (ρ.holders φ)[m]! U then 0 else p m
  (#C ≤ ρ.f → #(S \ C) ∈ Icc (ρ.T - ρ.f) ρ.T) ∧ ∑ i ∈ S \ C, rest φ ρ p i S ζ =
    ρ.D • int s + (ρ.L • frac s + ∑ i ∈ S \ C, (share φ ρ others i S - cut φ ρ i S (estimate φ ρ p ζ)))

/-! ## Many calls -/
/-- A call of Game 9: an accept bit on a rest, or a released sum on the rests `r` with their split into `s` and `k`. The caller picks all values. -/
inductive Ask
  | bit (o : Out) (r : Pair) (w : Vec 6 Fq)
  | sum (o : Out) (h : ℕ) (r : Fin h → Pair) (w : Fin h → Vec 6 Fq) (s k : Pair)
namespace Ask
abbrev Reply : Ask → Type | bit .. => Bool | sum .. => Pair
def isBit : Ask → Bool | bit .. => true | sum .. => false
variable (ρ : Row) (A : Mat) (p : ℝ)
/-- The premises of `Released`. -/
def Fits : Ask → Prop
  | bit o r _ => Filter (sampleInBall o) ∧ KeyCheck ρ r
  | sum o h r _ s k => Filter (sampleInBall o) ∧ h ∈ Icc (ρ.T - ρ.f) ρ.T ∧ (∀ i, KeyCheck ρ (r i)) ∧ ∑ i, r i = ρ.D • s + k
/-- The answer after the step reads no rest, and of `s` the image alone. -/
def after : (x : Ask) → PMF x.Reply
  | bit .. => MomentMatching.coin (.ofReal p)
  | sum o h _ w s k => target ρ A (sampleInBall o) h k (∑ i, w i + scale (sampleInBall o) (Common.image A s))
def honest : (x : Ask) → PMF x.Reply
  | bit o r w => (tested ρ A (sampleInBall o) r w).map (·.2)
  | sum o _ r w s _ => released ρ A (sampleInBall o) r w s
/-- The answer before the step. A call that does not fit is answered as after it. -/
def before (x : Ask) : PMF x.Reply := if x.Fits ρ then x.honest ρ A else x.after ρ A p
end Ask
/-- The chance that `B` ends on true under the answers `f`. -/
def played (f : (x : Ask) → PMF x.Reply) (B : Prog Ask Ask.Reply Bool) : ℝ≥0∞ := lawWith (fun x (_ : Unit) => (f x).map (·, ())) B () (true, ())
/-- **What Game 9 loses at `2⁶⁴` sessions.** A caller asks for at most `T K 2⁶⁴` bits and `2⁶⁶` sums, each call after the answers before it. A chance of
`2⁻¹⁹²` after the step is then at most 1.28, 1.32, 1.22, 1.10 and 0.99 bits larger before it. Each call draws nonces of its own. That a session may draw
the nonces of a release as late as this is on paper, with the factor for images. -/
def Lost : Prop := ∀ x ∈ (nine.take 5).zip [128, 132, 122, 110, 99], let ρ := x.1
  ∃ p : ℝ, ∀ A, Good A → ∀ B, Law.Calls Ask.isBit B (ρ.T * ρ.K * 2 ^ 64) → Law.Calls (!·.isBit) B (2 ^ 66) →
    played (Ask.after ρ A p) B ≤ .ofReal (2 ^ (-192 : ℝ)) → played (Ask.before ρ A p) B ≤ .ofReal (2 ^ ((x.2 : ℕ) / 100 - 192 : ℝ))

/-! ## Witnesses and controls -/
/-- The priced widths are narrow. A good matrix and a challenge that passes the filter exist, and on each row the scaled rest `D s` passes the key check for some `s ≠ 0`. -/
def Met : Prop := Narrow (√(7.04 ^ 2 - 1 / 2 ^ 10), √(1.403 ^ 2 - 1 / 2 ^ 10)) ∧ (∃ A, Good A) ∧ (∃ o, Filter (sampleInBall o)) ∧
  ∃ s : Pair, s ≠ 0 ∧ ∀ ρ ∈ nine.take 5, KeyCheck ρ (ρ.D • s)
/-- On each row a caller asks for a bit and a sum that fit, on a rest that is not zero. It meets the counts of one call each and no smaller ones, and it ends on its bit. -/
def Pinned : Prop := ∃ o, ∃ s : Pair, s ≠ 0 ∧ ∀ ρ ∈ nine.take 5,
  let x := Ask.bit o (ρ.D • s) 0; let y := Ask.sum o ρ.T (fun _ => ρ.D • s) 0 (ρ.T • s) 0
  let B : Prog Ask Ask.Reply Bool := .ask x fun b => .ask y fun _ => .ret b
  x.Fits ρ ∧ y.Fits ρ ∧ Law.Calls Ask.isBit B 1 ∧ Law.Calls (!·.isBit) B 1 ∧ ¬ Law.Calls Ask.isBit B 0 ∧ ¬ Law.Calls (!·.isBit) B 0 ∧
  ∀ A p, played (Ask.after ρ A p) B = MomentMatching.coin (.ofReal p) true ∧
    played (Ask.before ρ A p) B = (tested ρ A (sampleInBall o) (ρ.D • s) 0).map (·.2) true
/-- Controls. With noises of 1% less variance the hidden sum falls under the priced widths. With one more corrupt party it keeps 0.54, 0.63, 0.73 and
0.78 of its variance, within 0.005. -/
def Needed : Prop := ∀ x ∈ (nine.take 4).zip [54, 63, 73, 78], let ρ := x.1
  let ϱ (f : ℕ) (v w : ℝ) := spread ((ρ.N - f).choose ρ.g) ((ρ.N - f).choose ρ.s) (ρ.g.choose ρ.s) v w
  ∀ y ∈ [(ρ.piece.1.1, ρ.noise.1.1, (7.04 : ℝ)), (ρ.piece.2.1, ρ.noise.2.1, 1.403)],
    ϱ ρ.f y.1 (0.99 * y.2.1) < 2 ^ 20 * (y.2.2 ^ 2 - 1 / 2 ^ 10) ∧ |ϱ (ρ.f + 1) y.1 y.2.1 / ϱ ρ.f y.1 y.2.1 - (x.2 : ℕ) / 100| ≤ 0.005
end Refine.RampCore
