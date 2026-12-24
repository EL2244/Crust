import Ogive.Statement.Three.Bound
import Ogive.Statement.Integers
/-! # The test on a grid, coded halves and masked counts (sections 1 to 3)

Rows, shares, the key check, coded halves, Cell, Open, Steer, exact counts and the weight wt are those of Ogive (Ogive/Statement/Row, Three/Game
and Exact). A row has cells (L = 0), the grid u₁ = ln 2 / 2^g and the circle of G = 2^bits counts. The
printed rows have g = 5 and nine or ten bits. This file adds the number E with its chain, the window, and the number v that opens. -/
noncomputable section
namespace Glaze.Committees
open Classical Finset Function Common Real MeasureTheory Ogive
open scoped ENNReal
open AllLive (wt shift)

/-- The chain n_c and the window W of a row, beside its range and the choices of the proof (the order α, the cut and the upper tail). -/
structure Test extends Three.Choice where (chain W : ℕ)
variable (ρ : Row) (τ : Test)

/-! ## The number E -/
/-- The ideal low part, on 2^g values with masses in proportion to ϱ^i. -/
def lowLaw : PMF (Fin (2 ^ ρ.g)) := let w (i : Fin (2 ^ ρ.g)) : ℝ≥0∞ := .ofReal (ρ.ϱ ^ i.val)
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else pure 0
/-- E° = 2^g E_hi + E_lo, where E_hi counts the leading ones among n_c fair bits. -/
def ideal : PMF ℕ := do let i ← lowLaw ρ; let b ← unif (Fin τ.chain → Bool); pure (2 ^ ρ.g * ones b + i)
/-- The number that steps 1 to 4 of the circuit give on plain bits. The index is kept if its threshold has a one at the place of the first zero of the coin, which
is the place that the prefix products mark. Section 3.1 of proofs/glaze-committees.md takes the first one, and both have one law. -/
def number (idx : Fin (2 ^ ρ.g)) (coin : Fin 80 → Bool) (chain : Fin τ.chain → Bool) : ℕ :=
  let t := Alias.of (lowMasses ρ.g)
  2 ^ ρ.g * ones chain + if ones coin < 80 ∧ (t.thr.getD idx 0).testBit (79 - ones coin) then idx.val else t.alias.getD idx 0
def numberLaw : PMF ℕ := (fun x => number ρ τ x.1 x.2.1 x.2.2) <$> unif (Fin (2 ^ ρ.g) × (Fin 80 → Bool) × (Fin τ.chain → Bool))

/-! ## Window and range -/
/-- The integer v lies in the window, and the residue v passes. -/
def Test.Inside (v : ℤ) : Prop := 0 ≤ v ∧ v < τ.W
def Test.Passes {ρ : Row} (v : ρ.Circle) : Prop := v.val < τ.W
def Test.InRange (n : ℤ) : Prop := τ.low ≤ n ∧ n ≤ τ.high
/-- The three conditions on the range in section 2 of proofs/glaze-committees.md. -/
def Ranged : Prop := τ.low ≤ 0 ∧ τ.high + τ.W ≤ 2 ^ ρ.g * τ.chain ∧ 2 ^ ρ.g * τ.chain + (2 ^ ρ.g - 1) - τ.low ≤ (ρ.G : ℤ) - 1

/-! ## The claims -/
/-- **Lemma 1 (dither).** The dither of a uniform U has the distribution function of the density in proportion to ϱ^(-x) on [0, 1). The mean of ϱ to the rounded
value is ϱ^t at each real t. The mean of ϱ to the count of a group is e^(θ - Λ/3), for X = 3 x_G and each challenge with ν² ≤ B². -/
def Dither : Prop := ∀ ρ : Row,
  (∀ x ∈ Set.Icc (0 : ℝ) 1, volume {U : unitInterval | dither ρ.g U ≤ x} = .ofReal ((ρ.ϱ ^ (-x) - 1) / (ρ.ϱ⁻¹ - 1))) ∧
  (∀ t : ℝ, ∫⁻ U : unitInterval, .ofReal (ρ.ϱ ^ ⌊t + dither ρ.g U⌋) = .ofReal (ρ.ϱ ^ t)) ∧
  ∀ y c X, let ν₂ : ℝ := wt (shift c X) (shift c X) / (288 * ρ.V); let θ : ℝ := -(wt y (shift c X) / (96 * ρ.V)) - ν₂ / 2
    ν₂ ≤ ρ.B ^ 2 → mean (ρ.exactCount y c X) (fun n => .ofReal (ρ.ϱ ^ n)) = .ofReal (exp (θ - ρ.Λ / 3))
/-- **The masses of E°:** geometric below 2^g n_c, twice as large on the next 2^g values, and zero above. -/
def Masses : Prop := ∀ ρ τ k, ideal ρ τ k = .ofReal ((if k < 2 ^ ρ.g * τ.chain then 1 else if k < 2 ^ ρ.g * (τ.chain + 1) then 2 else 0) * ((1 - ρ.ϱ) * ρ.ϱ ^ k))
/-- **The window.** For a total n in the range, the residue of E - n passes exactly when the integer lies in the window, and then E < 2^g n_c. -/
def Window : Prop := ∀ ρ τ, Ranged ρ τ → ∀ E < 2 ^ ρ.g * (τ.chain + 1), ∀ n, τ.InRange n →
  (τ.Passes (ρ := ρ) ((E - n : ℤ) : ρ.Circle) ↔ τ.Inside (E - n)) ∧ (τ.Inside (E - n) → E < 2 ^ ρ.g * τ.chain)
/-- **ε_E.** At g = 5 and for each chain, the masses of the circuit's number are at most 1 + 2^-76.3 times those of E°. -/
def Excess : Prop := ∀ ρ τ, ρ.g = 5 → RatioLe (.ofReal (1 + 2 ^ (-76.3 : ℝ))) (numberLaw ρ τ) (ideal ρ τ)

/-- **Shares.** The responses z_G = y_G + c (3 x_G)₁ / 3 of the three groups sum modulo q to the nonces plus c times the key. -/
def Shares : Prop := ∀ (Γ : Setting) (s : Γ.Party → Pair) (S : Three.Seats Γ), Seated .three S → ∀ (c : Rime.Challenge) (y : Fin 3 → Vec 5 ℤ),
  ∑ g, (modq (y g) + (3 : Fq)⁻¹ • modq (scale c (Three.triple s S g).1)) = modq (∑ g, y g + scale c (∑ v, s v).1)
/-- The common mask at the three places. -/
def common {β : Type} [Neg β] (R : β) : Fin 3 → β := ![R, R, -R]
/-- **Coded halves, and Lemma 3 (e) in case II.** Each decoded half is a sum of two brackets, and with no brackets it is the sum of the three halves. The common mask spans
the kernel of the decoding, so under a uniform one the three messages read their contents through the decoded vector alone. -/
def Halves : Prop := ∀ (α β : Type) [AddCommGroup α] [AddCommGroup β] [Fintype β],
  (∀ (br : α → β) I II, Form.three.add (Form.three.part br I II) = (br (I 0 + I 2) + br (I 1), br (II 0 + II 1) + br (II 2))) ∧
  (∀ I II : Fin 3 → β, Form.three.add (Form.three.part id I II) = (∑ g, I g, ∑ g, II g)) ∧
  (∀ m : Fin 3 → β, Form.three.add m = 0 ↔ ∃ R, m = common R) ∧
  ∀ m m' : Fin 3 → β, Form.three.add m = Form.three.add m' → (m + common ·) <$> unif β = (m' + common ·) <$> unif β
section
variable {C : Type} [AddCommGroup C] [Fintype C] (H : Finset (Fin 3)) (r n : Fin 3 → C)
/-- What a pool and Score show of one attempt: e = E + Σ r_G and the values o_G = - r_G - n_G, where the groups in H have uniform masks and the others the masks r. -/
def masked (E : C) : PMF (C × (Fin 3 → C)) :=
  (fun m => let r' g := if g ∈ H then m g else r g; (E + ∑ g, r' g, fun g => -r' g - n g)) <$> unif (Fin 3 → C)
/-- The same from v and the counts of the other groups: a uniform e first, then uniform values for H, of which the one at l completes the sum to v. -/
def drawn (l : Fin 3) (v : C) : PMF (C × (Fin 3 → C)) := do
  let e ← unif C; let m ← unif (Fin 3 → C); let o g := if g ∈ H then m g else -r g - n g
  pure (e, update o l (v - e - ∑ g ∈ univ.erase l, o g))
end
/-- **The values o of hidden groups** (Lemma 2 (d) and Game 10, on ideal masks). With one hidden group or more, e is uniform, and e with all values o shows
v = E - Σ n_G and nothing else of E and the hidden counts. -/
def Masks : Prop := ∀ (C : Type) [AddCommGroup C] [Fintype C] (H : Finset (Fin 3)) (l : Fin 3), l ∈ H → ∀ (r n : Fin 3 → C) (E : C),
  masked H r n E = drawn H r (fun g => if g ∈ H then 0 else n g) l (E - ∑ g, n g)
end Glaze.Committees
