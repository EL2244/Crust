import Pingo.Ramp.Statement.Embeds
import Pingo.Statement.Sized
import Pingo.Statement.Completes
import Pingo.Squares.Statement.Shape

/-! # Pingo: the table of ramp keys, rests in integers, and the key check as a program

* `Columns` ties the numbers of `Statement/Ramp` to the printed table, and proves its derived columns but `L`, which `RampRows` has.
* `Rests` shows that a rest is the integer vector of ShareAndRest over `D = 2¹⁰ L`, and counts the weights that it puts on pieces and noises.
  With independent draws of the variances `v` and `w`, these counts give the column "rest".
* `Checked` puts the integer program Shape in the dealer: `κ` is its output, and the dealer deals until its test passes.
* `RampSigns` says that deals meet the premises of an honest run. It does not say that a run ends in a signature.
* `WholeRamp` is the claim on forgery for the protocol with its engine. It and `CheckedSized` count forgery at approval.
* `CheckedSized` is the bound in numbers for this dealer, at the premise of `proofs/pingo-keys.md`.

**Limits.** The variance of a discrete Gaussian is read as its parameter. No claim reads the column "rest", which sizes `B`. The factor `R` is free
here, and `Statement/Written` gives it a number. The file `proofs/pingo-keys.md` measures rates of 99.3% or more on nine rows, in samples of 10 to 1,000 keys.
MLWE at these widths is an assumption of its own. -/
noncomputable section
namespace Pingo.Ramp
open Classical Finset Real
open Common Common.Threshold Coin JointTest

/-- The printed columns: `v` and `w` in units of `ρ²`, the counts of hidden pieces and groups, `√v₀`, the variance of a rest over `ρ²`, and
the deviations of the whole key. -/
structure Printed where (v w : ℚ) (hidden groups least : ℕ) (rest : ℚ) (whole : ℕ × ℕ)
def printed : List Printed := [
  ⟨3.648, 4.134, 1, 3, 1511, 1.5015, 43, 9⟩, ⟨5.36, 12.3, 1, 10, 1511, 1.6611, 76, 16⟩, ⟨0.1272, 4.21, 10, 10, 516, 0.3654, 15, 3⟩,
  ⟨6.099, 41.87, 1, 35, 1510, 1.7438, 107, 22⟩, ⟨6.607, 41.25, 1, 35, 1511, 1.8890, 203, 42⟩,
  ⟨0.1682, 0.5508, 35, 35, 416, 0.2895, 43, 9⟩, ⟨0.1676, 17.49, 36, 84, 535, 0.5371, 122, 25⟩,
  ⟨0.06398, 1.36, 126, 84, 315, 0.2377, 65, 13⟩, ⟨0.006919, 4.678, 1716, 286, 123, 0.1746, 134, 28⟩,
  ⟨0.0005744, 11.18, 24310, 680, 36, 0.1394, 247, 51⟩]
/-- `ρ²` in squared steps, in both parts. -/
def hard : ℚ × ℚ := (7.2 ^ 2 * 2 ^ 20, 1.475 ^ 2 * 2 ^ 20)
/-- A variance in units of `ρ²`, as integers that are rounded up. -/
def steps (x : ℚ) : ℕ × ℕ := (⌈x * hard.1⌉₊, ⌈x * hard.2⌉₊)

variable (K : Ramp) (ρ : Row)
/-- `w_k`, the weight of the estimates on a piece with `k` holders in the active set. -/
def weight (k : ℕ) : ℕ := ∑ a ∈ range K.s, K.beta.getD a 0 * (k - 1).choose a * (holders ρ - k).choose (K.s - 1 - a)
/-- The weight that a rest keeps on such a piece. -/
def kept (k : ℕ) : ℚ := 1 / k - K.weight ρ k / 2 ^ 20
/-- The sums of the squared weights of a rest on pieces and on noises. -/
def onPieces : ℚ := ∑ k ∈ Icc 1 (holders ρ), (ρ.active - 1).choose (k - 1) * (holders ρ - 1).choose (holders ρ - k) * K.kept ρ k ^ 2
def onNoises : ℚ :=
  ∑ a ∈ range K.s, (ρ.active - 1).choose a * (holders ρ - 1).choose (K.s - 1 - a) * (K.beta.getD a 0 / 2 ^ 20 : ℚ) ^ 2
/-- `v₀`, in the part where it is smaller. -/
def least : ℝ := let x := K.onRow ρ fun _ _ c v w => (1 / v + c / w)⁻¹; min x.1 x.2
/-- `Λ_emb` of `proofs/pingo-keys.md`. No bound here reads it, since the factor `1 + 2⁻¹⁴` has room for it. -/
def emb : ℝ := 2816 * (3 * (ρ.N - ρ.f).choose (holders ρ) * Gauss.delta √(K.least ρ / 2) + 2 ^ (-112.8 : ℝ))

/-- **The table.** Each derived column but `L` is the rounded value of its formula. The hidden draws number at most 24,990, a challenge times the whole
key adds under 0.03% to the variances of the summed nonces, and `Λ_emb` rounds to `2^-101.3`. Its constant `2^-112.8` covers one rounding of variance 4 against a Gaussian of variance 9 or more. -/
def Columns : Prop := printed.length = 10 ∧ (1 + Gauss.delta 2) / (1 - Gauss.delta 3) ≤ exp (2 ^ (-112.8 : ℝ)) ∧
  ∀ z ∈ rows.zip printed, let ρ := z.1; let x := z.2; let K := rampOf ρ
  let all : ℚ := ρ.N.choose (ρ.active - 1)
  let rest (v w : ℕ) (h : ℚ) := (K.onPieces ρ * v + K.onNoises ρ * w) / h
  K.piece = steps x.v ∧ K.noise = steps x.w ∧
  (ρ.N - ρ.f).choose (holders ρ) = x.hidden ∧ (ρ.N - ρ.f).choose K.s = x.groups ∧ x.hidden + x.groups ≤ 24990 ∧
  round √(K.least ρ) = x.least ∧
  |max (rest K.piece.1 K.noise.1 hard.1) (rest K.piece.2 K.noise.2 hard.2) - x.rest| < 0.00005 ∧
  round √(all * K.piece.1 / 2 ^ 20) = x.whole.1 ∧ round √(all * K.piece.2 / 2 ^ 20) = x.whole.2 ∧
  49 * (all * K.piece.1 / 2 ^ 20) < 0.0003 * ρ.dev1 ^ 2 ∧ 49 * (all * K.piece.2 / 2 ^ 20) < 0.0003 * ρ.dev2 ^ 2 ∧
  Gauss.delta √(K.least ρ / 2) ≤ 1 / 10 ∧ K.emb ρ ∈ Set.Ioo (2 ^ (-101.35 : ℝ)) (2 ^ (-101.3 : ℝ))

section Rests
variable {K ρ} (d : K.Draw ρ) (i : Fin ρ.N) (A : Finset (Fin ρ.N))
/-- The noise of a group. -/
def Draw.noise (G : Sets ρ.N K.s) : Pair := d.est G - ∑ V with Disjoint V.1 G.1, d.piece V
/-- ShareAndRest, lines 3 to 5: `D` times the share, the weighted sum, and `D` times the rest. -/
def Draw.share : Pair := ∑ V with i ∉ V.1, (scale ρ / #(A \ V.1)) • d.piece V
def Draw.acc : Pair :=
  ∑ V with i ∉ V.1, K.weight ρ #(A \ V.1) • d.piece V + ∑ G with i ∈ G.1, K.beta.getD (#(G.1 ∩ A) - 1) 0 • d.noise G
def Draw.rest (p : Fin 11) (k : Fin 256) : ℤ :=
  Pieces.coeff (d.share i A) p k - (scale ρ * Pieces.coeff (d.acc i A) p k + 2 ^ 19) / 2 ^ 20
end Rests
/-- **Rests.** For a member `i` of an active set `A`, share and rest are these integers over `D`. The rest lies within half a step `1/D` of a
linear form in the pieces and noises that `i` holds, and the squared weights of this form have the two sums above. -/
def Rests : Prop := ∀ (ρ : Row) (K : Ramp) (shape : Shape) (d : K.Draw ρ) (i : Fin ρ.N) (A : Finset (Fin ρ.N)),
  ρ ∈ rows → 0 < K.s → #A = ρ.active → i ∈ A → let x := d.part shape i A; let β (G : Sets ρ.N K.s) := K.beta.getD (#(G.1 ∩ A) - 1) 0
  x.share = (1024 * scale ρ : Fq)⁻¹ • modq (d.share i A).1 ∧
  (∀ p k, x.rest p k = d.rest i A p k / (1024 * scale ρ) ∧
    |1024 * x.rest p k - (∑ V with i ∉ V.1, (K.kept ρ #(A \ V.1) : ℝ) * Pieces.coeff (d.piece V) p k -
      ∑ G with i ∈ G.1, (β G / 2 ^ 20 : ℝ) * Pieces.coeff (d.noise G) p k)| ≤ 1 / (2 * scale ρ)) ∧
  ∑ V : Sets ρ.N (ρ.active - 1) with i ∉ V.1, K.kept ρ #(A \ V.1) ^ 2 = K.onPieces ρ ∧
  ∑ G with i ∈ G.1, (β G / 2 ^ 20 : ℚ) ^ 2 = K.onNoises ρ

/-- The rule for `κ`: Shape on `D` times the rest. -/
def program (D : ℤ) : Shape := fun x => Squares.shaped ρ (fun p k => ⌊D * x p k⌋) D
/-- The test of Shape passes for each member of each active set. -/
def Spreads {X : Type} (d : (X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair) : Prop :=
  ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, Squares.Spread ρ (d.1.2 i A).kappa
/-- **The key check as a program** (K4 and K5 for a dealer). Let the dealer run Shape and deal until a test passes that asks at least as
much as Shape does. Then each deal that passes meets the key check, and the design is proper. In each deal the shares of an active
set sum to the key plus its fraction. -/
def Checked : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Ramp) (C U : Finset (Fin ρ.N)) (a : ℝ × ℝ) pass,
  ρ ∈ rows → K.Keeps ρ a → C ⊆ U → #U = ρ.f → let deal := K.deal ρ (program ρ (1024 * scale ρ))
  (∀ d ∈ deal.support, Spreads ρ d → AllPass ρ d) ∧ (tw.Fit → (∀ d, pass d → Spreads ρ d) → (∃ d ∈ deal.support, pass d) →
    (design ρ h tw Pair ((given deal pass).map Prod.swap)).Proper C (K.handed (program ρ (1024 * scale ρ)) U C) (given deal pass)) ∧
  ∀ d ∈ deal.support, ∀ A, #A = ρ.active → ∑ i ∈ A, (d.1.2 i A).share = modq d.2.1 + (1024 : Fq)⁻¹ • modq d.1.1.1

/-- **A key on a ramp meets the premises of an honest run.** If the coordinator takes off the fraction over `2¹⁰`, each deal meets the premises of an honest run. On random
oracles such a run has no fault and each signature is valid, which follows from the tests of Combine, with at most `f` corrupt parties that follow the protocol. Seeds and coins
are ideal. A design that never signs meets this claim, as with strings that are all void. -/
def RampSigns : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Ramp) (shape : Shape) (a : ℝ × ℝ) pass,
  ρ ∈ rows → K.Keeps ρ a → tw.Fit → (∀ d ∈ (K.deal ρ shape).support, pass d → AllPass ρ d) →
  (∃ d ∈ (K.deal ρ shape).support, pass d) → let Γ := design ρ h tw Pair ((given (K.deal ρ shape) pass).map Prod.swap)
  ∀ J : Honest.Job Γ, (J.off = fun φ _ => (1024 : Fq)⁻¹ • modq φ.1) → J.Deals ∧ ∀ C : Finset (Party Γ), #C ≤ ρ.f →
    0 < J.L.blocks.val * J.L.size → J.L.blocks.val * J.L.size ≤ 2 ^ 16 → J.msg.1.length < 256 →
    (Model.static fun _ => ρ.f : Model (scheme Γ)).adv (rom Γ) C J.broken J.network = 0

/-- **On the ten rows on a ramp, forgery against the protocol with its engine reduces to MLWE with continuous errors and SelfTargetMSIS**,
for each rule for `κ` and each test of the dealer that implies the key check. -/
def WholeRamp : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (shape : Shape) (C U : Finset (Fin ρ.N)) pass (a : ℝ × ℝ)
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → tw.Fit → 1 ≤ a.1 → a.1 ≤ 7.2 → 1 ≤ a.2 → a.2 ≤ 1.475 →
  (∀ d ∈ (K.deal ρ shape).support, pass d → AllPass ρ d) → ((K.deal ρ shape).toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h tw Pair ((given (K.deal ρ shape) pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (K.handed shape U C) some (relay C A) N.relayed L
  κ.forgery C A ≤ N.relayed.bound ρ R Z t α α' L ((1 + 2⁻¹ ^ 14) *
    (advantage U a (accepting B) + World.rom.stmsis65 (solving (K.blind U) B))) + N.engine κ C

/-- The widths of the premise of `proofs/pingo-keys.md`. -/
def premise : ℝ × ℝ := (√(7.2 ^ 2 - 2⁻¹ ^ 18), √(1.475 ^ 2 - 2⁻¹ ^ 18))
/-- **On the ten rows on a ramp, with the key check in integers**, against MLWE with continuous errors and ML-DSA-65's SelfTargetMSIS. The
setting is that of `RampSized`. -/
def CheckedSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget), let K := rampOf ρ; let shape := program ρ (1024 * scale ρ)
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → (∀ d, pass d → Spreads ρ d) →
  ((K.deal ρ shape).toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) *
    (advantage U premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))
end Pingo.Ramp
