import Rime.Proof.Figures.Spec
import Rime.Proof.Lemmas.CommitReveal.GESib
open Common Rime.Lemmas.GaussianHints Rime.Lemmas.SampleInBall
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal

def FewBad : Prop := chance (unif Mat) (¬ Good ·) ≤ .ofReal deltaA
def Flat : Prop := ∀ A (h V : ℕ) m, Good A → 1 ≤ h → 1183 ^ 2 ≤ V → Within (.ofReal ec) ((wide h V m).map (Common.image A)) (unif _)
def Peel : Prop := ∀ A (V : ℕ), Good A → 2 * 1183 ^ 2 ≤ V → ∀ h : ℕ, 1 ≤ h → ∀ (m : Fin h → RealPair) (w : Fin h → Vec 6 Fq) x,
  ((each h fun i => onCoset A (wide 1 V (m i)) (w i)).map fun r => ∑ i, r i) x ≤
    .ofReal ec ^ h * onCoset A (wide h V (∑ i, m i)) (∑ i, w i) x
def Under (s : Shape) (D : ℕ) (d0 : ℝ) (c : Challenge) (N : Pair) (k : Pair → ℝ≥0∞) : Prop := ∀ x,
  let e := min 1 (exp (-((2 * D * cross c N x + energy c N + s.L : ℤ) : ℝ) / s.Z)); .ofReal (e - d0) ≤ k x ∧ k x ≤ .ofReal e
structure Shape.Ok (s : Shape) (D : ℕ) (d0 : ℝ) : Prop where
  (D0 : 0 < D) (Z : s.Z = 64 * D ^ 2 * s.V) (V : 2 * 1183 ^ 2 ≤ s.V) (L : 0 < s.L) (d : 0 ≤ d0) (XE : 0 < s.XE * s.nom)
  (dbar : ∀ b, 0 < b → b ≤ s.bmax → dBar eps s.ω s.M d0 b ≤ 1 / 2)
def Split : Prop := ∀ A (s : Shape) D d0 (a : ℝ) c N (k : Pair → PMF Bool) w, Good A → s.Ok D d0 → 2 ≤ a →
  s.b (energy c N) ≤ s.bmax → Under s D d0 c N (k · true) →
  (∀ x, 2 * D * cross c N x + energy c N + s.L ≤ 0 → k x true = 1) →
  moment a ((onCoset A (wide 1 s.V 0) w).bind k) (coin (1 / s.M)) ≤ 1 + .ofReal (Lemmas.GaussianHints.fF eps s.ω a s.M d0 s.bmax) ∧
  ((onCoset A (wide 1 s.V 0) w).bind k) true ≠ 0 ∧ ((onCoset A (wide 1 s.V 0) w).bind k) true ≤ .ofReal (ec / s.M) ∧
  ∀ b, 0 < b → s.b (energy c N) ≤ b → b ≤ s.bmax → moment a (after (onCoset A (wide 1 s.V 0) w) k (· = true))
    (onCoset A (wide 1 s.V (centre D c N)) w) ≤ 1 + .ofReal (Lemmas.GaussianHints.fR eps s.ω a s.M d0 b)
def Split' : Prop := ∀ A (s : Shape) d0 (a : ℝ) c N (β : Type) (k : Pair → PMF β) (y : β) w, Good A → s.Ok 1 d0 → 2 ≤ a →
  s.b (energy c N) ≤ s.bmax → Under s 1 d0 c N (k · y) →
  |s.M * (((onCoset A (wide 1 s.V 0) w).bind k) y).toReal - 1| ≤ yOf eps s.ω s.M d0 s.bmax ∧
  ∀ b, 0 < b → s.b (energy c N) ≤ b → b ≤ s.bmax → moment a (after (onCoset A (wide 1 s.V 0) w) k (· = y))
    (onCoset A (wide 1 s.V (centre 1 c N)) w) ≤ 1 + .ofReal (exp (2 * a * s.dbar d0) * ec * s.M *
      (gP s.ω a s.M b + a ^ 2 * d0 * (mP s.ω s.M s.bmax + d0 * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M))))
def Moved : Prop := ∀ A (V : ℕ) c (s : Pair) w, 0 < V → onCoset A (wide 1 V (centre 1 c (scaled s))) w =
  (onCoset A (wide 1 V 0) (w + scale c (Common.image A s))).map fun z => (z.1 - scale c s.1, z.2 - scale c s.2)
def Rises : Prop := ∀ ω a M b b' : ℝ, 0 < ω → ω < 1 → 2 ≤ a → 1 < M → 0 < b → b ≤ b' →
  mP ω M b ≤ mP ω M b' ∧ gP ω a M b ≤ gP ω a M b' ∧ 0 ≤ mP ω M b ∧ 0 ≤ gP ω a M b

def Used (v₁ v₂ : ℕ × ℕ) : Prop := (∃ ρ ∈ rows, (v₁, v₂) = ((32 * ρ.V, 1), (ρ.V, 1)) ∨ ∃ a b, ρ.dist = .gauss a b ∧ (v₁, v₂) = ((a, 256), (b, 256))) ∨
  (∃ ℓ ∈ lines, (∃ P ∈ ℓ.places, (v₁, v₂) = ((32 * P.V, 1), (P.V, 1))) ∨ ∃ a b, ℓ.dist = .gauss a b ∧ (v₁, v₂) = ((a, 256), (b, 256))) ∨
  (v₁, v₂) = ((2 ^ 32 - 16, 1), (2 ^ 28, 1))
def Samples : Prop := (∀ v₁ v₂, Used v₁ v₂ → ((unif Strings).map (gaussianSample v₁ v₂)) none ≤ .ofReal void ∧
    moment 16384 (sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤ .ofReal (exp (16383 * vector))) ∧
  moment 16384 ((unif (Fin 99 → Block)).map maskOf) (unif _) ≤ .ofReal (exp (16383 * mask))
def Accepts : Prop := ∀ ρ ∈ rows, ∀ c N, (Under (ofRow ρ) ρ.L dMasked c N (flagLaw ρ c N · true) ∧
    ∀ x, 2 * ρ.L * cross c N x + energy c N + ρ.lnMZ ≤ 0 → flagLaw ρ c N x true = 1) ∧
  (Picked c → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∀ X, ∀ x ∈ gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X, ∀ u,
    acceptCut ρ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u)

def Checked (s : Shape) (nb : ℕ) : Prop := (∃ ρ ∈ rows, s = ofRow ρ ∧ nb = ρ.nb) ∨ ∃ ℓ ∈ lines, ∃ P ∈ ℓ.places, s = ofPlace ℓ P ∧ nb = P.nb
def Checks : Prop := ∀ s nb, Checked s nb → ∀ N, keyCheck nb s.nom s.lam s.off N →
  (∀ c, Picked c → 0 ≤ energy c N ∧ (energy c N : ℝ) ≤ s.XE * s.nom) ∧
  ∑ c ∈ ball 49, exp (s.lam * (energy c N / s.nom)) ≤ #(ball 49) * exp (1 / 2 ^ 13 - s.off / 2 ^ 30)
def Picks : Prop := ∀ g hidden t C, EvenTable g → (∀ c, some c ∈ (pickLaw g hidden t C).support → Picked c) ∧
  .ofReal p0 ≤ chance (pickLaw g hidden t C) (·.isSome) ∧ ∀ f : Challenge → ℝ≥0∞, avg (pickLaw g hidden t C) (·.elim 0 f) ≤
    8 * .ofReal (1 + 2 ^ (-74 : ℤ)) * ((∑ c ∈ ball 49 with admissible c, f c) / #(ball 49))
def FewUneven : Prop := chance (unif Table) (¬ EvenTable ·) ≤ .ofReal deltaE

def Cells : Prop := ∀ A hidden t (off : Wrap t) y, 2 ≤ t → t ≤ 5 → chance (unif (Vec 6 Fq))
  (fun w => ∃ j, (cells A hidden (dec t (off + (encodeHigh w).wrap))).w1 j = y) ≤ .ofReal cell

def Dithers : Prop := ∀ (K : ℕ) (i : Fin K → ℕ), Function.Injective i → (∀ k, i k < 1280) →
  (gauss₂ √(2 ^ 32 - 16) √(2 ^ 28)).map (fun dv k => dither dv (i k)) = each K fun _ => xiLaw
def Counts : Prop := ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, ∀ E Q : ℤ, 0 ≤ Q → Q < P.Qb →
  let law (xi : ℤ) : PMF Verdict := do pure (floorOn P E Q xi (le (← unif (B 8))) (le (← unif (B 8))))
  let s : ℝ := (2 ^ 65 * (P.Qb - Q) * P.Z).toNat.sqrt / (2 ^ 60 * P.Z)
  let l (xi : ℤ) : ℝ := -((E + P.Qb - Q : ℤ) : ℝ) / P.Z - s * xi; let l' (xi : ℤ) := l xi - 1 / (2 ^ 32 * P.Z)
  let e := min 1 (exp (-(E : ℝ) / P.Z)); let φ := phi P; let δ : ℝ := 2 ^ (-63 : ℤ)
  (∀ xi, max (φ - exp (l xi)) 0 ≤ (law xi .mark).toReal ∧ (law xi .mark).toReal ≤ max (φ - exp (l' xi)) 0 + δ) ∧
  ((∀ xi, (law xi .accept).toReal ≤ e ∧ e - max (e - 1 + max (φ - exp (l' xi)) 0) 0 - δ ≤ (law xi .accept).toReal) ∨
    e ≤ φ + 2 ^ (-88 : ℤ) ∧ ∀ xi, (law xi .accept).toReal ≤ exp (l xi) ∧ min 1 (exp (l' xi)) - δ ≤ (law xi .accept).toReal)
def Between : Prop := ∀ s φ μ : ℝ, 0 ≤ s → s ≤ 2 ^ (-28 : ℤ) → 0 ≤ φ → let δ : ℝ := 2 ^ (-100 : ℤ)
  avg xiLaw (fun x => .ofReal (φ - exp (μ - s * x))) ≤ .ofReal ((1 + δ) * put φ (μ - 2 * s ^ 2) (s * √(2 ^ 56 + 4))) ∧
  avg xiLaw (fun x => .ofReal (φ * exp (μ - s * x) - 1)) ≤ .ofReal ((1 + δ) * call φ (μ - 2 * s ^ 2) (s * √(2 ^ 56 + 4))) ∧
  .ofReal ((1 - δ) * put φ (μ + 2 * s ^ 2 + δ) (s * √(2 ^ 56 - 4))) ≤ avg xiLaw (fun x => .ofReal (φ - exp (μ - s * x))) ∧
  .ofReal ((1 - δ) * exp (2 ^ 55 * s ^ 2)) ≤ avg xiLaw (fun x => .ofReal (exp (-s * x))) ∧
  avg xiLaw (fun x => .ofReal (exp (-s * x))) ≤ .ofReal (exp (2 ^ 55 * s ^ 2))
def Puts : Prop := ∀ φ μ μ' B B' : ℝ, 0 ≤ φ → 0 ≤ B → 0 ≤ B' → (μ ≤ μ' → put φ μ' B ≤ put φ μ B ∧ call φ μ B ≤ call φ μ' B) ∧
  |put φ μ B - put φ μ' B'| ≤ φ * (|μ - μ'| + 0.8 * |B - B'|) ∧ 0 ≤ put φ μ B ∧ 0 ≤ call φ μ B ∧
  (B ≤ B' → put φ (μ - B ^ 2 / 2) B ≤ put φ (μ - B' ^ 2 / 2) B' ∧ call φ (μ - B ^ 2 / 2) B ≤ call φ (μ - B' ^ 2 / 2) B') ∧
  (0 < φ → 0 < B → 0 < put φ μ B) ∧ (log φ ≤ μ + B ^ 2 → put φ μ B ≤ φ * (B ^ 2 + B)) ∧
  (φ ≤ 1 → μ ≤ 0 → B ≤ 1 / 2 → call φ μ B ≤ φ * (2 * B))
def Joins : Prop := ∀ A (s : Shape) c N w (φ μ T : ℝ), Good A → s.Z = 64 * s.V → 1183 ^ 2 < s.V → 0 ≤ φ → 0 < T →
  s.ω ^ 2 * (s.b (energy c N) ^ 2 + T ^ 2) ≤ T ^ 2 →
  let m := avg (onCoset A (wide 1 s.V 0) w) fun x => .ofReal (put φ (μ - 2 * cross c N x / s.Z) T)
  let p := ENNReal.ofReal (put φ μ √(s.b (energy c N) ^ 2 + T ^ 2)); m ≤ .ofReal ec * p ∧ p ≤ .ofReal ec * m
def Total : Prop := ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, ∀ c N, 0 ≤ energy c N → (energy c N : ℝ) ≤ (ofPlace ℓ P).XE * P.nom →
  Under (ofPlace ℓ P) 1 (dOpen P) c N (verdictLaw P c N · .accept)
def Marks : Prop := ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, ∀ A c N w, Good A → 0 ≤ energy c N →
  (energy c N : ℝ) ≤ (ofPlace ℓ P).XE * P.nom →
  |(((onCoset A (wide 1 P.V 0) w).bind (verdictLaw P c N)) .mark).toReal - delta0 P| ≤ eta
def Three : Prop := ∀ (p : PMF Verdict) (a M m y η : ℝ), 2 ≤ a → 1 < M → 0 < m → 0 < 1 - 1 / M - m → 0 ≤ y → 0 ≤ η →
  |M * (p .accept).toReal - 1| ≤ y → |(p .mark).toReal - m| ≤ η → let qe := 1 - 1 / M - m
  moment a p (three (1 / M) m) ≤ 1 + .ofReal (a ^ 2 / 2 * exp (a * max y (max (η / m) ((y / M + η) / qe))) *
    (y ^ 2 / M + η ^ 2 / m + (y / M + η) ^ 2 / qe))
def Rows : Prop := (∀ ρ ∈ rows, (ofRow ρ).Ok ρ.L dMasked) ∧
  ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, (ofPlace ℓ P).Ok 1 (dOpen P) ∧ 0 < delta0 P ∧ 0 < 1 - 1 / (ofPlace ℓ P).M - delta0 P
end Rime.Constants
