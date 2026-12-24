import RimeCapped.Levers.Statement.Any.Simulator
import RimeCapped.Levers.Statement.Bound
/-! # Any T of N with levers: the constants, the four lemmas and Theorem 1 -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Real Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest)
variable (G : Sharing) (κ : Choice) (ℓ : ℕ)

/-! ## Constants. The number ℓ is ℓ_c of the proof. -/
/-- h_max. -/
def most : ℕ := min G.ρ.T (holders G)
def psi (h : ℕ) (ν : ℝ) : ℝ := let M := G.ρ.M
  (1 - 1 / M ^ h) * exp (h * κ.R * κ.flagCost M ν) + 1 / M ^ h * exp (h * κ.R * κ.flagCost M ν + h * κ.R * max (κ.releaseCost M ν - κ.Γ0) 0) - 1
/-- The bracket of Λ for h honest signers, over h R. -/
def bracket (h : ℕ) : ℝ :=
  (psi G κ h (G.ρ.level 0) + ∑ z ∈ range G.ρ.Z, κ.p z * (psi G κ h (G.ρ.level (z + 1)) - psi G κ h (G.ρ.level z))) / (h * κ.R)
/-- Λ, with the factor g/k of the pick and 1 + 2^-72. -/
def loss : ℝ := holders G * (G.ρ.Q * κ.Γ0 + G.ρ.g / G.ρ.k * (1 + 1 / 2 ^ 72) * G.ρ.Qa * offers G.ρ * (⨆ h : Icc 1 (most G), bracket G κ h) +
  2 ^ 24 * κ.a * G.ρ.Qa * (κ.e1 - 1))
variable {G}
/-- The pair is admitted, and its shift on the real vector x is longer than ν. -/
def Over (x : Centre) (ν : ℝ) (y : G.ρ.Places × Challenge) : Prop := G.ρ.admits y.1 y.2 ∧ ν < nu y.1 y.2 x
/-- Each rest of a holder is good. -/
def GoodRests (k : Key G) : Prop := ∀ i ∉ G.C.1, ∀ S : Signers G, i ∈ S.1 →
  (∀ z < G.ρ.Z, share G.ρ (Over (k.rest i S) (G.ρ.level z)) ≤ κ.p z) ∧ share G.ρ (Over (k.rest i S) (G.ρ.level G.ρ.Z)) ≤ 2 ^ ℓ * topRate G.ρ
/-- m₀ for the rest of i in S: the variances of pieces and noises, times the squares of their weights in the rest. -/
def restVar (i : Party G) (S : Signers G) : ℝ :=
  G.γ * ∑ U : PieceSet G, ((if i ∉ U.1 then (1 / #(S.1 \ U.1) : ℝ) else 0) -
    ∑ X : Group G with i ∈ X.1 ∧ Disjoint U.1 X.1, G.weight #X.1 #(X.1 ∩ S.1)) ^ 2 +
  ∑ X : Group G with i ∈ X.1, G.weight #X.1 #(X.1 ∩ S.1) ^ 2 * G.v #X.1
variable (G)
/-- The premises. The row meets those of the fixed set as a row on the grid, with the widths of a rest. -/
structure Fit : Prop where
  /-- N ≤ 2^16 keeps the Poisson steps of Lemma 1, one for each piece and noise, under the factor 2 of meanRate. The game reads neither the row's own check nor
  its piece, but this premise asks that a piece that passes this check passes the test of norms and has few hits at each level. -/
  row : Levers.Fit G.ρ κ ∧ ¬ G.ρ.stock ∧ κ.ζ ≤ 1 / 2 ∧ G.N ≤ 2 ^ 16
  sizes : 1 ≤ G.ρ.T ∧ G.ρ.T < G.N ∧ ∀ k ∈ G.sizes, 1 ≤ k ∧ k ≤ G.N - G.ρ.T ∧ 0 < G.v k
  widths : 0 < G.σ1 ∧ 0 < G.σ2 ∧ 0 < G.γ ∧ 1 / G.γ + ∑ k ∈ G.sizes, (holders G).choose k / G.v k ≤ 1 ∧
    ∀ i (S : Signers G), i ∈ S.1 → G.ρ.σ1 ^ 2 = restVar i S * G.σ1 ^ 2 ∧ G.ρ.σ2 ^ 2 = restVar i S * G.σ2 ^ 2
  /-- On grid pieces each variance is at least σ², σ² ≥ 1 + 2 ϑ m₀ σ², and the hidden piece is wider than the rounding of Game 12 given the copy. -/
  pieces : if G.stock then G.σ1 ^ 2 = 20 / 3 ∧ G.σ2 ^ 2 = 20 / 3 ∧ G.γ = 1 ∧ G.sizes = ∅ ∧ G.ρ.υ1 = 0 ∧ G.ρ.υ2 = 0 ∧ G.ρ.ϑ1 = 0 ∧ G.ρ.ϑ2 = 0
    else ∀ x ∈ [(G.σ1, G.ρ.ϑ1 * G.ρ.σ1 ^ 2, G.ρ.pool1), (G.σ2, G.ρ.ϑ2 * G.ρ.σ2 ^ 2, G.ρ.pool2)],
      1 + 2 * x.2.1 ≤ x.1 ^ 2 ∧ 1 / x.1 ^ 2 + holders G * x.2.2 < 2 ^ 18
  /-- The bounds on the coarse normalisers for each number h of nonces. The proof in proofs/rime-capped-levers.md takes them from section 5 of proofs/rime-capped.md. -/
  joint : ∀ h ∈ Icc 1 (most G), ∀ x ∈ [(0, G.Ns h), (G.ρ.η, G.Ns' h)],
    (∀ p a, normaliser (G.ρ.dA p) (h * G.ρ.byRow G.ρ.VA G.ρ.VW p - x.1 * G.ρ.VB) a ≤ x.2 p) ∧ 0.06 ≤ ∏ p, 16 * G.ρ.Ls p / (q * x.2 p)
  levels : holders G * (G.N - 1).choose (G.ρ.T - 1) ≤ 2 ^ ℓ ∧ ∀ z < G.ρ.Z,
    binomial G.ρ.nc (G.ρ.count z) (κ.p z) * min 1 (meanRate G.ρ (G.ρ.level z) / κ.p z) ≤ 1 / 2 ^ (130 + ℓ)
  check : ∀ x s, G.check x s → excess (ρ := G.ρ) x ≤ 0 ∧ ∀ z < G.ρ.Z, #{i | ∀ y ∈ s i, Over x (G.ρ.level z) y} ≤ G.ρ.count z
variable {G} (D : Draws G)
/-- The premise on draws. The number κ.piece serves pieces and noises. -/
structure Draws.Near : Prop where
  piece : Close κ.piece (sure D.piece) (exactPiece G) ∧ ∀ k ∈ G.sizes, Close κ.piece (sure (D.noise k)) (exactNoise G k)
  nonce : ∀ A, Good G.ρ κ A → Close κ.nonce (D.laws.nonce A) (D.exact.nonce A)
  finer : ∀ A, Good G.ρ κ A → ∀ y ∈ (D.laws.nonce A).support, ∀ I, Close κ.finer (D.laws.finer A y I) (D.exact.finer A y I)
  accept : Accepts κ.d0 D.laws.accept
  pair : ∀ E, share G.ρ E ≤ (D.pair.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal

/-! ## The four lemmas -/
/-- ε_good, for n_V pieces and groups. -/
def goodTerm (G : Sharing) : ℝ :=
  exp ((Fintype.card (PieceSet G) + Fintype.card (Group G)) * κ.piece) * ((G.ρ.Z + 1) / 2 ^ 130) ^ (1 - 1 / 2 ^ 14 : ℝ)
/-- **Lemma 1.** All holders pass their checks and some rest is not good with a chance of at most ε_good. -/
def RestCheck : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ D : Draws G, D.Near κ →
  mean D.key (fun k => mean D.checks fun s => ind (k.Passes s ∧ ¬ GoodRests κ ℓ k)) ≤ .ofReal (goodTerm κ G)
/-- **Lemma 2.** The joint process for h + 1 nonces, beside the indices k of h of them. The law full gives the kept vector z, the last index and all outcomes.
Part (a) is a step of the proof. -/
def JointReading : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ h < most G, ∀ x ∈ [(0, G.Ns (h + 1)), (G.ρ.η, G.Ns' (h + 1))],
  ∀ (t : Vec 6 Fq) (u : Centre) (I : G.ρ.Places) (k : Fin h → G.ρ.Index),
  let ρ' := G.ρ.summed (h + 1); let t' := t + ∑ i, point (k i); let draw := ρ'.coarse (x.1 / (h + 1)) x.2 A t' u
  let full : PMF (Pair × G.ρ.Index × (Fin (h + 1) → Option (Vec 6 ℤ))) := (sure draw).bind fun z =>
    let k' : G.ρ.Index := index (image A z - t'); (z, k', ·) <$> joint (h + 1) x.1 u (Fin.cons k' k) z I
  (.ofReal 0.05 ≤ (Option.isSome <$> draw) true ∧ Within κ.e1 ((·.2.1) <$> full) (unif _)) ∧
  (∀ k', Within (1 + 2 ^ 22 * (κ.e1 - 1)) ((·.2.2) <$> given full (·.2.1 = k')) (each _ fun i => idealFiner (Fin.cons (α := fun _ => G.ρ.Index) k' k i) I)) ∧
  ∀ k' (r : Fin (h + 1) → Vec 6 ℤ), (∀ i, idealFiner (Fin.cons (α := fun _ => G.ρ.Index) k' k i) I (some (r i)) ≠ 0) →
    (fun v => (v.1.1, v.1.2 + ∑ i, r i)) <$> given full (·.2 = (k', fun i => some (r i))) =
      onCoset (ρ := ρ') (x.1 / (h + 1)) A u I (t' + point k' + modq (∑ i, r i))
/-- Game 9′: the simulator on the late box. -/
def ideal (w : Win) (a : Rho × Mat) (k : Key G) (t : Vec 6 Fq) (B : Core.Player G) : P Prop :=
  Box.run false (knows G (k.piece G.C)) a.2 (Sim.wins w a k.shown t B)
def overTerm (G : Sharing) : ℝ := holders G * (2 ^ ℓ * Levers.overTerm G.ρ)
def oldTerm (G : Sharing) (n : ℕ) : ℝ := 
  G.ρ.G * (holders G * G.ρ.Qa) * (n + G.ρ.G * (holders G * G.ρ.Qa)) * κ.e1 ^ 4 * 16 ^ (G.ρ.nR - 1536 : ℤ)
/-- The factor for summing the nonces of all teams. -/
def sumFactor (G : Sharing) : ℝ := exp (holders G * G.ρ.Qa * (κ.e1 - 1))
def stopTerm (G : Sharing) : ℝ := holders G * G.ρ.Qa / 2 ^ 300
/-- **Lemma 3 under a pick,** with Games 7 and 8, the sum of the nonces of a team, and arming. -/
def Rejection : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ D : Draws G, D.Near κ → ∀ (a : Rho × Mat) g k, Good G.ρ κ a.2 → Even G.ρ g → GoodRests κ ℓ k →
  ∀ w (B : Core.Player G) n, Law.Calls Core.Call.isHash B n →
    odds (Core.run D.exact w a k B) (preload g) ≤ overTerm ℓ G + oldTerm κ G n + exp (loss G κ / κ.a) *
      (sumFactor κ G * (odds (ideal w a k (image a.2 (nearest (k.piece G.C))) B) (preload g) + stopTerm G)) ^ (1 - 1 / κ.a0)
def boxFactor (G : Sharing) : ℝ := exp (2 ^ 23 * holders G * G.ρ.Qa * (κ.e1 - 1))
def onCopy (A : Mat) (x φ : Centre) (p : Box.Player G Prop) (T : Bytes → Option Out) : ℝ :=
  (∫⁻ ω, law (Box.run true (copy G (noisy (pooled G) x ω.1) φ ω.2) A p) T True ∂standard.prod (tapes G)).toReal
/-- **Lemma 4,** for any vectors x and φ, any shifts and any player, in both orders. -/
def Slots : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ (x φ : Centre) (p : Box.Player G Prop) T,
  let late := odds (Box.run false (own G x φ) A p) T
  ∀ early ∈ [odds (Box.run true (own G x φ) A p) T, onCopy A x φ p T],
    late ≤ boxFactor κ G * (early + stopTerm G) ∧ early ≤ boxFactor κ G * late + stopTerm G

/-! ## The terms and the steps

Beside Theorem 1 of proofs/rime-capped-any.md, as without levers: Λ₀ is 2 Λ₁ + 2816 · 2^-110, n counts all moves, ε_once is that of signing alone, and Λ_s drops
the masks of key generation. With levers, beside Table 1 of proofs/rime-capped-levers.md, ε_A is
δ + 2^-249, the term g Q_a 2^-500 for the ranks stands in Λ_s, and Y is δ + ε₃ + flip (Adv + ε₃) beside 2 ε₃, for ε₃ = g Q_a 2^-300. -/
def hashes (G : Sharing) (q n : ℕ) : ℕ := q + (2 * G.N + (2 * G.ρ.G + 2) * G.ρ.K + 8) * (n + 1)
/-- ε₁: guesses of tokens and seeds, late preimages, and guessed tags. -/
def guessTerm (G : Sharing) (Qh n : ℕ) : ℝ :=
  n * Qh / 2 ^ 382 + 2 * G.ρ.T * holders G * G.ρ.Qa * Qh / 2 ^ 512 + holders G * G.ρ.Qa / 2 ^ 256
def drawLoss (G : Sharing) : ℝ := 2 ^ holders G * κ.piece + holders G * G.ρ.Qa * (κ.nonce + κ.finer + 1 / 2 ^ 500)
def endLoss (G : Sharing) : ℝ := 2 ^ 25 * holders G * G.ρ.Qa * (κ.e1 - 1) + 2816 / 2 ^ 110
def coreTerm (G : Sharing) (w : Win) (n : ℕ) (key target : ℝ) : ℝ := overTerm ℓ G + oldTerm κ G n + exp (loss G κ / κ.a) *
  (exp (endLoss κ G) * (key + 2 * stopTerm G + (κ.δ + stopTerm G + flip G.ρ w * (target + stopTerm G)))) ^ (1 - 1 / κ.a0)
def coreBound (G : Sharing) (w : Win) (n : ℕ) (key target : ℝ) : ℝ :=
  κ.δ + 1 / 2 ^ 249 + goodTerm κ G + exp (drawLoss κ G) * coreTerm κ ℓ G w n key target ^ (1 - 1 / 2 ^ 14 : ℝ)
def Counted (𝒜 : Adversary D) (q n : ℕ) : Prop := ∀ i, Law.Calls Move.isOracle (𝒜 i) q ∧ Law.Calls (!·.isOracle) (𝒜 i) n
/-- **Views, tags, masks and Game 5.** -/
def FrontStep : Prop := ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → 0 ≤ G.ρ.η * G.ρ.V0 → 0 ≤ G.ρ.η * G.ρ.VB → 0 ≤ G.ρ.P → 1 ≤ G.ρ.T →
  ∀ (D : Draws G) w (𝒜 : Adversary D) q n, Counted D 𝒜 q n → let Qh := hashes G q n
    chance D w 𝒜 ≤ onceTerm Qh n + guessTerm G Qh n + Core.chance D w (front D 𝒜)
def copied (w : Win) (B : Core.Caller G) (img : Mat → Pair → PMF (Vec 6 Fq)) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean D.mixed fun k => mean D.checks fun s => mean (img a.2 (k.piece G.C)) fun t =>
    .ofReal (onCopy a.2 (real (k.piece G.C)) (near (k.piece G.C)) (Sim.wins w a k.shown t (B (a, k.shown, s))) fun _ => none)
/-- **Game 12,** on grid pieces. -/
def Embedding : Prop := ∀ G κ ℓ, Fit G κ ℓ → ¬ G.stock → ∀ (D : Draws G) w (B : Core.Caller G), let e := exp (2816 / 2 ^ 111)
  (copied D w B fun A x => pure (image A (nearest x))).toReal ≤ e * (keyTerm D w B + e * (copied D w B fun _ _ => unif _).toReal) ∧
    (∀ A b, Measurable (toRounded D w B A · b)) ∧ ∀ A f b, toRounded D w B A f b ≤ 1
/-- **The end.** -/
def EndStep : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ (D : Draws G) w (B : Core.Caller G),
  (Pr do
    let a ← sample (unif (Rho × Mat)); let k ← sample D.mixed; let s ← sample D.checks
    pure (Good G.ρ κ a.2 ∧ (← ideal w a k (← sample (unif _)) (B (a, k.shown, s))))) ≤
  flip G.ρ w * (boxFactor κ G * (World.rom.stmsis65 (toTarget D B) + stopTerm G))
def CoreStep : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ D : Draws G, D.Near κ → ∀ w (B : Core.Caller G) n,
  (∀ i, Law.Calls Core.Call.isHash (B i) n) →
  Core.chance D w B ≤ coreBound κ ℓ G w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B))

/-! ## The theorem -/
def bound (w : Win) (q n : ℕ) (key target : ℝ) : ℝ := let Qh := hashes G q n
  onceTerm Qh n + guessTerm G Qh n + coreBound κ ℓ G w Qh key target
/-- **Theorem 1 for any signer set,** for an ideal key and a classical adversary. -/
def Unforgeable : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ D : Draws G, D.Near κ → ∀ w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
  chance D w 𝒜 ≤ bound (G := G) κ ℓ w q n (keyTerm D w (front D 𝒜)) (World.rom.stmsis65 (toTarget D (front D 𝒜)))
/-- The reductions' calls of H. Work is not counted. -/
def Hosts : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ D : Draws G,
  (∀ (𝒜 : Adversary D) q n, Counted D 𝒜 q n → ∀ x, Law.Calls Core.Call.isHash (front D 𝒜 x) (q + 2 * n)) ∧
  ∀ w (B : Core.Caller G) n, (∀ x, Law.Calls Core.Call.isHash (B x) n) → ∀ a t,
    Law.Calls (fun _ => true) (toTarget D B a t) (n + (2 * G.ρ.G + 2 ^ 19) * (holders G * G.ρ.Qa) + 3) ∧
    Law.Calls (fun _ => true) (toStock D w B a t) (n + (2 * G.ρ.G + 2 ^ 19) * (holders G * G.ρ.Qa) + 7)
/-- The program inside toRounded, on any source. -/
def HostsInside : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ w (B : Core.Player G) n, Law.Calls Core.Call.isHash B n →
  ∀ (S : Source G) a k t, Law.Calls (fun _ => true) (Box.run true S a.2 (Sim.wins w a k t B)) (n + (2 * G.ρ.G + 2 ^ 19) * (holders G * G.ρ.Qa) + 7)

/-! ## From MLWE with continuous errors, on grid pieces -/
def toContinuous (w : Win) (B : Core.Caller G) : Pingo.Continuous := Pingo.normalForm (toRounded D w B)
def continuousTerm (w : Win) (B : Core.Caller G) : ℝ :=
  Pingo.mlweC (√(kept G.σ1 (holders G * G.ρ.pool1) - 1 / 2 ^ 18), √(kept G.σ2 (holders G * G.ρ.pool2) - 1 / 2 ^ 18)) (toContinuous D w B)
/-- **Theorem 1 for any signer set at the premise of proofs/rime-capped-any.md.** The distinguisher is measurable and at most 1. -/
def UnforgeableContinuous : Prop := ∀ G κ ℓ, Fit G κ ℓ → ¬ G.stock → ∀ D : Draws G, D.Near κ → ∀ w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
  chance D w 𝒜 ≤ bound (G := G) κ ℓ w q n ((1 + 1 / 2 ^ 14) * continuousTerm D w (front D 𝒜)) (World.rom.stmsis65 (toTarget D (front D 𝒜))) ∧
    (∀ M b, Measurable (toContinuous D w (front D 𝒜) M · b)) ∧ ∀ M f b, toContinuous D w (front D 𝒜) M f b ≤ 1
end RimeCapped.Levers.Any
