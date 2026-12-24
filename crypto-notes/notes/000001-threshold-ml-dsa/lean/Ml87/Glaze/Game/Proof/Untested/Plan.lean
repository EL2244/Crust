import Ml87.Glaze.Game.Statement.Untested
import Ml87.Glaze.Game.Proof.Honest.Runs
-- A copy of `Glaze.Game.Proof.Untested.Plan` at the constants of ML-DSA-87.
/-! # The tests on scores are needed: the parts of the proof -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (κ : Duties) (P : Probe Γ) (g : Table Γ)

/-! ## From the game to the draws -/
/-- The state of the honest member, and the pools of the check. -/
abbrev Site (Γ : Setting) := State Γ × Pools Γ
/-- The moves of the network, with no log and no caps. -/
def solo : (x : Move (κ.scheme Γ)) → Site Γ → PMF (x.Reply × Site Γ)
  | .oracle y, w => .pure (g y, w)
  | .step i run x, w => (lawWith (asks g (· ∈ P.C) i) ((κ.scheme Γ).step i run x () w.1) w.2).map fun r => (some r.1.1, r.1.2, r.2)
  | .corrupt _, w => .pure (none, w)
  | .ideal c x, w => (fixed g (check c x w.2)).map fun r => (some r.1, w.1, r.2)
abbrev PoolCode (Γ : Setting) := Public × Pair → Captured (κ.scheme Γ) → Bytes → B32 → Probe.Net κ Γ Heard
abbrev PoolDraw (Γ : Setting) := Public → Deal Γ.ρ → Bytes → (world Γ).Prog (Option Heard)
/-- A pool of one block. -/
def job (id : B32) : Job Γ := ⟨P.S, id, 1, P.M⟩
/-- The message is approved, and the name is new. -/
def Fresh (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (id : B32) (w : Site Γ) : Prop :=
  Approved (job P id) k d K P.i w.1 ∧ w.1.2.1.pools id = none ∧ w.2 id = none
/-- One pool under a new name has the distribution of the draws. -/
def Gives (pool : PoolCode κ Γ) (f : PoolDraw Γ) : Prop := ∀ (g : Table Γ) k d K (st : Captured (κ.scheme Γ)) id w,
  (∀ l ∈ P.C, st l = some (dealt k d K l)) → Fresh P k d K id w →
  (lawWith (solo κ P g) (pool (k, d.estimate ∅) st (muAt g.H k.pk P.M) id).run w).map (·.1) = fixed g (f k d (muAt g.H k.pk P.M))
/-- `Probe.plain` with other draws. -/
def plainWith (f : PoolDraw Γ) : (world Γ).Prog (Public × (Party Γ.ρ → Deal Γ.ρ) × List Heard) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let mu ← digest (world Γ).hash k.pk P.M
  pure (k, d.heldBy, ← P.ids.filterMapM fun _ => f k d mu)
/-- The game at each table, beside the draws. -/
def Played (Qa Qs : ℕ) (pool : PoolCode κ Γ) (f : PoolDraw Γ) : Prop := ∀ g : Table Γ,
  Cpl (fun r x => x = (r.2.log.pub.1, fun l => (r.2.state l).2.2.key, r.1) ∧
      (κ.model Γ Qa Qs).Protects r.2.log false (holding r.2.log.pub.1))
    (fixed g ((κ.model Γ Qa Qs).play P.C (P.network κ pool))) (fixed g (plainWith P f))
/-- Two turns on one nonce and one coin. -/
def bareTwice (δ : Pad 11) : PoolDraw Γ := fun k d mu => do
  let x := Γ.Δ.rest d P.S P.i
  let e ← sample (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)); let w ← sample Γ.R.twist; let E ← sample Γ.ρ.coin
  let y ← sample (committed Γ.ρ k.1.2 x (e P.n) w)
  let turn (δ : Pad 11) : (world Γ).Prog (Option Chal) := do
    let some p ← steered (Γ.rules #P.S) (world Γ).hash k mu (cells (image k.1.2 y.2) + δ) | pure none
    let θ ← sample (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c)
    pure (if Γ.ρ.InWindow (E.1 + θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) ∧ (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ then some p.c else none)
  let c ← turn 0; let c' ← turn δ
  pure (if ∀ n, (e n).1.Fits then c.bind fun c => c'.map fun c' => (c - c', scale (c - c') (modq d.secret.1)) else none)
def Relays : Prop := ∀ κ Γ Qa Qs (P : Probe Γ), Γ.ρ ∈ rows → P.Fits Qa Qs →
  (∀ f, Gives κ P (P.ask κ) f → Played κ P Qa Qs (P.ask κ) f) ∧
  ∀ δ f, Gives κ P (P.askTwice κ · · · · δ) f → Played κ P Qa Qs (P.askTwice κ · · · · δ) f
def AskGives : Prop := EachDrop fun κ _ _ _ P => Gives κ P (P.ask κ) P.bare
def TwiceGives : Prop := ∀ Γ Qa Qs (P : Probe Γ) δ, Γ.ρ ∈ rows → P.Fits Qa Qs →
  Gives ⟨True, True, False⟩ P (P.askTwice _ · · · · δ) (bareTwice P δ)

/-! ## One nonce -/
abbrev Smooth (A : Mat) : Prop := Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A
/-- A Gaussian nonce around `u` on the coset of `t`. -/
def coset (ρ : Row) (A : Mat) (u : RealPair) (t : Common.Vec 8 Fq) : PMF Pair := given (around ρ.dev u) (image A · = t)
/-- A uniform image, and a centred nonce on its coset. -/
def centred₀ (ρ : Row) (A : Mat) : PMF Pair := inside.bind (coset ρ A 0)
def NearCentred : Prop := EachNonce fun ρ A _ _ p => RatioLe (1 + 2⁻¹ ^ 66) p (centred₀ ρ A)
def CosetMgf : Prop := ∀ ρ ∈ rows, ∀ A, Smooth A → ∀ t, (∀ y ∈ (coset ρ A 0 t).support, image A y = t) ∧ ∀ v : Common.Vec 7 ℝ,
  mean (coset ρ A 0 t) (fun y => .ofReal (exp (∑ i, v i * y.1 i))) ≤ .ofReal ((1 + 2⁻¹ ^ 108) * exp (ρ.dev.1 ^ 2 * (∑ i, v i ^ 2) / 2))
/-- A ring element with integer coefficients that vanishes at a root is zero. -/
def Roots : Prop := ∀ c : Chal, c ≠ 0 → ∀ j, value (fun k => c k) j ≠ 0

/-! ## Many answers -/
/-- The answer for the nonce `y`, where `pick` reads the challenge off the image. -/
def heardAt (A : Mat) (pick : Common.Vec 8 Fq → Option Chal) (s : Common.Vec 7 ℤ) (y : Pair) : Option Heard :=
  (pick (image A y)).map fun c => (c, modq y.1 + scale c (modq s))
/-- The pick of steering at a table. -/
def pickOf (k : Public) (mu : Bytes) (t : Common.Vec 8 Fq) : Option Chal := (pickAt g.H (Γ.rules #P.S) k mu (cells t)).map (·.c)
/-- A row, a rotation near Haar, a sound dealer, a listed set that reads this row, with the honest member, a good matrix and a deal that passes. -/
structure Sane (r : ℝ) (k : Public) (d : Deal Γ.ρ) : Prop where
  row : Γ.ρ ∈ rows
  haar : Γ.R.NearHaar
  sound : Γ.Δ.Sound r
  size : #P.S = Γ.ρ.T'
  same : Γ.row #P.S = Γ.ρ
  listed : Γ.Δ.listed P.S
  member : P.i ∈ P.S
  smooth : Smooth k.1.2
  pass : Γ.Δ.pass d
variable {P} in
/-- The key check of the honest rest, at the row of the key. -/
theorem Sane.check {r k d} (s : Sane P r k d) : let x := Γ.Δ.rest d P.S P.i
    Short (Γ.Δ.shape #P.S x) ∧ (Γ.ρ.checked x (Γ.Δ.shape #P.S x)).Passes 60 54.9 0.0159925 := by
  have c := s.sound.check d s.pass P.S (s.size.trans (congrArg Row.T' s.same).symm) s.listed _ s.member
  rwa [show Γ.Δ.row #P.S = Γ.ρ from s.same] at c
def BareNear : Prop := ∀ Γ (P : Probe Γ) (g : Table Γ) r k d mu, Sane P r k d → Coupled Eq (1 + 2⁻¹ ^ 66) (2⁻¹ ^ 164)
  (fixed g (P.bare k d mu)) ((centred₀ Γ.ρ k.1.2).map (heardAt k.1.2 (pickOf P g k mu) d.secret.1))
def CentredSolves : Prop := ∀ ρ ∈ rows, ∀ A, Smooth A → ∀ pick : Common.Vec 8 Fq → Option Chal, (∀ t, ∀ c ∈ pick t, Fit c) →
  ∀ s : Common.Vec 7 ℤ, size s ≤ 2 ^ 14 → ∀ n ≤ 2 ^ 64,
    mean (each n fun _ => centred₀ ρ A) (fun y => let l := (List.ofFn y).filterMap (heardAt A pick s)
      ind (Varied l ∧ leastSquares l ≠ s)) ≤ 2⁻¹ ^ 63
/-- One equation with no noise. -/
def ExactOne : Prop := ∀ (c c' : Chal) (s : Common.Vec 7 ℤ), Fit c → Fit c' → c ≠ c' → size s ≤ 2 ^ 14 →
  leastSquares [(c - c', scale (c - c') (modq s))] = s
def KeySmall : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) r, Δ.Sound r →
  mean (given (deal ρ) Δ.pass) (fun d => ind (2 ^ 14 < size d.secret.1)) ≤ .ofReal (r / 2 ^ 700)
/-- The picks at `n` uniform sums of cells lack the energy at some root. -/
def narrow (sz : ℕ) (k : Public) (M : Bytes) (n : ℕ) : (world Γ).Prog Prop := do
  let mu ← digest (world Γ).hash k.pk M
  let p ← each n fun _ => do steered (Γ.rules sz) (world Γ).hash k mu (← sample (Common.unif (Pad 11)))
  pure ¬ ∀ j, 2 ^ 40 ≤ ∑ b, (p b).elim 0 fun p => ‖value (fun k => p.c k) j‖ ^ 2
def RarelyNarrow : Prop := ∀ (Γ : Setting) sz k M (n : ℕ), n ≤ 2 ^ 64 → 2 ^ 40 ≤ n * steers →
  (world Γ).env.law (narrow (Γ := Γ) sz k M n) True ≤ 2⁻¹ ^ 100
def TwiceRate : Prop := ∀ Γ (P : Probe Γ) (g : Table Γ) δ r k d mu, Sane P r k d → size d.secret.1 ≤ 2 ^ 14 →
  .ofReal (0.18 * exp (-(Γ.ρ.level / 1000))) * mean (Common.unif (Pad 11))
      (fun x => ind (∃ p ∈ pickAt g.H (Γ.rules #P.S) k mu x, ∃ p' ∈ pickAt g.H (Γ.rules #P.S) k mu (x + δ), p.c ≠ p'.c)) ≤
    mean (fixed g (bareTwice P δ k d mu)) (fun o => ind (∃ h ∈ o, leastSquares [h] = d.secret.1)) + 2⁻¹ ^ 101

end Glaze.Game.Untested.Proof
