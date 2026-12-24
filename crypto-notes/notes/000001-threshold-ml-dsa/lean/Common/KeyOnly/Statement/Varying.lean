import Common.KeyOnly.Statement.Released
/-! # Errors that depend on the key

The error reads the key alone, so it covers the worst challenge for that key (`Challenge` lets it read the challenges). Only the
mean of such an error over the key enters the bound, also for a stage that stands inside the power of another. -/
noncomputable section
namespace Common.KeyOnly
/-- A stage whose error is a function of the key, with a bound on its mean. -/
structure Varying where (factor power : ℝ) (error : Key → ℝ) (bound : ℝ)
def Varying.at (s : Varying) (k : Key) : Stage := ⟨s.factor, s.power, s.error k⟩
def Varying.avg (s : Varying) : Stage := ⟨s.factor, s.power, s.bound⟩
def Varying.Ok (s : Varying) (key : PMF Key) : Prop :=
  s.avg.Ok ∧ (∀ k, 0 ≤ s.error k) ∧ mean key (fun k => .ofReal (s.error k)) ≤ .ofReal s.bound
/-- `Ordinary` with such stages. -/
def OrdinaryVarying : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) (good : Key → Prop) (stages : List Varying) (κ y : ℝ)
  (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok F.key) →
  (∀ k, good k → Close F C (· = k) (chain (stages.map (·.at k)))) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  κ * (World.rom.nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (chain (stages.map (·.avg)) y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
/-- `Released` with such stages. -/
def ReleasedVarying : Prop := ∀ (F : Signer) (C : Caps) (X : Sparing F) excused (χ : PMF Pair) (good fine : Key → Prop)
  (stages : List Varying) (κ y : ℝ) (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok F.key) →
  (∀ k, good k → CloseStrict C X excused (· = k) (chain (stages.map (·.at k)))) → 0 ≤ κ →
  RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε → (∀ k x s, (F.step k x s).Calls (fun _ => true) w) →
  (∀ k x s, (X.step k x s).Calls (fun _ => true) w) → (∀ s o, (X.fix s o).Calls (fun _ => true) w) →
  (∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) →
  Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  let n := ((C.m + 2) * w + 7) * (N + 2); let n' := ((C.m + w + 2) * w + 7) * (N + 2)
  κ * (√(World.rom.nma true χ 55 (toNmaStrict C X A) + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal +
    v.collide 1 (N * (w * (C.m + w + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
    v.freshE 1 n' C.Q C.ε) + v.freshX 1 n' C.Q C.ε) ^ 2 ≤ y →
  Near (Pr (strict F C excused A)) (chain (stages.map (·.avg)) y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
