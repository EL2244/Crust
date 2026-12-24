import Common.KeyOnly.Statement.Varying
/-! # Errors that read the key and the challenges

A design with no test on its key may cut an attempt when `c s` is large. Under a function `ball` with a single value every
attempt has the same challenge, so an error that reads the key alone has to cover the worst challenge for that key. Here the
error reads `ball` too, and its mean over the key is bounded for each `ball`. A tail bound over the key that holds for each
challenge gives such a bound. -/
noncomputable section
namespace Common.KeyOnly
/-- `Close` at one function on commitment hashes and one key. -/
def CloseAt (F : Signer) (C : Caps) (ball : Seed → Out) (k : Key) (Φ : ℝ → ℝ) : Prop :=
  ∀ D : Prog F.Call (fun x => F.Reply x × Writes) Prop,
  ((lawWith (detached F C ball k) D (F.start, 0)).toOuterMeasure {r | r.1 ∧ F.valid r.2.1}).toReal ≤
  Φ ((lawWith (fun x s => fixed ball (F.sim k.pub x s)) D F.simStart).toOuterMeasure {r | r.1}).toReal
/-- `CloseStrict` at one function on commitment hashes and one key. -/
def CloseStrictAt {F : Signer} (C : Caps) (X : Sparing F) (excused : F.State → Bytes → High → Prop) (ball : Seed → Out) (k : Key)
    (Φ : ℝ → ℝ) : Prop := ∀ D : Prog F.Call (fun x => F.Reply x × Writes) (Prop × Bytes × High),
  ((lawWith (detached F C ball k) D (F.start, 0)).toOuterMeasure
    {r | r.1.1 ∧ F.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2}).toReal ≤
  Φ ((lawWith (spared C X ball k.pub) D (X.start, 0, [])).toOuterMeasure {r | r.1.1 ∧ r.1.2 ∉ r.2.2.2}).toReal
/-- A stage whose error reads the function on commitment hashes and the key. -/
structure Reading where (factor power : ℝ) (error : (Seed → Out) → Key → ℝ) (bound : ℝ)
def Reading.on (s : Reading) (ball : Seed → Out) : Varying := ⟨s.factor, s.power, s.error ball, s.bound⟩
def Reading.avg (s : Reading) : Stage := ⟨s.factor, s.power, s.bound⟩
/-- `Ordinary` with such stages. -/
def OrdinaryReading : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) (good : Key → Prop) (stages : List Reading) (κ y : ℝ)
  (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, ∀ ball, (s.on ball).Ok F.key) →
  (∀ ball k, good k → CloseAt F C ball k (chain (stages.map fun s => (s.on ball).at k))) → 0 ≤ κ →
  RatioLe (.ofReal κ) F.key (ideal χ) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  κ * (World.rom.nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (chain (stages.map (·.avg)) y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
/-- `Released` with such stages. -/
def ReleasedReading : Prop := ∀ (F : Signer) (C : Caps) (X : Sparing F) excused (χ : PMF Pair) (good fine : Key → Prop)
  (stages : List Reading) (κ y : ℝ) (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, ∀ ball, (s.on ball).Ok F.key) →
  (∀ ball k, good k → CloseStrictAt C X excused ball k (chain (stages.map fun s => (s.on ball).at k))) → 0 ≤ κ →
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
