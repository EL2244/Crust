import Gyre.Online.Statement
import Common.Laws
import Common.Tools.Mean
import Common.Tools.Norm
/-! # The plan of the proof: one proposition for each step

All programs here make no calls, since the hash is a fixed function, so each has a distribution `law p`. -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {α β : Type}

/-- A program with no calls. -/
abbrev Closed := Prog Empty fun _ => Unit
theorem law_ret (a : α) : law (.ret a : Closed α) = PMF.pure a := by
  simp [law, Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_map]
theorem law_pure (a : α) : law (pure a : Closed α) = PMF.pure a := law_ret a
theorem law_draw {γ : Type} (p : PMF γ) (k : γ → Closed α) : law (.draw p k) = p.bind fun b => law (k b) := by
  simp [law, Env.law, Env.closed, Env.fixed, lawWith, PMF.map_bind]
theorem law_bind' (p : Closed α) (f : α → Closed β) : law (p.bind f) = (law p).bind fun a => law (f a) := by
  induction p with
  | ret a => rw [law_ret, PMF.pure_bind]; rfl
  | draw p k ih => rw [Prog.bind, law_draw, law_draw, PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x => exact x.elim
theorem law_bind (p : Closed α) (f : α → Closed β) : law (p >>= f) = (law p).bind fun a => law (f a) := law_bind' p f
theorem law_map (f : α → β) (p : Closed α) : law (f <$> p) = (law p).map f :=
  (law_bind' p _).trans (congrArg _ (funext fun _ => law_ret _))
theorem law_sample (p : PMF α) : law (sample p : Closed α) = p := by
  rw [sample, law_draw]; simp only [law_ret]; exact PMF.bind_pure p
theorem pr_eq_law (p : Closed Prop) : Env.closed.Pr p = (law p True).toReal := rfl

/-- A key of the stock distribution's size. -/
def Short (s : Pair) : Prop := size s.1 ≤ 4 ∧ size s.2 ≤ 4
/-- `c~` and `c` under a fixed hash. -/
def ctOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode w1))
def cOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctOf H mu w1))
theorem challengeOf_fixed (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (fixedHash H) mu w1 = pure (ctOf H mu w1, cOf H mu w1) := rfl
/-- One pass of the stock loop. -/
def pass (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) : PMF (Option Sig) :=
  law (Stock.attempt (fixedHash H) 55 A s mu)
/-- The chance that a stock pass signs. -/
def signRate (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) : ℝ := 1 - (pass H A s mu none).toReal
/-- The chance that a simulated stock pass signs. -/
def simRate (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  (mean (law (LowerBounds.Exact.simulate (fixedHash H) t mu)) fun v => ind (LowerBounds.Exact.Passes v.2.2)).toReal
/-- `S(1 - x)`. -/
def geo (L : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range L, (1 - x) ^ i

/-! ## One attempt against one stock pass -/
/-- `OneLaw` on masses. -/
def OneMass : Prop := ∀ H A s d mu (x : Shown) (σ : Sig), Short s →
  law (attempt (fixedHash H) A s d mu) (x, some σ) =
    .ofReal kappa * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) σ) (some x))
/-- A pass gives each signature with chance at most `2^-25600`, since the signature fixes the nonce. -/
def PassMass : Prop := ∀ H A s mu (σ : Sig), pass H A s mu (some σ) ≤ 2⁻¹ ^ 25600
/-- On a uniform sample the view is uniform. -/
def UniformView : Prop := ∀ H A s (e d : Vec 6 Fq) mu,
  ((unif (Vec 6 Fq)).bind fun b => law (view (fixedHash H) A s (b + e) d mu)) =
    (unif View).map fun v => (v, ctOf H mu v.1, cOf H mu v.1)
/-- A widened sample of the key's problem has the distribution of `A m - m'`. -/
def Widens : Prop := ∀ A : Mat,
  (Stock.key.bind fun s' => widening.map fun e => image A s' + image A e) = masks.map (maskSample A)

/-! ## Loops and rates -/
def FirstLaw : Prop := ∀ (α : Type) (p : Closed (Option α)) (n : ℕ),
  law (firstSome p n) none = law p none ^ n ∧
  ∀ a, law (firstSome p n) (some a) = (∑ i ∈ range n, law p none ^ i) * law p (some a)
/-- The chance of asking the signer. -/
def AsksLaw : Prop := ∀ H t mu L, 6 ≤ L → kappa ≤ geo L (simRate H t mu) ∧ ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / 2 ^ 300 ∧
  (law (asks (fixedHash H) L t mu) True).toReal = (1 - η) * kappa / geo L (simRate H t mu)
/-- The two rates are close for a regular matrix. -/
def Gap : Prop := ∀ H A s mu, Short s → |signRate H A s mu - simRate H (image A s) mu| ≤ fine A / 2
def Ratio : Prop := ∀ (L : ℕ) (p a : ℝ), 1 ≤ L → 0 ≤ p → p ≤ 1 → 0 ≤ a → a ≤ 1 →
  |p - p * geo L p / geo L a| ≤ |p - a|
def KappaRange : Prop := 1 ≤ kappa ∧ kappa ≤ 7 / 2
/-- A uniform view, replaced by the first failing one among `n` if it passes, is the first failing one among `n + 1`. -/
def FailStep : Prop := ∀ H t mu n, ((unif View).bind fun v =>
  if Passes t (cOf H mu v.1) v then law (failing (fixedHash H) t mu n) else .pure v) = law (failing (fixedHash H) t mu (n + 1))
def FailNear : Prop := ∀ H t mu (φ : View → ℝ≥0∞), (∀ v, φ v ≤ 1) →
  mean (law (failing (fixedHash H) t mu 128)) φ ≤ mean (law (failing (fixedHash H) t mu 127)) φ + 2⁻¹ ^ 301

/-! ## One step of the hybrid -/
/-- The answer of the distinguisher's own attempt, on the value `b`. -/
def probe (H : Bytes → Out) (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) : PMF (Shown × Option Sig) := law do
  let (v, _, c) ← view (fixedHash H) A s b d mu
  pure ((← if Passes (image A s) c v then failing (fixedHash H) (image A s) mu 127 else pure v, none), none)
/-- The simulated attempt, with the key's own signer. -/
def own (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) : PMF (Shown × Option Sig) :=
  law (simulated (fixedHash H) L A (image A s) (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L) mu)
/-- The loss of one step. -/
def stepLoss (A : Mat) : ℝ := min 1 (7 / 4 * fine A) + 1 / 2 ^ 299
/-- For each later chance of winning `φ`, real less simulated is at most true sample less uniform sample. A discarded
signature in the log lowers `φ` by at most `g`, the chance that the forger outputs it. -/
def Step : Prop := ∀ H L A s (e d : Vec 6 Fq) mu (φ : Shown × Option Sig → ℝ≥0∞) (g : View → Sig → ℝ≥0∞) (G : ℝ≥0∞),
  Short s → 6 ≤ L → (∀ r, φ r ≤ 1) → (∀ v σ, φ ((v, none), none) ≤ φ ((v, none), some σ) + g v σ) →
  (∀ v, ∑' σ, g v σ ≤ G) →
  mean (law (attempt (fixedHash H) A s d mu)) φ + mean ((unif _).bind fun b => probe H A s (b + e) d mu) φ ≤
    mean (own H L A s mu) φ + mean (masks.bind fun m => probe H A s (maskSample A m) d mu) φ +
      (.ofReal (stepLoss A) + G * (L * 2⁻¹ ^ 25600))

/-! ## The run as a recursion -/
/-- `μ` under a fixed hash. -/
def muOf (H : Bytes → Out) (pk : PK) (m : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ m))
/-- What a forger is, once it has its key, for attempts that show values of `Sh`. -/
abbrev RunOf (Sh : Type) := Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) fun _ => Sh) (Bytes × Sig)
abbrev AnswersOf (Sh : Type) := ℕ → Vec 6 Fq → Bytes → PMF (Sh × Option Sig)
abbrev Run := RunOf Shown
abbrev Answers := AnswersOf Shown
/-- The mean of `last` at the end of the run. -/
def val {Sh : Type} (ans : AnswersOf Sh) (last : Bytes × Sig → Log → ℝ≥0∞) : RunOf Sh → Log → ℝ≥0∞
  | .ret o, log => last o log
  | .draw p k, log => mean p fun b => val ans last (k b) log
  | .ask (.inl y) _, _ => y.elim
  | .ask (.inr x) k, log => mean (ans log.length x.1 x.2) fun r => val ans last (k r.1) ((x.2, r.2) :: log)
/-- The stock verifier's verdict under a fixed hash. -/
def valid (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) : ℝ≥0∞ := law (accepts (fixedHash H) 55 pk o.1 o.2) True
/-- The chance of a win at the end. -/
def wins (H : Bytes → Out) (pk : PK) (strong : Bool) (o : Bytes × Sig) (log : Log) : ℝ≥0∞ :=
  valid H pk o * ind (if strong then (o.1, some o.2) ∉ log else o.1 ∉ log.map Prod.fst)
/-- With every attempt simulated, the run is the run of the reduction inside the stock game. -/
def Inside : Prop := ∀ H expandA L (strong : Bool) (B : Forger (.plain H expandA)) (a : Rho × Mat) (s : Pair),
  let W : World := .plain H expandA
  let Γ := W.mldsa true Stock.key L 55
  let pk := PK.of a (image a.2 s)
  val (fun _ _ m => own H L a.2 s (muOf H pk m)) (wins H pk strong) (B (a, image a.2 s)) [] ≤
    mean (law ((toStock W L B (a, image a.2 s)).serve (Γ.oracle (a, s)) [])) fun r => wins H pk strong r.1 r.2
end Gyre.Online
