import Ml87.Glaze.Common.KeyOnly.Statement
import Common.Hops.Gains
-- A part of `Common.KeyOnly.Statement` at the constants of ML-DSA-87.
/-! # The game with a test on masses, and closeness to the simulator

These are steps of the proof of `JointTest.Forges`, and no claim reads them. `Only` serves other proofs too. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal

/-- The game opens an attempt only within these caps, where `n` attempts were opened before. `Unguarded` removes the test
on `p` from the game. A design that draws its nonces ahead must defer the part of the draw that makes `w₁` fresh, and one that shows `w₁` before the message does not fit. -/
def Caps.Allow (C : Caps) {S : Type} (n : ℕ) (p : PMF (List High × S)) : Prop :=
  n < C.Q ∧ (∀ z ∈ p.support, z.1.Nodup ∧ z.1.length ≤ C.m) ∧ ∀ w, (p.map fun z => w ∈ z.1) True ≤ .ofReal C.ε
/-- Each call on each path of the program meets `P`, whatever the answers. -/
def Only {Q α : Type} {R : Q → Type} (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
variable (F : Signer) (C : Caps)
/-- An attempt has distinct candidates, at most `m`, and none with a chance over `ε`. -/
def Caps.Fit {S : Type} : Ask S → Prop | .ball _ => True | .attempt _ p => ∀ n < C.Q, C.Allow n p

/-! ## The real game -/
/-- How the game answers the signer. It logs the message of each attempt that it opens. -/
def answer {S : Type} (pk : PK) : (y : Ask S) → List Bytes → P (y.Ans × List Bytes)
  | .ball ct, l => (·, l) <$> call (List.ofFn ct)
  | .attempt msg p, l => if C.Allow l.length p then do
      let mu ← digest call pk msg; let z ← sample p
      let o ← z.1.mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      pure (some (o, z.2), msg :: l)
    else pure (none, l)
def host (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (answer C k.pub.pk) s.2
/-- The adversary wins with a signature that the stock verifier accepts under a valid key, on a message on which no
attempt was opened. -/
def game (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (host F C k) (F.start, [])
  pure ((← accepts call 75 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)

/-! ## The premise: the simulator is close to the signer -/
/-- The candidates with fresh uniform values in place of the values of the hash. -/
def detach {S : Type} (ball : Dig → Out) : (y : Ask S) → ℕ × Writes → PMF (y.Ans × ℕ × Writes)
  | .ball ct, s => pure (ball ct, s)
  | .attempt msg p, s => if C.Allow s.1 p then do
      let z ← p; let y ← unif (Fin z.1.length → Out)
      let o := List.ofFn fun i => (z.1[i], y i)
      pure (some (o, z.2), s.1 + 1, s.2 ++ [(msg, o)])
    else pure (none, s)
/-- One step of the signer on fresh values, which it shows beside its reply. -/
def detached (ball : Dig → Out) (k : Key) (x : F.Call) (s : F.State × ℕ) : PMF ((F.Reply x × Writes) × F.State × ℕ) :=
  (lawWith (detach C ball) (F.step k x s.1) (s.2, [])).map fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)
/-- A stage `x ↦ factor · x ^ power + error` of a proof by Rényi divergence, ratio of masses or statistical distance. -/
structure Stage where (factor power error : ℝ)
def Stage.Ok (s : Stage) : Prop := 0 < s.factor ∧ 0 < s.power ∧ s.power ≤ 1 ∧ 0 ≤ s.error
/-- The stages one inside the other, the first outermost. -/
def chain : List Stage → ℝ → ℝ
  | [], x => x
  | s :: l, x => s.factor * chain l x ^ s.power + s.error
/-- For each good key, each function in place of the hash on commitment hashes and each environment `D`, an event on a run
that ends with a valid key is bounded by its chance beside the simulator. No oracle appears here. -/
def Close (good : Key → Prop) (Φ : ℝ → ℝ) : Prop := ∀ ball k (D : Prog F.Call (fun x => F.Reply x × Writes) Prop), good k →
  ((lawWith (detached F C ball k) D (F.start, 0)).toOuterMeasure {r | r.1 ∧ F.valid r.2.1}).toReal ≤
  Φ ((lawWith (fun x s => fixed ball (F.sim k.pub x s)) D F.simStart).toOuterMeasure {r | r.1}).toReal
/-- A uniform seed and matrix, and a secret drawn from `χ`. -/
def ideal (χ : PMF Pair) : PMF Key := do pure (← unif (Rho × Mat), ← χ)

/-! ## Terms of the steps -/
/-- A step of the signer or of the simulator makes at most `w` calls, and the simulator opens at most `w` attempts in it. -/
structure Light (w : ℕ) : Prop where
  step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w
  sim : ∀ k x s, (F.sim k x s).Calls (fun _ => true) w ∧ Leaves (·.1.2.length ≤ w) (F.sim k x s)
/-- The probability that the key is not good. -/
def spoilt (good : Key → Prop) : ℝ := (F.key.toOuterMeasure {k | ¬ good k}).toReal
end Common.KeyOnly
