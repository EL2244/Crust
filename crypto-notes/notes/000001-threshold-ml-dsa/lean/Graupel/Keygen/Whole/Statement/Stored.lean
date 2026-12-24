import Graupel.Keygen.Whole.Statement.Claim
/-! # Graupel with no dealer: what the parties store is true

This is the part of Theorem 2 of proofs/graupel-keygen.md that speaks of key generation, over the ideal engine. Stores reads
the engine's own secrets, which no protocol over the engine holds, so it does not pass to the lattice engine. StoresSome
reads the last state alone, so it has the form that the engine's step takes, and no claim takes this step. There the
engine's terms would have content only with a way to find the secrets, which the shares give if T honest parties store. The mark, the openers of that theorem
and resharing are not covered. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (OnPoly primeQ)
/-- The game of Host.chance with the engine's values drawn first, and with a test on them and on the last state. -/
def Host.trial {α : Type} (H : Host α) (N : ℕ) (C : Finset Party) (A : H.Adversary) (test : Made → H.S → Prop) : ℝ :=
  (Env.random H.ν).Pr do
    let d ← sample Drawn.law; let y ← H.init
    let answer : (x : H.Q ⊕ Names) → Bool × H.S → Prog H.Z H.V (Tamper.Named H.R Names x × Bool × H.S)
      | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> H.answer x s.2
      | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> H.enter (handed N C σ d.whole) s.2
    (fun r => test d.made r.2.2) <$> (A y.1).serve answer (false, y.2)
/-- The key passes the key test and t is true. For some Γ, each group and the tie meet their bounds of Table 5 in specs/graupel-keygen.md, which scale
with √(T / 128), and the table passes the test on errors of the ideal key generation. -/
def TrueTable (T : ℕ) (κ : Made) (t : Table) : Prop := KeyTest κ.s ∧ t.t = image t.A κ.s ∧ ∃ Γ w,
  (∀ g : Group, 128 * Projection.normSq g.primes.prod (flat (g.read ((t.bodiesSk, t.bodiesOk) - phi κ.value t Γ 0))) <
    T * layout.boundSq (.ofNat _ g.number)) ∧ 128 * Checks.lenSq (tie Γ (autoOf κ.value)) < T * 2 ^ 75 ∧
  ∑ k, (Γ k - gammaCentre κ.s k) ^ 2 ≤ 11586 ^ 2 ∧ Tamper.Short ⟨t, κ.s, Γ, κ.g, (κ.sk, w), κ.ok⟩
/-- Modulo each prime of Q, the shares of the parties in S lie on polynomials of degree below T with ok at 0. This asks
nothing if S has fewer than T members. -/
def TrueShares (T : ℕ) (κ : Made) (S : Finset Party) (x : Party → RQ) : Prop := ∀ l k,
  OnPoly T (S.image (·.val + 1)) (κ.ok k : ZMod (primeQ l)) fun i => (coefficients (x (.ofNat _ (i - 1))) k).val
variable (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)
/-- All parties that have stored hold one true table, one handle and true shares. The handle is one by the model. -/
def TrueStore (κ : Made) (s : Run) (g : Config (scheme F T N)) : Prop :=
  let S : Finset Party := {i ∈ honest N C | s.round i = 32}; let p (i : Party) : Secrets := State.secrets (g.state i)
  TrueTable T κ g.log.pub ∧ TrueShares T κ S (fun i => (p i).share) ∧ ∃ h, ∀ i ∈ S, (p i).table = g.log.pub ∧ (p i).handle = h
/-- A party stores, and the store is not true, with at most the chance that the checks leave. -/
def Stores : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → Counted T N C loads F A qH M →
  (host T N C loads F).trial N C A (fun κ s => s.1.stored.isSome ∧ ¬ TrueStore T N C F κ s.1 s.2.1) ≤ checks (qH + M)
/-- The same bound for a game whose goal reads the last state alone: a party stores, and no secrets make the store true. -/
def StoresSome : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → Counted T N C loads F A qH M →
  Host.chance N C { host T N C loads F with last := fun _ s => pure (s.1.stored.isSome ∧
    ∀ κ ∈ Made.law.support, ¬ TrueStore T N C F κ s.1 s.2.1) } A ≤ checks (qH + M)
end Graupel.Keygen.Whole
