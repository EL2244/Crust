import Ml87.ShortLived.Proof.EnvPlan
-- A copy of `ShortLived.Proof.EnvSteps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The games of the real half of `Env.RealToIdeal`

The steps lead from `Env.chance` to `Env.Plan.fixedGame .real`:
1. `clearGame`: at a session the real signer first clears its point from the table of writes, so that it reads `H`
   there. Until a session's point is one that a write holds, this is the real game (at most `q μ` a session).
2. `setGameE`: the signer sets its point to a fresh value (the rule on set points). Writes and sets share one table, the
   later one counting.
3. the same with exact Gaussians, then `aheadGameE` with the set values and challenges drawn at the start, then
   `fixedGame .real`, as in `ShortLived.Proof.Plan`. -/
noncomputable section
namespace ShortLived.Env.Steps
open Common ShortLived ShortLived.Plan Classical Function
variable (S : Signer) {α : Type} (fin : Env.Test α)

/-- A write of the adversary: only points of 1088 bytes. -/
def write (x : Bytes) (v : Out) (T : Bytes → Option Out) : Bytes → Option Out :=
  if x.length = 1088 then update T x (some v) else T
/-- Game 1: the real signer, which clears its point from the table before it reads `H` there. -/
def clearStep (a : Rho × Mat) : (x : Env.Move S.X S.Off) → State S × (Bytes → Option Out) →
    Prg (x.Reply × State S × (Bytes → Option Out))
  | .core (.open k msg g o), (st, T) => match st.t, st.sessions k with
    | some t, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP g y))
        let mu ← digest (look T) (PK.of a t) msg
        let T' := update T (mu ++ w1Encode (S.point o x)) none
        let (_, c) ← challengeOf (look T') mu (S.point o x)
        pure (some x, { st with sessions := update st.sessions k (some ⟨mu, c, y.1, g⟩) }, T')
      else pure (none, st, T)
    | _, _ => pure (none, st, T)
  | x, u => Env.step S a x u
def clearGame (𝒜 : Env.Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (clearStep S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none)
  (fin r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2)
/-- Game 2: the signer of `Plan.setStep`, and writes into the same table. -/
def setStepE (a : Rho × Mat) : (x : Env.Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .core m, g => setStep S a m g
  | .program x v, g => pure ((), ⟨g.st, write x v g.table⟩)
def setGameE (𝒜 : Env.Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (setStepE S a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table)
/-- Game 4: the set values and the challenges drawn at the start. -/
def aheadStepE (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) :
    (x : Env.Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .core m, g => aheadStep S a outs cs m g
  | .program x v, g => pure ((), ⟨g.st, write x v g.table⟩)
def aheadGameE (𝒜 : Env.Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let (outs, cs) ← ahead S
  let r ← (𝒜 a).serve (aheadStepE S a outs cs) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table)

/-! ## The steps -/
/-- Calls of `H` alone. -/
def isHash {X Off : Type} : Env.Move X Off → Bool | .core (.hash _) => true | _ => false
def isWrite {X Off : Type} : Env.Move X Off → Bool | .program .. => true | _ => false
/-- Step 1: a session's point is one that a write holds at most `q μ` of the time. -/
def Clears : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (α : Type) (fin : Env.Test α)
  (𝒜 : Env.Adversary S α) (qw : ℕ), (∀ a, Law.Calls isWrite (𝒜 a) qw) →
  Env.chance S fin 𝒜 ≤ Pr (clearGame S fin 𝒜) + S.cap * qw * μ
/-- Step 2 under the rule on set points. -/
def SetsRule : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (α : Type) (fin : Env.Test α)
  (𝒜 : Env.Adversary S α) (w : ℕ) (e : ℝ), (∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) →
  Reprogram.Resists (Frame.mark isHash) (framed 𝒜) 1 (4 * S.cap + w + 4) S.cap (S.cap * μ) e →
  Pr (clearGame S fin 𝒜) ≤ Pr (setGameE S fin 𝒜) + e
/-- Step 3: exact Gaussians. -/
def Laws : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (α : Type) (fin : Env.Test α)
  (𝒜 : Env.Adversary S α), Pr (setGameE S fin 𝒜) ≤ (1 + eS) ^ (S.cap + 1) * Pr (setGameE (exact S W) fin 𝒜)
/-- Step 4: values and challenges drawn at the start. -/
def Ahead : Prop := ∀ (S : Signer) (α : Type) (fin : Env.Test α) (𝒜 : Env.Adversary S α),
  Pr (setGameE S fin 𝒜) = Pr (aheadGameE S fin 𝒜)
/-- Step 5: the simulated signer on real hints. -/
def Keeps : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (α : Type) (fin : Env.Test α)
  (𝒜 : Env.Adversary S α), Pr (aheadGameE (exact S W) fin 𝒜) = Pr (Env.Plan.fixedGame S W fin .real 𝒜)
end ShortLived.Env.Steps
