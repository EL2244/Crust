import Ml87.ShortLived.Statement.Many
-- A copy of `ShortLived.Statement.Env` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One honest signer among others: the step from real to ideal

This is a lemma for hybrid arguments, and no claim of security: its "adversary" is a reduction that simulates other signers
and writes their points. It is the one-signer game of `ShortLived.Statement.Game` with two changes. The caller may write
values of `H` at points of 1088 bytes, the length of `μ ‖ w₁` and of some inputs of digests (`program`), and all reads of `H`,
the signer's and the last test's among them, read those values first. And the game ends with any test `fin` of the caller's
output, the signer's key and the digests of its sessions, which sees no share, nonce or challenge. A caller that writes
freely passes the test of a forgery for sure, with either signer, so the bound says something only in a chain whose
writers are known.

`RealToIdeal` bounds the chance of such a test with the real signer by its chance with the *ideal* signer, whose key
vector is uniform and which answers from hints on a share that the key does not hold, setting its points: the chain of
`ShortLived.Proof.Plan` with the share given its copy split into a Gaussian of width `σ₀` and the rest, so that the swap
pays MLWE-G. `ShortLived.Many.Bound` and `Nilas.U.Bound` use it once for each signer. -/
noncomputable section
namespace ShortLived.Env
open Common Common.Ladder ShortLived ShortLived.Many Classical Finset Function

/-- The adversary makes a move of the one-signer game, or writes the value `v` of `H` at `x`. -/
inductive Move (X Off : Type) | core (m : ShortLived.Move X Off) | program (x : Bytes) (v : Out)
abbrev Move.Reply {X Off : Type} : Move X Off → Type | .core m => m.Reply | .program .. => Unit
/-- Calls of `H`. -/
def Move.isHash {X Off : Type} : Move X Off → Bool | .core (.hash _) => true | _ => false
/-- Writes. -/
def Move.isWrite {X Off : Type} : Move X Off → Bool | .program .. => true | _ => false
/-- Calls of `H` and writes, which the bound counts. -/
def Move.counts {X Off : Type} : Move X Off → Bool | .core (.hash _) => true | .program .. => true | _ => false
variable (S : Signer)
/-- The adversary's output is any value, which the game's last test reads with the hash as read at the end. -/
abbrev Adversary (α : Type) := Rho × Mat → Prog (Move S.X S.Off) Move.Reply α
/-- The real signer on the table of written values. -/
def step (a : Rho × Mat) : (x : Move S.X S.Off) → State S × (Bytes → Option Out) → Prg (x.Reply × State S × (Bytes → Option Out))
  | .core m, (st, T) => (fun r => (r.1, r.2, T)) <$> stepWith S (look T) a m st
  | .program x v, (st, T) => pure ((), st, if x.length = 1088 then update T x (some v) else T)
/-- The last test reads the output, the signer's key vector and the digest of each session, and calls `H`; the game
answers its calls with the hash as read. -/
abbrev Test (α : Type) := α → Option (Vec 8 Fq) → (ℕ → Option Bytes) → Prg Prop
/-- The digest of each session. -/
def digests (ss : ℕ → Option Session) : ℕ → Option Bytes := fun k => (ss k).map (·.mu)
variable {α : Type} (fin : Test α)
def game (𝒜 : Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none)
  (fin r.1 r.2.1.t (digests r.2.1.sessions)).via (look r.2.2)
def chance (𝒜 : Adversary S α) : ℝ := Pr (game S fin 𝒜)
/-- The simulated signer of `simStep` on fixed values, on the same table. -/
def simHost (a : Rho × Mat) (p : Fixed) : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)
  | .core m, st => simStep S a p m st
  | .program x v, st => pure ((), { st with table := if x.length = 1088 then update st.table x (some v) else st.table })
/-- The game with the signer that `make` draws, simulated. -/
def simGame (𝒜 : Adversary S α) (make : Rho × Mat → Prg Fixed) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (simHost S a (← make a)) .empty
  (fin r.1 (r.2.t.map (·.1)) (digests r.2.sessions)).via (look r.2.table)
/-- The ideal signer: a uniform key vector, and hints on a share that the key does not hold. -/
def ideal (W : Widths) (_ : Rho × Mat) : Prg Fixed := do
  let t ← sample (unif (Vec 8 Fq))
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  pure ⟨fun o => (t + o, t), outs, cs, cs',
    fun k => if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩
variable {S}
/-- **The MLWE-G reduction.** The signer's key image is the challenge plus the image of the rest of the share given its
copy, and its hints come from the copy. -/
def toKeyEnv (W : Widths) (σ0 : ℝ × ℝ) (𝒜 : Adversary S α) : World.rom.Distinguisher (Vec 8 Fq) := fun a b => do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let x ← sample (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => cs' k)
  let t := b + image a.2 x.1
  let r ← (𝒜 a).serve (simHost S a ⟨fun o => (t + o, t), outs, cs, cs', fun k => if hk : k < S.cap then x.2 ⟨k, hk⟩ else 0⟩) .empty
  (fin r.1 (r.2.t.map (·.1)) (digests r.2.sessions)).via (look r.2.table)
variable (S)
/-- **From the real signer to the ideal one**, for any test at the end: the rule on set points (and a point of the
signer that a write already holds, at most `q μ` a session), the one-signer chain, and MLWE-G. The adversary makes at most `q` calls of `H` and writes, and its test at most `w` further calls. -/
def RealToIdeal : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (α : Type) (fin : Test α) (𝒜 : Adversary S α) (q w : ℕ), (∀ a, (𝒜 a).Calls Move.counts q) →
    (∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) →
  chance S fin 𝒜 ≤ S.cap * (2 * q + 4 * S.cap + w + 4) * μ + preFactor S eS * mlweG σ0 (toKeyEnv fin W σ0 𝒜) +
    stepFactor S eS * Pr (simGame S fin 𝒜 (ideal S W))
/-- **The same under the rules on oracles**: the adversary's calls of `H` enter only through `v`, its at most `qw`
writes only through the chance that one holds a point of the signer. `RealToIdeal` is the case `Rules.counted`. -/
def RealToIdealRules : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (α : Type) (fin : Test α) (𝒜 : Adversary S α) (qw w : ℕ) (v : Rules), (∀ a, Law.Calls Move.isWrite (𝒜 a) qw) →
    (∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) → v.Bounds Move.isHash 𝒜 →
  chance S fin 𝒜 ≤ S.cap * qw * μ + v.set 1 (4 * S.cap + w + 4) S.cap (S.cap * μ) +
    preFactor S eS * mlweG σ0 (toKeyEnv fin W σ0 𝒜) + stepFactor S eS * Pr (simGame S fin 𝒜 (ideal S W))
end ShortLived.Env
