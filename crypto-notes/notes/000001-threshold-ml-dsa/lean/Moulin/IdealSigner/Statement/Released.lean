import Moulin.IdealSigner.Statement.Stock
/-! # Late approval: a message counts as signed only when its response is released

The signer is that of `Statement/Box`. The game is easier to win: the adversary may commit to a message many times, see the honest
part of `w` and see `v`, see attempts rejected or leave them, and still win with a signature on that message, so long as no
attempt on it showed `b = 1` with the honest part of `z`.

The simulator must then leave `H` alone where a forgery may sit. It draws `v` and the verdict `b` at the commitment, and writes
`H` only if `b = 1`. Nothing shows `b` before the release, so an attempt that the adversary leaves is unwritten with chance
at least `1 - max p₀(v) ≥ 0.393`. The solvers' advantage therefore enters with the factor `2.545`, or 1.35 bits. The term
`2^-198` beside it pays once more for matrices on which the dither does not smooth.

The model, its limits and the function `bound` are those of `Moulin.IdealSigner.Statement`. Only the list of closed messages, the
simulator, `lastUnwritten` and `late` differ. `Statement/ReleasedSteps` has the parties' sampler and ExpandA from SHAKE128. Further limits:
* No call models approval. The signer answers each release that the caller asks for, and a protocol that asks for consent
  before its last round is tied to this game apart (`MoulinUnaided.Released`).
* The verdict and the response come in one reply. Forms that show `b` apart from `z` are left out, and so are the
  three-round form, the form that names the other parties' nonce shares at each opening, and Graupel.
* The cap on attempts counts openings over all messages, approved or not.
* Both sizes pay the constant of the smaller one. For the larger size alone `proofs/moulin-signing.md` has 0.546 in place of 0.607.
* The strong form, which counts signatures and not messages, is in `Statement/Strong`. -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function

/-! ## The game -/
/-- The message with its `μ` for each opened attempt, and those for which a response was released. -/
structure Book where (opened : BlockId × Fin 4 → Option (Bytes × Bytes)) (released : List (Bytes × Bytes))
def Book.empty : Book := ⟨fun _ => none, []⟩
/-- What a call and its reply add, where `last` is the newest entry of the signer's log. -/
def Book.note (B : Book) (last : Option (Bytes × Bytes)) : (x : Call) → x.Reply → Book
  | .commit no j .., some _ => { B with opened := update B.opened (no, j) last }
  | .release no j, some (some _) => { B with released := (B.opened (no, j)).toList ++ B.released }
  | _, _ => B
variable (C : Caps)
/-- The game against the ideal signer, in which the released messages stand in place of the log. -/
def game (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answer C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o { σ.2.1 with log := σ.2.2.released }

/-! ## The reduction -/
/-- The values `v` and `b` that the simulator has drawn ahead. -/
abbrev Verdicts := BlockId × Fin 4 → Fp × Bool
/-- An attempt with `b = 1` opens as in the first simulator. One with `b = 0` shows a uniform `w`, reads `H` for its pick and
writes nothing. The calls `test` and `release` show the values `v` and `b` drawn at the opening, and all other calls go to the first simulator. -/
def simulate (i : Instance) (sd₀ : LateSeed) : (x : Call) → (State × Table) × Verdicts → Code (x.Reply × (State × Table) × Verdicts)
  | .commit no j msg rest pub, ((σ, T), D) => match σ.key, σ.attempt no j with
    | some (pk, _), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let v ← sample (unif Fp); let b ← sample (coin (publicChance no.2.row v))
        let y ← if b then IdealSigner.simulate C i sd₀ (.commit no j msg rest pub) (σ, T) else do
          let mu ← digest T.read pk msg; let w ← sample (unif (Vec 6 Fq)); let p ← pick T.read pk.A mu (rounded w rest pub)
          pure (some w, { σ.setAttempt no j { τ with stage := .opened p } with log := (msg, mu) :: σ.log }, T)
        pure (y.1, y.2, update D (no, j) (v, b))
      else pure (none, (σ, T), D)
    | _, _ => pure (none, (σ, T), D)
  | .test no j c, ((σ, T), D) => pure <| match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } => let v := (D (no, j)).1
      (some v, (σ.setAttempt no j { τ with stage := .tested p c v }, T), D)
    | _ => (none, (σ, T), D)
  | .release no j, ((σ, T), D) => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c _, .. } => if p.c = c then
        (some (if (D (no, j)).2 then some τ.y.1 else none), (σ.setAttempt no j { τ with stage := .spent }, T), D)
      else (none, (σ, T), D)
    | _ => (none, (σ, T), D)
  | x, (u, D) => (fun y => (y.1, y.2, D)) <$> IdealSigner.simulate C i sd₀ x u
/-- This simulator with a last step. -/
def reduction {β : Type} (last : Output → Instance → State × Table → Code β) :
    Layer Unit Call.Reply Output Instance (fun _ : Bytes => Out) β where
  σ := (Instance × LateSeed) × (State × Table) × Verdicts
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first i := (fun sd => ((), (i, sd), (State.empty, fun _ => none), fun _ => (0, false))) <$>
    sample (given (unif LateSeed) (·.rho = i.1.1))
  host x u := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
  last o u := last o u.1.1 u.2.1
/-- The distinguisher for MLWE says whether the adversary gave a valid key, or a valid signature whose point `μ ‖ w₁` the
simulator did not write. The other three last steps are those of the first reduction. -/
def lastUnwritten (o : Output) (_ : Instance) (u : State × Table) : Code Prop := u.1.key.elim (pure False) fun (pk, t) => do
  let forged ← o.forgery.elim (pure False) fun (msg, sig) => do
    let ok ← accepts u.2.read 55 pk msg sig; let (mu, w₁, _) ← recompute u.2.read pk msg sig
    pure (ok ∧ u.2 (mu ++ w1Encode w₁) = none)
  pure (forged ∨ ∃ g ∈ o.guesses, ValidKey pk.A t g)
abbrev forger := reduction C lastForgery
abbrev finder := reduction C lastKey
abbrev distinguisher := reduction C lastUnwritten
abbrev solver := reduction C lastTarget

/-! ## The claims -/
variable (A : Adversary)
/-- Key-only forgery with `t` in full, plus key recovery. -/
def toForgery : ℝ := World.rom.nma65 true ((forger C).run A) + KeyOnly.recovery World.rom Stock.key ((finder C).run A)
/-- MLWE plus SelfTargetMSIS, both at the parameters of ML-DSA-65's own proof. -/
def toLattices : ℝ := (World.rom.mlwe65 fun a t => (distinguisher C).run A (a, t)) +
  World.rom.stmsis65 fun a t => (solver C).run A (a, t)
/-- The two forgers against a stock signer that makes at most `L` attempts, as in `Statement/Stock`. -/
def toStock (pre : Bytes) (S : LowBits.Solver) (N L : ℕ) : ℝ := open LowBits in
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom ((forger C).run A))) +
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A)))) +
  2 * (1 / 2 ^ 200 + cone N + N / 2 ^ 512) + 1 / 2 ^ 171
/-- The price of late approval on the solvers' advantage `Y`. -/
def late (Y : ℝ) : ℝ := 2.545 * Y + 1 / 2 ^ 198
/-- The public probability of acceptance is at most 0.607 at each `v`, for both sizes. -/
def Rate : Prop := ∀ (k : Size) v, publicChance k.row v ≤ 0.607
/-- The claims of `IdealSigner.Secure` for this game. -/
def Secure (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (late (toForgery C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (late (toLattices C A)) ∧
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
/-- **Classical adversaries** with `n` oracle calls and `M` messages. -/
def Classical : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M →
  n + M ≤ 2 ^ 256 → Secure C A α (Gains.counted n) M
/-- **Quantum adversaries** with `n` calls in superposition in `d` layers and `h` classical calls. -/
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 →
  Secure C A.shadow α (Gains.quantum n d h) M
/-- The first ending, carried to the stock signer. -/
def ToStock : Prop := ∀ C A pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → toForgery C A ≤ toStock C A pre S N L
/-- **The bound at the standard's game**, EUF-CMA of the stock signer, for the game on `μ`. It says nothing below about `N = 2^38`. -/
def AtStock : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M pre S N L, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 →
  (game C .mu).chance A.shadow ≤ bound C.resharings C.attempts α
    (late (toStock C A.shadow pre S N L + (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512)))
/-- The base of the power in the second bound is never negative. -/
def Positive : Prop := ∀ C A, 0 ≤ late (toLattices C A)
/-- **In numbers**, in the setting of `IdealSigner.Figure`, whose factor 1.02 becomes 2.6. It is void wherever that figure is. -/
def Figure : Prop := ∀ C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Range C 4096 → C.resharings ≤ 2 ^ 22 →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  let win := (game C .mu).chance A.shadow
  win ≤ 2.6 * (toForgery C A.shadow + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 137 ∧
    win ≤ 2.6 * (toLattices C A.shadow + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 137
/-- The counts of `IdealSigner.Light`, for this simulator. -/
def Light {β : Type} (last : Output → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (reduction C last) Call.isOracle (fun _ => true) (reduction C last).run (fun u => (u.1, u.2.1.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1
/-- **The solvers make few calls.** Their last steps are written above and in `Statement/Reduction`. Running time is not counted. -/
def Cheap : Prop := ∀ C, Light C lastForgery ∧ Light C lastKey ∧ Light C lastUnwritten ∧ Light C lastTarget
/-- The game covers the first one: each win there is a win here. -/
def Stronger : Prop := ∀ C new A, (IdealSigner.game C new).chance A ≤ (game C new).chance A
/-- The claims of this file. -/
def Claim : Prop := Rate ∧ Classical ∧ Quantum ∧ ToStock ∧ AtStock ∧ Positive ∧ Figure ∧ Cheap ∧ Stronger
end Moulin.IdealSigner.Released
