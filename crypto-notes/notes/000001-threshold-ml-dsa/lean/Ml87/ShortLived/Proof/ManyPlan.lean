import Ml87.ShortLived.Statement.Env
-- A copy of `ShortLived.Proof.ManyPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the bound for many signers

Game `j` (`hyb j`) has the signers before `j` real and the others ideal, with uniform keys; the real game is game `U`.
Step `j` reads game `j + 1` as the game of `ShortLived.Env` for signer `j`, whose adversary `embed j` plays the other
signers and writes the ideal ones' points; `Env.RealToIdeal` then leads to game `j`. In game 0 all signers are ideal;
their keys are planted from one target, and a forgery solves SelfTargetMSIS. -/
noncomputable section
namespace ShortLived.Many.Plan
open Common Common.Ladder ShortLived ShortLived.Many Classical Finset Function
variable (S : Signer) (W : Widths)

/-! ## The games -/
/-- Signers before `j` real, the others ideal with uniform keys. -/
def makeAt (j : ℕ) (i : ℕ) : Prg (Slot S × Vec 7 ℤ) :=
  if i < j then realSlot S else do let t ← sample (unif (Vec 8 Fq)); idealSlot S W (fun o => (t + o, t)) 0
def hyb (U j : ℕ) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); winsOn S a (← played S U 𝒜 a (makeAt S W j))

/-! ## Signer `j` inside the game of `Env` -/
/-- The calls of `Env`. -/
abbrev EnvProg := Prog (Env.Move S.X S.Off) Env.Move.Reply
def envHash (x : Bytes) : EnvProg S Out := call (R := Env.Move.Reply) (.core (.hash x))
/-- A program on `H`, with its calls made in `Env`. -/
def onEnv {β : Type} (p : Prg β) : EnvProg S β := p.via (envHash S)
/-- The other signers: real ones, and ideal ones that write their points into `Env`'s table. -/
inductive Other (S : Signer) | real (st : State S) | ideal (p : Fixed) (t : Option (Vec 8 Fq × Vec 8 Fq)) (sessions : ℕ → Option Session)
def Other.key {S : Signer} : Other S → Option (Vec 8 Fq) | .real st => st.t | .ideal _ t _ => t.map (·.1)
def Other.sessions {S : Signer} : Other S → ℕ → Option Session | .real st => st.sessions | .ideal _ _ ss => ss
/-- The other signers and the next free number. -/
structure Outer (S : Signer) where (others : ℕ → Option (Other S)) (next : ℕ)
/-- An ideal signer's step, with its point written into `Env`'s table. -/
def idealStep (a : Rho × Mat) (p : Fixed) : (m : ShortLived.Move S.X S.Off) → Option (Vec 8 Fq × Vec 8 Fq) →
    (ℕ → Option Session) → EnvProg S (m.Reply × Option (Vec 8 Fq × Vec 8 Fq) × (ℕ → Option Session))
  | .hash x, t, ss => (·, t, ss) <$> envHash S x
  | .key _ o, t, ss => pure (match t with | none => (some (p.key o).1, some (p.key o), ss) | some _ => (none, t, ss))
  | .open k msg g o, t, ss => match t, ss k with
    | some t', none => if k < S.cap then do
        let x := S.form (image a.2 (p.h k) - scale (p.cs' k) t'.2)
        let mu ← onEnv S (digest call (PK.of a t'.1) msg)
        let _ ← call (R := Env.Move.Reply) (.program (mu ++ w1Encode (S.point o x)) (p.outs k))
        pure (some x, t, update ss k (some ⟨mu, p.cs k, (p.h k).1, g⟩))
      else pure (none, t, ss)
    | _, _ => pure (none, t, ss)
  | .answer k, t, ss => pure (match ss k with
    | some e => if ∀ i, load ss k i ≤ S.B * 2 ^ 32 then (some e.y, t, ss) else (none, t, ss)
    | none => (none, t, ss))
/-- **The embedding of step `j`.** Signer `j` is `Env`'s signer; the others are made as in game `j`. -/
def embedHost (U j : ℕ) (a : Rho × Mat) : (x : Move S.X S.Off) → Outer S → EnvProg S (x.Reply × Outer S)
  | .hash x, d => (·, d) <$> envHash S x
  | .new, d => if d.next < U then
      if d.next = j then pure (some j, { d with next := j + 1 }) else do
        let o ← onEnv S (makeAt S W (j + 1) d.next)
        let other : Other S := match o.1 with | .real st => .real st | .sim p t ss => .ideal p t ss
        pure (some d.next, ⟨update d.others d.next (some other), d.next + 1⟩)
    else pure (none, d)
  | .signer i m, d => if i = j ∧ j < d.next then call (R := Env.Move.Reply) (.core m) >>= fun r => pure (r, d) else
      match d.others i with
      | some (.real st) => (fun r => (r.1, { d with others := update d.others i (some (.real r.2)) })) <$>
          onEnv S (stepWith S call a m st)
      | some (.ideal p t ss) => (fun r => (r.1, { d with others := update d.others i (some (.ideal p r.2.1 r.2.2)) })) <$>
          idealStep S a p m t ss
      | none => onEnv S ((·, d) <$> refuse S call m)
/-- What the embedding outputs: the matrix, the adversary's output, and the other signers. -/
abbrev Told (S : Signer) := (Rho × Mat) × (ℕ × Bytes × List Sig) × Outer S
def embed (U j : ℕ) (𝒜 : Adversary S) : Env.Adversary S (Told S) := fun a => do
  let r ← (𝒜 a).serve (embedHost S W U j a) ⟨fun _ => none, 0⟩
  pure (a, r.1, r.2)
/-- Sessions that carry only their digests, which is all that `winsWith` reads. -/
def ofDigests (ms : ℕ → Option Bytes) : ℕ → Option Session := fun k => (ms k).map fun mu => ⟨mu, 0, 0, 0⟩
/-- The win of game `j`, read from the embedding's output and from `Env`'s signer. -/
def test (j : ℕ) : Env.Test (Told S) := fun x t ms =>
  let i := x.2.1.1
  if i = j then winsWith S call x.1 x.2.1.2 t (ofDigests ms)
  else winsWith S call x.1 x.2.1.2 ((x.2.2.others i).bind Other.key) fun k => (x.2.2.others i).bind (·.sessions k)

/-! ## The steps -/
/-- The real game is game `U`. -/
def Starts : Prop := ∀ (S : Signer) W U (𝒜 : Adversary S), chance S U 𝒜 = Pr (hyb S W U U 𝒜)
/-- Game `j + 1` is the game of `Env` for the embedding of signer `j`, its MLWE-G reduction is that of `Many`, and its
ideal form is game `j`. -/
def Embeds : Prop := ∀ (S : Signer) W (σ0 : ℝ × ℝ) U j (𝒜 : Adversary S), j < U →
  Pr (hyb S W U (j + 1) 𝒜) = Env.chance S (test S j) (embed S W U j 𝒜) ∧
  mlweG σ0 (Env.toKeyEnv (test S j) W σ0 (embed S W U j 𝒜)) = mlweG σ0 (toKeyG W σ0 U j 𝒜) ∧
  Pr (Env.simGame S (test S j) (embed S W U j 𝒜) (Env.ideal S W)) = Pr (hyb S W U j 𝒜)
/-- The embedding's counts: at most `q + U (6 cap + 2)` calls and writes, and the test at most `8 w + 4`. -/
def Counts : Prop := ∀ (S : Signer) W U j q w (𝒜 : Adversary S), (∀ a, (𝒜 a).Calls Move.isHash q) →
  (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) →
  (∀ a, (embed S W U j 𝒜 a).Calls Env.Move.counts (q + U * (6 * S.cap + 2))) ∧
  ∀ x t ss, x.2.1.2.2.length ≤ w → (test S j x t ss).Calls (fun _ => true) (8 * w + 4)
/-- **The end.** With all signers ideal, their keys are planted from one target, and a forgery solves SelfTargetMSIS. -/
def Ends : Prop := ∀ (S : Signer) W U q w (𝒜 : Adversary S), (∀ a, (𝒜 a).Calls Move.isHash q) →
  (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) →
  Pr (hyb S W U 0 𝒜) ≤ World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom +
    U ^ 2 / 2 ^ 15357 + (calls S U q w : ℝ) ^ 2 / 2 ^ 512

/-! ## The steps for a larger game, whose adversary gives its own verdict -/
/-- Game `j`, decided by the verdict. -/
def hybT (U j : ℕ) (𝒜 : Judged S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); (·.1.1) <$> (𝒜 a).serve (simHost S U a (makeAt S W j)) .empty
/-- One step, for an adversary with at most `q` calls of `H`. -/
def StepT : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U j : ℕ), S.Fit W eS μ → Splits S W σ0 → j < U →
  ∀ (𝒜 : Judged S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  Pr (hybT S W U (j + 1) 𝒜) ≤ S.cap * (2 * calls S U q 0 + 4 * S.cap + 4) * μ + preFactor S eS * mlweG σ0 (toKeyT W σ0 U j 𝒜) +
    stepFactor S eS * Pr (hybT S W U j 𝒜)
/-- One step under the rules on oracles. -/
def StepTRules : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U j : ℕ), S.Fit W eS μ → Splits S W σ0 → j < U →
  ∀ (𝒜 : Judged S) (v : Rules), v.Bounds Move.isHash 𝒜 →
  Pr (hybT S W U (j + 1) 𝒜) ≤ S.cap * (U * S.cap) * μ + v.set 1 (5 * U * S.cap + 4 * S.cap + 4) S.cap (S.cap * μ) +
    preFactor S eS * mlweG σ0 (toKeyT W σ0 U j 𝒜) + stepFactor S eS * Pr (hybT S W U j 𝒜)
/-- Two signers hold sessions with one digest. -/
def Clash {S : Signer} (d : Desk S) : Prop := ∃ i j k l e f, i ≠ j ∧ (d.slots i).bind (·.sessions k) = some e ∧
  (d.slots j).bind (·.sessions l) = some f ∧ e.mu = f.mu
/-- Game 0, where a clash counts as a win. -/
def endGame (U : ℕ) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← played S U 𝒜 a (makeAt S W 0)
  (· ∨ Clash r.2) <$> winsOn S a r
def EndsClash : Prop := ∀ (S : Signer) W U q w (𝒜 : Adversary S), (∀ a, (𝒜 a).Calls Move.isHash q) →
  (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) →
  Pr (endGame S W U 𝒜) ≤ World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom +
    U ^ 2 / 2 ^ 15357 + (calls S U q w : ℝ) ^ 2 / 2 ^ 512
def EndsClashRules : Prop := ∀ (S : Signer) W U (𝒜 : Adversary S) (v : Rules), v.Bounds Move.isHash 𝒜 →
  Pr (endGame S W U 𝒜) ≤ World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 +
    v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512))
end ShortLived.Many.Plan
