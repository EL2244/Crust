import RimeCapped.Statement.Box
import RimeCapped.Statement.Core
/-! # The simulator and the three reductions

The simulator answers a caller of the core from the box. When an attempt is drawn it tosses its flag b, which is 1 with chance 1/M. If b = 1 it also draws
the value o of H at the challenge input, and arms the attempt with the challenge that o gives. It writes o at the input that Reveal fixes. All other
inputs are passed on to H. It is *lost* if an input that Reveal fixes was met before, or if the box stops. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Common Row
open scoped ENNReal
variable {ρ : Row}

namespace Sim
inductive Stage (ρ : Row)
  | drawn | dropped | kept (e : Fin ρ.J) (I : Places ρ.m) (r : Vec 6 ℤ) | aimed (I : Places ρ.m) (input : Bytes) | flagged | done
/-- coin holds the value o and its challenge if b = 1. -/
structure Attempt (ρ : Row) where
  (base : Option ρ.Low) (keys : ρ.Keys) (k : ρ.Index) (coin : Option (Out × Challenge)) (stage : Stage ρ)
/-- The image of the piece and the vector t, the attempts, the values that were written, all inputs that were met, and the record for the win. -/
structure State (ρ : Row) where
  (key : Option (Vec 6 Fq × Vec 6 Fq)) (attempts : ℕ → Option (Attempt ρ)) (written : Bytes → Option Out) (met : List Bytes) (lost : Bool)
  (aimed flagged : List Bytes)
def State.stage (s : State ρ) (j : ℕ) (u : Attempt ρ) (g : Stage ρ) : State ρ :=
  { s with attempts := update s.attempts j (some { u with stage := g }) }
def box (c : Box.Call ρ) : Box.Player ρ c.Reply := call (R := Two (fun _ => Out) Box.Call.Reply) (Sum.inr c)
def hash (y : Bytes) : Box.Player ρ Out := call (Sum.inl y)
/-- H as the caller sees it. -/
def read (s : State ρ) (y : Bytes) : Box.Player ρ Out := (s.written y).elim (hash y) pure
-- img gives the image of the piece from the sum of the other images.
variable (A : Mat) (img : Vec 6 Fq → Vec 6 Fq)
def answer : (c : Core.Call ρ) → State ρ → Box.Player ρ (c.Reply × State ρ)
  | .hash y, s => (·, { s with met := y :: s.met }) <$> read s y
  | .deal rest, s => pure (if s.key.isSome then (none, s) else (some (img rest), { s with key := some (img rest, img rest + rest) }))
  | .books, s => (·, s) <$> box .books
  | .slot, s => (·, s) <$> box .slot
  | .close ℓ, s => (·, s) <$> box (.close ℓ)
  | .draw ℓ base, s => s.key.elim (pure (none, s)) fun key => do
    let b ← box .books
    if ¬ b.MayDraw ℓ then pure (none, s) else
    let keys ← sample (unif ρ.Keys)
    let coin ← if base.isSome ∧ (← sample (coin (1 / ρ.M))) then do
        let o ← sample (unif Out); pure (some (o, sampleInBall (← hash (take 48 o))))
      else pure none
    let k ← box (.draw ℓ ((coin.filter (ρ.passes ·.2)).map fun x => (x.2, scale x.2 key.1)))
    pure (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
      (some (low k, keys), { s with attempts := update s.attempts b.att (some ⟨base, keys, k, coin, .drawn⟩) }))
  | .refine j e, s => match s.attempts j with
    | some u@⟨some base, keys, k, _, .drawn⟩ => (places A (low k + base) keys e).elim (pure (false, s.stage j u .dropped))
      fun I => (fun r => (r.isSome, s.stage j u (r.elim .dropped (.kept e I)))) <$> box (.refine j I)
    | _ => pure (false, s)
  | .reveal j aim, s => pure <| match s.attempts j with
    | some u@⟨_, _, k, _, .drawn⟩ | some u@⟨_, _, k, _, .dropped⟩ => (some (k, none), s.stage j u .done)
    | some u@⟨_, _, k, coin, .kept e I r⟩ => (some (k, some (steps I r)),
      (aim.filter (·.mu.length = 64)).elim (s.stage j u .done) fun aim =>
        let y := aim.mu ++ w1Encode (highs A e I (k + aim.up) (steps I r + aim.fine))
        { s.stage j u (.aimed I y) with
          written := coin.elim s.written fun x => update s.written y (some x.1), met := y :: s.met, lost := s.lost || y ∈ s.met,
          aimed := aim.mu :: s.aimed })
    | _ => (none, s)
  | .flag j, s => pure <| match s.attempts j with
    | some u@⟨_, _, _, coin, .aimed I y⟩ => if ∃ x ∈ coin, ρ.admits I x.2 then
        (true, { s.stage j u .flagged with flagged := y :: s.flagged }) else (false, s.stage j u .done)
    | _ => (false, s)
  | .release j, s => match s.attempts j with
    | some u@⟨_, _, _, _, .flagged⟩ => (fun z => (z.map (·.1), if z.isSome then s.stage j u .done else s)) <$> box (.release j)
    | _ => pure (none, s)
/-- The caller beside the simulator, with its last state. -/
def serve (B : Core.Player ρ) : Box.Player ρ (Forgery × State ρ) :=
  B.serve (answer A img) ⟨none, fun _ => none, fun _ => none, [], false, [], []⟩
/-- The caller wins, on the image t of the piece, and the simulator is not lost. -/
def wins (w : Win) (a : Rho × Mat) (t : Vec 6 Fq) (B : Core.Player ρ) : Box.Player ρ Prop := do
  let (o, s) ← serve a.2 (fun _ => t) B
  s.key.elim (pure False) fun key => (¬ s.lost ∧ ·) <$> forged (read s) (.of a key.2) o (Core.New w s.aimed s.flagged)
end Sim

variable (D : Draws ρ)
/-- The source that knows the piece 2^-10 x. -/
def knows (ρ : Row) (x : Pair) : Source ρ := own ρ (real x) (fraction x)
/-- **To SelfTargetMSIS.** The solver draws a piece and samples of its own, makes the target the group's vector t, and reads μ, w₁ and z off the
forgery. -/
def toTarget (B : Core.Caller ρ) (a : Rho × Mat) (t : Vec 6 Fq) : P World.Target := do
  let x ← sample ρ.piece; let s ← sample D.samples
  Box.run true (knows ρ x) a.2 do
    let (o, s) ← Sim.serve a.2 (t - ·) (B (a, s))
    let r ← recompute (Sim.read s) (.of a t) o.1 o.2
    pure (r.1, r.2.1, o.2.z)
/-- **To ML-DSA-65's MLWE,** for stock pieces. Then υ and φ are 0, so all centres are 0, and the sample is the image of the piece. -/
def toStock (w : Win) (B : Core.Caller ρ) : World.rom.Distinguisher (Vec 6 Fq) := fun a t => do
  Box.run true (own ρ 0 0) a.2 (Sim.wins w a t (B (a, ← sample D.samples)))
/-- The variance that a piece keeps given the copy: 1/σ̂² = 1/σ² + Π. -/
def kept (σ pool : ℝ) : ℝ := (1 / σ ^ 2 + pool)⁻¹
/-- **To MLWE with a rounded secret,** for pieces on the grid. The sample has a hidden secret e', the fraction f and the vector b. The distinguisher
draws a piece of its own, makes the copy V of it and forgets it. It rounds f + σ̂² V to the grid 2^-10 ℤ at the variance 2^-18, which gives
2^-10 j. The piece is then e' + 2^-10 j, with the fraction of 2^-10 j and the image b + A ⌊2^-10 j⌋. It runs the caller once, and is a
formula in exact arithmetic: the mean of a program's chance over real normal vectors. -/
def toRounded (w : Win) (B : Core.Caller ρ) (A : Mat) (f : Centre) (b : Vec 6 Fq) : ℝ≥0∞ :=
  ∫⁻ ω, mean ρ.piece fun x => let V := noisy ρ (real x) ω.1
    mean (indep₂ (fun i => gauss 2 (1024 * (f.1 i + kept ρ.σ1 ρ.pool1 * V.1 i))) fun p => gauss 2 (1024 * (f.2 p + kept ρ.σ2 ρ.pool2 * V.2 p)))
      fun j => .ofReal (Pr do
        let a := (← sample (unif Rho), A)
        Box.run true (copy ρ V (fraction j) ω.2) A (Sim.wins w a (b + image A (whole j)) (B (a, ← sample D.samples))))
    ∂standard.prod (tapes ρ)
/-- The term for the key: ML-DSA-65's own instance, or the rounded secret at the variances σ̂² - 2^-18. -/
def keyTerm (w : Win) (B : Core.Caller ρ) : ℝ := if ρ.stock then |World.rom.mlwe65 (toStock D w B)| else
  mlweR √(kept ρ.σ1 ρ.pool1 - 1 / 2 ^ 18) √(kept ρ.σ2 ρ.pool2 - 1 / 2 ^ 18) (toRounded D w B)
end RimeCapped
