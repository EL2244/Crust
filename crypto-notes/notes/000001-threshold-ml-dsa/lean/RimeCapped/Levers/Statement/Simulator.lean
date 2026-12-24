import RimeCapped.Levers.Statement.Box
import RimeCapped.Levers.Statement.Core
import RimeCapped.Statement.Simulator
/-! # The simulator that arms and plants, and the three reductions

When an attempt is drawn, the simulator *arms* it with chance (g/k)/M: it draws a value o of H with a fit challenge c, in at most 2^19 tries, and arms the box
with c' = c - c°. If all tries fail, the attempt is not armed. At Reveal it passes the inputs of all candidates on to H. If g values are fit and the attempt is armed,
it *plants* o in place of a fit value with a uniform number i below g. If this candidate then ranks among the best k, the rank u is its rank and the coin is 1. Else u is
uniform and the coin is 0. The simulator is *lost* if the input of a candidate was met before, or if the box stops. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
variable {ρ : Row}

namespace Sim
/-- An aimed attempt keeps the set, the input and the vector c' of its pick, and the coin. -/
inductive Stage (ρ : Row)
  | drawn | dropped | kept (o : Vec 6 Fq) (I : ρ.Places) (r : Vec 6 ℤ) | aimed (I : ρ.Places) (input : Bytes) (c : Challenge) (coin : Bool) | flagged | done
/-- arm holds the value o and its challenge c. -/
structure Attempt (ρ : Row) where
  (base : Option (Core.Base ρ)) (keys : ρ.Keys) (k : ρ.Index) (arm : Option (Out × Challenge)) (stage : Stage ρ)
structure State (ρ : Row) where
  (key : Option (Vec 6 Fq × Vec 6 Fq)) (attempts : ℕ → Option (Attempt ρ)) (written : Bytes → Option Out) (met : List Bytes) (lost : Bool)
  (aimed flagged : List Bytes)
def State.stage (s : State ρ) (j : ℕ) (u : Attempt ρ) (g : Stage ρ) : State ρ :=
  { s with attempts := update s.attempts j (some { u with stage := g }) }
def box (c : Box.Call ρ) : Box.Player ρ c.Reply := call (R := Two (fun _ => Out) Box.Call.Reply) (Sum.inr c)
def hash (y : Bytes) : Box.Player ρ Out := call (Sum.inl y)
def read (s : State ρ) (y : Bytes) : Box.Player ρ Out := (s.written y).elim (hash y) pure
/-- One try for a value with a fit challenge. -/
def seek (ρ : Row) : Box.Player ρ (Option (Out × Challenge)) := do
  let o ← sample (unif Out); let c := sampleInBall (← hash (take 48 o))
  pure (if ρ.Fits c then some (o, c) else none)
/-- The candidate that gets the armed value, with this value. -/
def plant (arm : Option (Out × Challenge)) (cs : Fin ρ.G → Challenge) (i : Fin ρ.g) : Option (Fin ρ.G × Out × Challenge) := do
  pure (← among cs (earlier cs) i, ← arm)
/-- The rank of the candidate n, if it is among the best k. -/
def ranked (cs : Fin ρ.G → Challenge) (s : Fin ρ.G → ℕ) (n : Fin ρ.G) : Option (Fin ρ.k) := (List.finRange ρ.k).find? fun u => pick cs s u = some n
variable (img : Vec 6 Fq → Vec 6 Fq)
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
    let arm ← if base.isSome ∧ (← sample (coin (ρ.g / ρ.k / ρ.M))) then firstSome (seek ρ) (2 ^ 19) else pure none
    let k ← box (.draw ℓ (arm.map fun x => (x.2 - ρ.fixed, scale (x.2 - ρ.fixed) key.1)))
    pure (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
      (some (low k, keys), { s with attempts := update s.attempts b.att (some ⟨base, keys, k, arm, .drawn⟩) }))
  | .refine j e, s => match s.attempts j with
    | some u@⟨some base, keys, k, _, .drawn⟩ => (offer base.offsets (low k + base.low) keys e).elim (pure (false, s.stage j u .dropped))
      fun v => (fun r => (r.isSome, s.stage j u (r.elim .dropped (.kept v.1 v.2)))) <$> box (.refine j v.2)
    | _ => pure (false, s)
  | .reveal j aim, s => match s.attempts j with
    | some u@⟨_, _, k, _, .drawn⟩ | some u@⟨_, _, k, _, .dropped⟩ => (fun n => (some (k, none, n), s.stage j u .done)) <$> sample (unif _)
    | some u@⟨_, _, k, arm, .kept o I r⟩ => do
      let n ← sample (unif (Fin ρ.k))
      (aim.filter (·.mu.length = 64)).elim (pure (some (k, some (steps I r), n), s.stage j u .done)) fun aim =>
        let a := position o I (k + aim.up) (steps I r + aim.fine); let y (m : Fin ρ.G) := aim.mu ++ w1Encode (candidate I a m)
        if ∃ m, y m ∈ s.met then pure (some (k, some (steps I r), n), { s.stage j u .done with lost := true }) else do
        let cs ← challenges hash aim.mu I a
        let p := plant arm cs (← sample (unif (Fin ρ.g)))
        let cs := p.elim cs fun p => update cs p.1 p.2.2
        let hit := p.bind fun p => ranked cs (aim.rate I a cs) p.1
        pure (some (k, some (steps I r), hit.getD n),
          { s.stage j u ((picked aim.rate aim.mu I a cs (hit.getD n)).elim .done fun v => .aimed I v.1 v.2 hit.isSome) with
            written := p.elim s.written fun p => update s.written (y p.1) (some p.2.1), met := List.ofFn y ++ s.met, aimed := aim.mu :: s.aimed })
    | _ => pure (none, s)
  | .flag j, s => pure <| match s.attempts j with
    | some u@⟨_, _, _, _, .aimed I y c coin⟩ => if coin ∧ ρ.admits I c then
        (true, { s.stage j u .flagged with flagged := y :: s.flagged }) else (false, s.stage j u .done)
    | _ => (false, s)
  | .release j, s => match s.attempts j with
    | some u@⟨_, _, _, _, .flagged⟩ => (fun z => (z.map (·.1), if z.isSome then s.stage j u .done else s)) <$> box (.release j)
    | _ => pure (none, s)
def serve (B : Core.Player ρ) : Box.Player ρ (Forgery × State ρ) :=
  B.serve (answer img) ⟨none, fun _ => none, fun _ => none, [], false, [], []⟩
/-- The caller wins, on the image t of the piece, and the simulator is not lost. -/
def wins (w : Win) (a : Rho × Mat) (t : Vec 6 Fq) (B : Core.Player ρ) : Box.Player ρ Prop := do
  let (o, s) ← serve (fun _ => t) B
  s.key.elim (pure False) fun key => (¬ s.lost ∧ ·) <$> forged (read s) (.of a key.2) o (RimeCapped.Core.New w s.aimed s.flagged)
end Sim

variable (D : Draws ρ)
def knows (ρ : Row) (x : Pair) : Source ρ := own ρ (real x) (fraction x)
/-- **To SelfTargetMSIS.** -/
def toTarget (B : Core.Caller ρ) (a : Rho × Mat) (t : Vec 6 Fq) : P World.Target := do
  let x ← sample ρ.piece; let s ← sample D.samples
  Box.run true (knows ρ x) a.2 do
    let (o, s) ← Sim.serve (t - ·) (B (a, s))
    let r ← recompute (Sim.read s) (.of a t) o.1 o.2
    pure (r.1, r.2.1, o.2.z)
/-- **To ML-DSA-65's MLWE,** for stock pieces. -/
def toStock (w : Win) (B : Core.Caller ρ) : World.rom.Distinguisher (Vec 6 Fq) := fun a t => do
  Box.run true (own ρ 0 0) a.2 (Sim.wins w a t (B (a, ← sample D.samples)))
/-- **To MLWE with a rounded secret,** for pieces on the grid. It is a formula in exact arithmetic, as without levers. -/
def toRounded (w : Win) (B : Core.Caller ρ) (A : Mat) (f : Centre) (b : Vec 6 Fq) : ℝ≥0∞ :=
  ∫⁻ ω, mean ρ.piece fun x => let V := noisy ρ (real x) ω.1
    mean (indep₂ (fun i => gauss 2 (1024 * (f.1 i + kept ρ.σ1 ρ.pool1 * V.1 i))) fun p => gauss 2 (1024 * (f.2 p + kept ρ.σ2 ρ.pool2 * V.2 p)))
      fun j => .ofReal (Pr do
        let a := (← sample (unif Rho), A)
        Box.run true (copy ρ V (fraction j) ω.2) A (Sim.wins w a (b + image A (whole j)) (B (a, ← sample D.samples))))
    ∂standard.prod (tapes ρ)
/-- The term for the key: ML-DSA-65's own instance, or the rounded secret at the variances σ̂² - 2^-18. The levers do not move it. -/
def keyTerm (w : Win) (B : Core.Caller ρ) : ℝ := if ρ.stock then |World.rom.mlwe65 (toStock D w B)| else
  mlweR √(kept ρ.σ1 ρ.pool1 - 1 / 2 ^ 18) √(kept ρ.σ2 ρ.pool2 - 1 / 2 ^ 18) (toRounded D w B)
end RimeCapped.Levers
