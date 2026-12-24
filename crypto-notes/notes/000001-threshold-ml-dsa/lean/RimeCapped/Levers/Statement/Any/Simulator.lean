import RimeCapped.Levers.Statement.Any.Box
import RimeCapped.Levers.Statement.Simulator
/-! # Any T of N: the simulator and the reductions

When a team of h holders is joined, the simulator arms it with chance (g/k)/M^h: it draws a value o of H with a fit challenge in at most 2^19 tries, and arms the joining
attempt with c'. When the team is aimed, it passes all inputs on to H and plants o as in Statement/Simulator. If the planted candidate ranks among the best k, it is the
pick and all coins are 1. Else the rank is uniform, and the coins are drawn given that not all are 1. It reads the shown key alone: the rests of the honest signers sum to the hidden piece plus a known vector d, and their answering
shares to its rounding plus a known vector. Once it is lost it draws no more attempts. The reductions draw all C(N, T - 1) pieces, the noises and N n_c samples,
run Off, the moves of candidates, the score and the row's
tests (the filters up to 2^19 + G times for an attempt), and on grid pieces invert matrices that split by polynomial. Only their calls of H are counted. -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest)
variable {G : Sharing}

namespace Sim
open Any.Core (Record)
open Levers.Sim (plant ranked)
/-- The armed value with its challenge, and, once the team is aimed, the coins of the members and the vector c' of the pick. -/
structure Toss (G : Sharing) where (arm : Option (Out × Challenge)) (coins : Party G → Bool) (c : Challenge)
structure State (G : Sharing) where
  (key : Option (Vec 6 Fq × Vec 6 Fq)) (log : Record G G.ρ.Index (Toss G)) (written : Bytes → Option Out) (met : List Bytes) (lost : Bool)
def box (c : Box.Call G) : Box.Player G c.Reply := call (R := Two (fun _ => Out) Box.Call.Reply) (Sum.inr c)
def hash (y : Bytes) : Box.Player G Out := call (Sum.inl y)
def read (s : State G) (y : Bytes) : Box.Player G Out := (s.written y).elim (hash y) pure
/-- One try for a value with a fit challenge. -/
def seek (G : Sharing) : Box.Player G (Option (Out × Challenge)) := do
  let o ← sample (unif Out); let c := sampleInBall (← hash (take 48 o))
  pure (if G.ρ.Fits c then some (o, c) else none)
/-- The coins of the honest signers, given that not all are 1. -/
def short (S : Signers G) : PMF (Party G → Bool) := given (each _ fun _ => coin (1 / G.ρ.M)) fun b => ¬ ∀ l ∈ S.honest, b l
-- shown is the shown key, and img gives the image of the hidden piece from the sum of the other images.
variable (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq)
/-- What the joining holder i arms: the vector c, c t, the shift -(1 - υ) c d, and the attempts of the other honest signers. -/
def arm (t : Vec 6 Fq) (i : Party G) (x : Join G) (c : Challenge) : Box.Arm G :=
  let l := (x.S.honest.erase i).toList
  ⟨c, scale c t, -G.ρ.shift c (∑ l ∈ x.S.honest, shown.rest l x.S), l.length, fun n => (l[n], x.num l[n])⟩
def answer : (c : Core.Call G) → State G → Box.Player G (c.Reply × State G)
  | .hash y, s => (·, { s with met := y :: s.met }) <$> read s y
  | .deal rest, s => pure (if s.key.isSome then (none, s) else (some (img rest), { s with key := some (img rest, img rest + rest) }))
  | .books i, s => (·, s) <$> box (.books i)
  | .slot i, s => (·, s) <$> box (.slot i)
  | .close i ℓ, s => (·, s) <$> box (.close i ℓ)
  | .draw i ℓ join, s => s.key.elim (pure (none, s)) fun key => do
    let b ← box (.books i); let n := (i, b.att)
    if s.lost ∨ ¬ (b.MayDraw ℓ ∧ ∀ x ∈ join, s.log.MayJoin n x) then pure (none, s) else
    let keys ← sample (unif G.ρ.Keys)
    let o ← join.elim (pure none) fun x => do
      if ← sample (coin (G.ρ.g / G.ρ.k / G.ρ.M ^ #x.S.honest)) then firstSome (seek G) (2 ^ 19) else pure none
    let k ← box (.draw i ℓ (do pure (arm shown key.1 i (← join) ((← o).2 - G.ρ.fixed))))
    pure (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
      (some (low k, keys), { s with log := s.log.drawn n ℓ join (low k) keys k ⟨o, fun _ => false, 0⟩ }))
  | .refine n how, s => ((s.log.attempts n).filter (·.stage = .drawn)).elim (pure (false, s)) fun u =>
    (s.log.choose u how).elim (pure (false, s)) fun x => do
      let r ← x.elim (pure none) fun (e, I) => Option.map (Any.Core.Kept.mk e I) <$> box (.refine n I)
      pure (r.isSome, { s with log := s.log.put n { u with stage := if r.isSome then .kept else .dropped, kept := r } })
  | .reveal n aim, s => ((s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).elim (pure (none, s)) fun u => do
    let ν ← sample (unif (Fin G.ρ.k))
    u.kept.elim (pure (some (u.val, none, ν), { s with log := s.log.put n { u with stage := .done } })) fun v =>
      let s' := { s with log := s.log.put n { u with stage := .shown } }; let shown ν := some (u.val, some (steps v.I v.r), ν)
      (s.log.aims n u aim).elim (pure (shown ν, s')) fun (m, t, x, e) =>
        let a := position (t.offsets e (beta t.x)) v.I (u.val + x.up) (steps v.I v.r + x.fine); let y (j : Fin G.ρ.G) := x.mu ++ w1Encode (candidate v.I a j)
        if ∃ j, y j ∈ s.met then pure (shown ν, { s' with lost := true }) else do
        let cs ← challenges hash x.mu v.I a
        let p := plant t.val.arm cs (← sample (unif (Fin G.ρ.g)))
        let cs := p.elim cs fun p => update cs p.1 p.2.2
        let hit := p.bind fun p => ranked cs (x.rate v.I a cs) p.1
        let coins ← if hit.isSome then pure fun _ => true else sample (short t.S)
        pure (shown (hit.getD ν), { s' with
          log := { s'.log with
            teams := (picked x.rate x.mu v.I a cs (hit.getD ν)).elim s'.log.teams fun z =>
              update s'.log.teams m (some { t with aim := some (v.I, z.1), val := ⟨t.val.arm, coins, z.2⟩ })
            aimed := x.mu :: s'.log.aimed }
          written := p.elim s.written fun p => update s.written (y p.1) (some p.2.1), met := List.ofFn y ++ s.met })
  | .flag n, s => pure <| (s.log.member n .shown).elim (false, s) fun (u, t, (I, input), _) =>
    let b := decide (G.ρ.admits I t.val.c ∧ t.val.coins n.1); (b, { s with log := s.log.flag n u t input b })
  | .respond n, s => (s.log.member n .flagged).elim (pure (none, s)) fun (u, t, _) => do
    let z ← box (.respond n t.val.c)
    pure (z.map (·.map fun z => z.1 + ∑ l ∈ t.S.honest, scale t.val.c (shown.answering l t.S)),
      if z.isSome then { s with log := s.log.put n { u with stage := .answered } } else s)
def serve (B : Core.Player G) : Box.Player G (Forgery × State G) := B.serve (answer shown img) ⟨none, .empty, fun _ => none, [], false⟩
def wins (w : Win) (a : Rho × Mat) (shown : Key G) (t : Vec 6 Fq) (B : Core.Player G) : Box.Player G Prop := do
  let (o, s) ← serve shown (fun _ => t) B
  s.key.elim (pure False) fun key => (¬ s.lost ∧ ·) <$> forged (read s) (.of a key.2) o (RimeCapped.Core.New w s.log.aimed s.log.flagged)
end Sim

variable (D : Draws G)
/-- The exact laws of a piece and of the noise of a group of k parties. -/
def exactPiece (G : Sharing) : PMF Pair :=
  if G.stock then ((1024 : ℤ) • ·) <$> Stock.key else gauss₂ (1024 * √G.γ * G.σ1) (1024 * √G.γ * G.σ2)
def exactNoise (G : Sharing) (k : ℕ) : PMF Pair := gauss₂ (1024 * √(G.v k) * G.σ1) (1024 * √(G.v k) * G.σ2)
/-- The key with exact draws for the hidden piece and for the noises of groups of holders (Game 6 of proofs/rime-capped-any.md). -/
def Draws.mixed : PMF (Key G) := keys (fun U => if U = G.C then exactPiece G else sure D.piece)
  fun X => if Disjoint G.C.1 X.1 then exactNoise G #X.1 else sure (D.noise #X.1)
/-- The fraction φ = x - ⌊x⌉, and the source that knows the piece. -/
def near (x : Pair) : Centre := real x - cast (nearest x)
def knows (G : Sharing) (x : Pair) : Source G := own G (real x) (near x)
/-- **To SelfTargetMSIS.** -/
def toTarget (B : Core.Caller G) (a : Rho × Mat) (t : Vec 6 Fq) : P World.Target := do
  let key ← sample D.mixed; let s ← sample D.checks
  Box.run true (knows G (key.piece G.C)) a.2 do
    let (o, s) ← Sim.serve key.shown (t - ·) (B (a, key.shown, s))
    let r ← recompute (Sim.read s) (.of a t) o.1 o.2
    pure (r.1, r.2.1, o.2.z)
/-- **To ML-DSA-65's MLWE,** for stock pieces, which have no groups. -/
def toStock (w : Win) (B : Core.Caller G) : World.rom.Distinguisher (Vec 6 Fq) := fun a t => do
  let key ← sample D.mixed
  Box.run true (own G 0 0) a.2 (Sim.wins w a key.shown t (B (a, key.shown, ← sample D.checks)))
/-- The groups of holders, whose estimates hold the hidden piece. -/
def inner (G : Sharing) : Finset (Group G) := {X | Disjoint G.C.1 X.1}
/-- In a part of width σ and budget Π: the variance of the hidden piece given the estimates and the copy, and the width at which f plus its centre is rounded, in
steps of the grid. This variance is at least σ̂², for 1/σ̂² = 1/σ² + g Π. -/
def posterior (G : Sharing) (σ pool : ℝ) : ℝ := ((1 / G.γ + ∑ X ∈ inner G, 1 / G.v #X.1) / σ ^ 2 + holders G * pool)⁻¹
def spread (G : Sharing) (σ pool : ℝ) : ℝ := √(4 + 2 ^ 20 * (posterior G σ pool - kept σ (holders G * pool)))
/-- The estimates of groups of holders less the known pieces, each weighed by 1/v. -/
def Key.evidence (k : Key G) : Centre := ∑ X ∈ inner G, (1 / G.v #X.1) • real (k.estimate X - (Key.of k.shown.piece 0).estimate X)
/-- **To MLWE with a rounded secret,** for pieces on the grid. It draws a key of its own, keeps the shown part and the copy V, and forgets the hidden piece. -/
def toRounded (w : Win) (B : Core.Caller G) (A : Mat) (f : Centre) (b : Vec 6 Fq) : ℝ≥0∞ :=
  ∫⁻ ω, mean D.mixed fun key => let V := noisy (pooled G) (real (key.piece G.C)) ω.1; let y := key.evidence
    mean (indep₂ (fun i => gauss (spread G G.σ1 G.ρ.pool1) (1024 * (f.1 i + posterior G G.σ1 G.ρ.pool1 * (y.1 i / G.σ1 ^ 2 + V.1 i))))
      fun p => gauss (spread G G.σ2 G.ρ.pool2) (1024 * (f.2 p + posterior G G.σ2 G.ρ.pool2 * (y.2 p / G.σ2 ^ 2 + V.2 p))))
      fun j => .ofReal (Pr do
        let a := (← sample (unif Rho), A)
        Box.run true (copy G V (near j) ω.2) A (Sim.wins w a key.shown (b + image A (nearest j)) (B (a, key.shown, ← sample D.checks))))
    ∂standard.prod (tapes G)
def keyTerm (w : Win) (B : Core.Caller G) : ℝ := if G.stock then |World.rom.mlwe65 (toStock D w B)| else
  mlweR √(kept G.σ1 (holders G * G.ρ.pool1) - 1 / 2 ^ 18) √(kept G.σ2 (holders G * G.ρ.pool2) - 1 / 2 ^ 18) (toRounded D w B)
end RimeCapped.Levers.Any
