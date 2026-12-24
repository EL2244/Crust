import Ml87.Glaze.SmallPool.Statement.Program
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: the session

The session of `Joined/Statement/Engine`, where each task also names a family and a shape. All that the head of that file calls ideal, or more than the protocol gives, holds here as well. From `rules` to
`total` the definitions are those of that file, word for word, on the layout of this one (`forward` is `Net.carry`, and `truth` reads the replies through `Pool.held`). All other names are those of that file.

*The shape* stands in the number of the task, above the name. The network picks family and shape at each start, among all that pass the tests of Table A of
proofs/glaze-small-pool.md, where a party derives the shape.
A name serves one task, so it serves one layout, where that file hashes the shape into the name of the task and the task into sid. One key, one reference string
and one escrow matrix for each party serve both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Layout Task Setup Account Secrets Crs World Outputs Face Got prior honest)
open MoulinUnaided.Engine (Rest Consistent honestPart)

section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)}
/-- Byte `i` above the name: the family (0 for kinds), and then the seven bytes of the shape. -/
def byte (t : Task (setup Γ C)) (i : ℕ) : ℕ := match t.kind with | .batch _ _ n _ => n / 2 ^ 24 / 256 ^ (64 + i) % 256 | _ => 0
def shapeOf (t : Task (setup Γ C)) : Shape := ⟨byte t 1 = 1, byte t 2 = 1, byte t 3 = 1, byte t 4 = 1, byte t 5, byte t 6, byte t 7⟩
def pool (t : Task (setup Γ C)) : Pool (order t).quartets := if byte t 0 = 0 then byKinds (request (order t)) else onSquares (request (order t)) (shapeOf t)
/-- A task is served if its set has the size of its row and its layout passes the tests of its family. -/
def Served (t : Task (setup Γ C)) : Prop := #t.old = (order t).line.T' ∧
  if byte t 0 = 0 then (request (order t)).Accepted else (∀ i ∈ Icc 1 4, byte t i ≤ 1) ∧ (shapeOf t).Accepted (request (order t))
def layout (t : Task (setup Γ C)) : Layout (setup Γ C) := (pool t).layout (Served t) _
def rules (r : ℕ) : Moulin.Engine.Rules (setup Γ C) := ⟨r, layout⟩
/-- The replies that a run has taken past the rounds for the coins. -/
def past (d : Moulin.Engine.Digest (setup Γ C)) : ℤ := d.2.length - (3 + (pool d.1).R)
/-- How a call of the network reaches the engine's game. A reply at List, Toss or Link is refused, and a new seat is announced. -/
def forward (s : Crs (setup Γ C)) : (x : Net Γ C) → Desk Γ C → Carried Γ C (x.Reply × Desk Γ C) :=
  let act (x : Act (setup Γ C)) : Carried Γ C x.Reply := call (R := Two Act.Reply fun _ => Unit) (.inl x)
  fun
  | .crs, z => pure (some s, z)
  | .start j S n, z => (·, z) <$> act (.start j ⟨.batch S 0 n 4⟩)
  | .coin e d, z => (·, z) <$> act (.coin e d)
  | .pass c, z => (·, z) <$> act (.pass c)
  | .reply c x held, z => do
    (← act .look)[c]?.elim (pure (none, z)) fun a => if past a.2.1 ∈ Set.Icc 0 2 then pure (none, z) else
      (fun y => (y, if y.isSome ∧ past a.2.1 = -1 then { z with ready := insert c z.ready } else z)) <$> act (.reply c x held)
  | .seat id c, z => do
    (← act .look)[c]?.elim (pure (false, z)) fun a => if c ∈ z.ready ∧ z.seat (id, a.1) = none ∧ (∀ t ∈ z.task id, t = a.2.1.1) ∧ Served a.2.1.1 then
      (fun _ => (true, ⟨z.ready.erase c, update z.task id a.2.1.1, update z.seat (id, a.1) c⟩)) <$> call (R := Two Act.Reply fun _ => Unit) (.inr (id, a.1, c, a.2.1.1))
    else pure (false, z)
/-- One move of the real game. -/
def play (r : ℕ) (s : Crs (setup Γ C)) (x : Act (setup Γ C)) (z : Played (setup Γ C)) : PMF (x.Reply × Played (setup Γ C)) :=
  (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => pure (some (), u ++ [e]))
    ((x.on (F := bare _) ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (Moulin.Engine.real (rules r) s) y w)) z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)
variable (Γ C) in
/-- **The engine as a session**, with at most `r` runs of single parties and the corrupt parties `C`, whose calls it refuses. A member passes if a session passed on its own view. -/
abbrev engine (r : ℕ) : Session Γ where
  State := Crs (setup Γ C) × Desk Γ C × Spoken Γ × Played (setup Γ C)
  Net := Net Γ C
  Reply := Net.Reply
  start := (fixed (fun _ => ()) (Moulin.Engine.draws Moulin.Engine.crs : Closed _)).map (·, {}, fun _ => none, ⟨[], [], [], []⟩, [])
  late := false
  net _ x z := (lawWith (fun | .inl y, u => play r z.1 y u | .inr _, u => pure ((), u)) (forward z.1 x z.2.1) z.2.2.2).map fun y => (y.1.1, z.1, y.1.2, z.2.2.1, y.2)
  own _ i x z := if i ∈ C then pure (x.refuse, z) else
    let say (id : Sid) (n : ℕ) : PMF (Unit × _) := (do pure (← z.2.1.seat (id, i), ← z.2.2.1 (id, i)) : Option _).elim (pure ((), z)) fun (c, l) =>
      if l.length = n then (play r z.1 (feed c x) z.2.2.2).map fun y => ((), z.1, z.2.1, update z.2.2.1 (id, i) (some (l ++ [x])), y.2) else pure ((), z)
    match x with
    | .take id S B => pure ((do pure (← z.2.1.task id, ← z.2.2.2.1.runs[← z.2.1.seat (id, i)]?) : Option _).elim (none, z) fun (t, a) =>
        if t.old = S ∧ order t = B ∧ z.2.2.1 (id, i) = none then (some (shares a), z.1, z.2.1, update z.2.2.1 (id, i) (some []), z.2.2.2) else (none, z))
    | .seal id _ => say id 0 | .open id .. => say id 1 | .vouch id _ => say id 2
    | .passed id => pure (do
        let l ← z.2.2.1 (id, i); let e ← z.2.2.2.2.find? fun e => ∃ v, l[2]? = some (.vouch id v) ∧ e.told = code (id, v); pure (quartetAt (e.shares i)), z)

variable {τ : Testing}
variable (r : ℕ)
/-- Answers the calls of the network to the engine with shares kept back, by moves of the engine's game and calls of the late session. A seat makes the session and admits the member. A member's calls
are fed to its run when the network asks. -/
def couple (s : Crs (setup Γ C)) : (x : (deferred (engine Γ C r)).Net) → Coupled Γ C → Prog _ (Both Γ C) ((deferred (engine Γ C r)).Reply x × Coupled Γ C)
  | .inl x, z => (fun y => (y.1, y.2, z.2)) <$> (forward s x z.1).via fun
    | .inl y => call (R := Both Γ C) (.inl (.inl y))
    | .inr y => do
      (honest y.2.2.2.old).head?.elim (pure ()) fun i₀ => call (R := Both Γ C) (.inr (.make y.1 y.2.2.2.old (order y.2.2.2) i₀))
      call (R := Both Γ C) (.inr (.admit y.1 {y.2.1})); call (R := Both Γ C) (.inl (.inr y))
  | .inr y, z => do
    let seen : Option (Late Γ) ← call (R := Both Γ C) (.inr (.look y.1))
    (do pure (← seen, ← z.1.seat y) : Option _).elim (pure (none, z)) fun (p, c) => do
      let l := spoken p y.1 y.2
      let kept ← (l.drop (z.2 y).1).foldlM (fun kept x => do
        let m : Moulin.Engine.Seen _ ← call (R := Both Γ C) (.inl (.inl (feed c x)))
        pure (if x matches .open .. then m.map (linksIn ·.1.vals p.order.quartets) else kept)) (z.2 y).2
      pure (kept, z.1, update z.2 y (l.length, kept))
variable {r} {n : Numbers}
/-- The adversary in the engine's theorem. -/
def coupled (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))) (x : (rest C τ n).I × Crs (setup Γ C)) :
    Prog (Moulin.Engine.Move (rest C τ n).face) Moulin.Engine.Move.Reply (Forgery (types Γ)) :=
  let move (y : Move (scheme₂ Γ τ (late Γ))) : Prog (Moulin.Engine.Move (rest C τ n).face) Moulin.Engine.Move.Reply y.Reply :=
    (·.getD (match y with | .oracle z => ((rest C τ n).ν z).support_nonempty.some | .step .. | .ideal .. | .corrupt _ => none)) <$>
      call (R := Moulin.Engine.Move.Reply) (Moulin.Engine.Move.base (F := (rest C τ n).face) (.inl y))
  Prod.fst <$> (B x.1).serve (relaying C move (fun y z => (couple r x.2 y z).via fun
    | .inl (.inl y) => y.on () | .inl (.inr _) => pure () | .inr y => (·.getD y.refuse) <$> move (.ideal none (.inl y))) fun _ y z => (y.refuse, z)) ({}, fun _ => (0, none))
/-- The values of the outputs on the secrets that the simulator reads for the run `a` of the first honest member. -/
def truth (r : ℕ) (s : Crs (setup Γ C)) (a : Moulin.Engine.Run (setup Γ C)) : ℕ → Quartet :=
  let P := pool a.dg.1; let D := Moulin.Engine.scene (rules r) s a.dg.1; let l := a.dg.2.reverse
  let val := D.values (Sum.elim (fun y => Moulin.Engine.cell (D.phase a.x y.1) y.2) 0) (a.parts (rules r) s)
  quartetAt ((P.held (l[2]?.elim 0 (·.body.cells)) (((l.drop 3).map (·.body.vals)).take P.R)).map fun f => f.on val + f.2)
/-- The engine's simulator below `couple`. At each seat it names the values less the shares of the honest members, and its final call finishes the late session. -/
def watching (r : ℕ) (s : Crs (setup Γ C)) (π : Moulin.Engine.Trapdoor (setup Γ C)) :
    (x : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ) → Watched Γ C → Prog (Late.Net Γ) Late.Net.Reply (Both Γ C x × Watched Γ C)
  | .inl (.inl x), z => (fun y => (y.1, y.2, z.2)) <$>
    ((x.on (F := boxed _) ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (Moulin.Engine.hybrid (rules r) s π r) y w)) z.1).via fun
      | .base (.final a u out) => if Consistent layout [] a u out then
          (decode (Γ := Γ) out.told).elim (pure (some ())) fun y => some <$> call (R := Late.Net.Reply) (.finish y.1 (named a u out)) else pure none
      | .base (.toss ..) => pure none | .draw exact l => sample (l.pmf exact) | .enter .. => pure none
  | .inl (.inr (id, i, c, t)), z => do
    let u := update z.2 (id, i) (z.1.runs[c]?.elim 0 fun a => (shares a, truth r s a))
    call (R := Late.Net.Reply) (.name id ((honest t.old).head?.elim 0 (fun i₀ => (u (id, i₀)).2) - ∑ l ∈ t.old \ C, (u (id, l)).1))
    pure ((), z.1, u)
  | .inr x, z => (·, z) <$> call x
variable (C r) in
/-- The relay from the engine to the late session. It plants the trapdoors and runs the simulator. -/
def simulating : Relay (deferred (engine Γ C r)) where
  State := (Crs (setup Γ C) × Moulin.Engine.Trapdoor (setup Γ C)) × Coupled Γ C × Watched Γ C
  start := (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter .., u => pure (none, u))
    (ofCoins (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor) : Moulin.Engine.Mid (bare _) _)) ()).map fun y =>
      ((y.1.1.withTrapdoor y.1.2, y.1.2), ({}, fun _ => (0, none)), ⟨[], [], [], []⟩, 0)
  net x z := (fun y => (y.1.1, z.1, y.1.2, y.2)) <$> (couple r z.1.1 x z.2.1).serve (watching r z.1.1 z.1.2) z.2.2
  own _ x z := (x.refuse, z)
variable (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ)))
/-- The adversary beside the late session. -/
def reduce : Adversary (scheme₂ Γ τ (late Γ)) (Forgery (types Γ)) := (simulating C r).run C (defer A)
variable (n) in
/-- The bound, if `x` bounds the chance over the late session. -/
def total (x : ℝ) : ℝ := let K := (draw C τ n).after layout; let B := coupled (n := n) (defer A)
  K.trapdoorTerms (rules r) B + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (K.hidingTerms (rules r) B + x)
end

/-! ## The claims -/
/-- **By kinds nothing changes.** The pool by kinds has the layout and program of the joined form. -/
def Kinds : Prop := ∀ (r : Request) ok G, (byKinds r).layout ok G = r.layout ok G
/-- **Lemma S2, as the engine's bound reads it.** The layout of each task meets all that this bound asks. -/
def Fits : Prop := ∀ [Cap] Γ C (t : Task (setup Γ C)), t.Ok → (layout t).Fits t
/-- **Lemma S3 (b), with Lemma S1.** On a consistent account the redraw gives the honest members shares with the law that the late session deals, which draws independent coins of the row and solves each link for its mask. It holds for all rows. -/
def Gives : Prop := ∀ [Cap] Γ C (a : Account (setup Γ C)) u out v, Consistent layout [] a u out → Matches a out v →
  (given prior (a.Agrees u)).map (fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) = dealt a u out v
/-- **Lemma A6 for both families.** -/
def ToSession : Prop := ∀ Γ τ C r (n : Numbers) (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))), Γ.OnLines → #C < Γ.ρ.T →
  advantage₂ n C A ≤ total n A (advantage₂ n C (reduce A)) ∧ (Counted₂ n A → Counted₂ n.delayed (reduce A))
def Ordered : Prop := ∀ Γ C r, (engine Γ C r).OneOrder

end Glaze.Game.Joined.OnEngine.Squares
