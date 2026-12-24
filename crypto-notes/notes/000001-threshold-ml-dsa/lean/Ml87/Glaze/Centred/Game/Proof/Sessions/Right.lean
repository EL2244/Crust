import Ml87.Glaze.Centred.Game.Proof.Sessions.Left
import Ml87.Glaze.JointTest.Proof.Store
import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Right` at the constants of ML-DSA-87.
/-! # Sessions: the simulator over hidden cells -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)

abbrev Latent (Γ : Setting) := Entry × Twist Γ.R × ℤ × Measure (Vec 257)
/-- The state of the game on attempts, with the steered messages. -/
abbrev Core := ((ℕ → Option (Γ.test U Z).Slot) × ℕ) × List Bytes
/-- What the middle layer asks: a call on attempt `n` of a pool at place `a` of the core, and work on hidden cells. -/
inductive Low
  | hash (x : Bytes) | core (id : B32) (n a : ℕ) (x : (Γ.test U Z).Act)
  | list (id : B32) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ)
  | grow (id : B32) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ) (w : Twist Γ.R)
  | arm (x : Place Γ) | seed (x : Place Γ) | deal (id : B32) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ)
  | hide (id : B32) (n a : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ)
variable {U Z} in
abbrev Low.Ans : Low U Z → Type
  | hash _ => Out | core _ _ _ x => x.Reply | list .. | grow .. | arm _ => Unit | seed _ => B32 | deal .. => Party Γ.ρ → Score
  | hide .. => Score
abbrev OnLow := Prog (Low U Z) Low.Ans
variable {U Z} in
def low (x : Low U Z) : OnLow U Z x.Ans := call x

/-! ## The middle layer: `pretend` with hooks -/
def midCheck (s : Sim Γ) (caller : Option (Party Γ.ρ)) (x : Ask Γ) : OnLow U Z (x.Ans × Sim Γ) :=
  (poolFor s.pools x).elim (pure (x.refuse, s)) fun p => (fun r => (r.1, { s with pools := update s.pools x.pool (some r.2) })) <$>
    (p.serve (sample (Common.unif _)) (fun p n => do
      if h : #p.set = (Γ.row p.order.row).T' ∧ Γ.Δ.listed p.set p.order.row then low (.core x.pool n (s.place x.pool n) (.start ⟨p.set, p.order, h, j⟩))
      let ω ← low (.core x.pool n (s.place x.pool n) (.toss fun l => if l ∈ U.1 then (p.entries l).bind (· n) else none))
      ω.elim (sample (tossed Γ.ρ Γ.R)) pure)
      (fun p => match x with
        | .share id n | .prove id n .. => low (.deal id n p.set p.order)
        | _ => sample (Common.unif _)) caller x)
def both (i : Party Γ.ρ) : (x : Ask Γ ⊕ Low U Z) → Sim Γ → OnLow U Z (Two Ask.Ans Low.Ans x × Sim Γ)
  | .inl x, s => midCheck U Z j s (some i) x
  | .inr x, s => (·, s) <$> low x
def midOpening (i : Party Γ.ρ) (id : B32) (b : ℕ) (p : Pool Γ) (sd : B32) (padded : Block Γ (Pad 11))
    (last : Option (View Γ × (Party Γ.ρ → B32))) (s : Sim Γ) (n : Fin p.order.K) : OnLow U Z (Sim Γ) := do
  let some ω := p.twists (p.order.number b n) | pure s
  let (w, s) ← last.elim ((·, s) <$> low (.core id (p.order.number b n) (s.place id (p.order.number b n)) (.draw i (ω i)))) fun (v, seeds) => do
    let (pads, s) ← (forMembers (M := Prog (Ora Γ) Ora.Ans) (p.set.erase i) 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve
      Sim.ora s
    (·, s) <$> low (.core id (p.order.number b n) (s.place id (p.order.number b n))
      (.last i (ω i) v.msg (v.sums n - ∑ l ∈ p.set.erase i, trim p.order.rules.ten (pads l) - trim p.order.rules.ten (padded n))))
  pure { s with table := update s.table (.cellPad id i b sd n) (some (padded n - cellsAt p.order.rules.ten (w.getD 0))) }
def midOp (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (x : Op Γ) → Sim Γ → OnLow U Z (x.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> low (.hash x)
  | .ora z, s => Sim.ora z s
  | .join id S B, s => do
    let (ok, s) ← midCheck U Z j s (some i) (.join id S B)
    if ok then
      (List.range B.size).forM fun n => low (.list id n S B i)
      let (_, s) ← midCheck U Z j s (some i) (.enter id fun _ => none)
      pure (true, if s.base id = none then { s with base := update s.base id (some s.next), next := s.next + B.size } else s)
    else pure (false, s)
  | .tag id, s => midCheck U Z j s (some i) (.tag id)
  | .commit id S B b, s => do
    if s.made (id, b, i) = none then low (.arm (id, b, i))
    let cm ← sample (Common.unif Dig)
    let (padded, s) ← (each B.K fun n => do
      let ω ← call (R := Two Ask.Ans Low.Ans) (.inl (.twist id (B.number b n)))
      ω.elim (pure ()) fun ω => call (R := Two Ask.Ans Low.Ans) (.inr (.grow id (B.number b n) S B i (ω i)))
      sample (Common.unif (Pad 11))).serve (both U Z j i) s
    pure ((cm, padWith 0 padded), { s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) })
  | .open id b v, s => do
    let sd ← low (.seed (id, b, i))
    let some p := s.pools id | pure (sd, s)
    let some (cm, padded) := s.made (id, b, i) | pure (sd, s)
    let s := { s with view := update s.view (id, b, i) (some v) }
    let last := closing U j s.table s.view s.closed id b p.set i cm
    let s ← (List.finRange p.order.K).foldlM (midOpening U Z i id b p sd padded last) s
    pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm)
                       closed := if last.isSome then insert (id, b) s.closed else s.closed })
  | .score id S B n c, s => do
    let (_, s) ← midCheck U Z j s (some i) (.share id n)
    let E := ((s.pools id).bind (·.shares n)).getD 0
    let x ← (← low (.core id n (s.place id n) (.score i c))).elim (low (.hide id n (s.place id n) S B i)) fun v =>
      pure (v - ∑ l ∈ S ∩ U.1, E l - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
    pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
  | .prove id n ct c x, s => pure (true,
      { s with pools := update s.pools id ((s.pools id).map fun p => { p with proved := update p.proved (n, i, ct, c, x) (some 0) }) })
  | .check id x, s => midCheck U Z j s (some i) (.check id x)
  | .respond id S n ct c os, s => do
    let (r, s) ← (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask (K (min i l) (max i l)) ct n)) (S ∩ U.1) i).serve Sim.ora s
    let others := (S \ U.1).erase i
    let z ← if ∀ l ∈ others, s.bare (ct, n) l ≠ none then do
        let proof (l : Party Γ.ρ) : Score × ℤ :=
          ((s.pools id).map fun p => (os l - (p.shares n).elim 0 (· l), (p.proved (n, l, ct, c, os l)).getD 0)).getD 0
        let y ← low (.core id n (s.place id n) (.release proof))
        pure (modq (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (o.share S l) - scale c (modq o.secret.1) -
          ∑ l ∈ others, (s.bare (ct, n) l).getD 0)
      else sample (Common.unif Response)
    pure (z + r, { s with bare := update s.bare (ct, n) (update (s.bare (ct, n)) i (some z)) })
/-- Two sticky marks: a new answer collided, and a seed was in the table when it opened. -/
structure Marks where (clash : Prop := False) (late : Prop := False)
def Marks.note (m : Marks) (s : Sim Γ) : (y : Inner Γ) → y.Ans → Marks
  | .ora z, v | .act _ (.ora z), v => { m with clash := m.clash ∨ s.table z = none ∧ Clash s.table (fun x => (s.made x).map (·.1)) s.view z v }
  | .act i (.commit id _ _ b), r => { m with clash := m.clash ∨ Meets s.table (fun x => (s.made x).map (·.1)) s.view id i b r.1 }
  | .act i (.open id b _), sd => { m with late := m.late ∨ Touched s.table id i b sd }
  | _, _ => m
/-- The simulator's answers to the control layer. -/
def midBare (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : (y : Inner Γ) → Sim Γ → OnLow U Z (y.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> low (.hash x)
  | .ora z, s => Sim.ora z s
  | .ask c x, s => midCheck U Z j s c x
  | .act i x, s => midOp U Z j o K i x s
def mid (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (y : Inner Γ) (s : Sim Γ × Marks) : OnLow U Z (y.Ans × Sim Γ × Marks) :=
  (fun r => (r.1, r.2, s.2.note s.1 y r.1)) <$> midBare U Z j o K y s.1

/-! ## The low layer, with the hash as a function -/
variable (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
/-- The key of the deal. -/
abbrev keyOf : Key := (a, d.secret)
/-- Steering under the function `g`. -/
def pickAt (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Option Chal :=
  let c j := sampleInBall (g (List.ofFn (seedOf (g (mu ++ w1Encode (R.high k x j))))))
  (R.pick k x c).map c
/-- One call of the core, where `nonce` and `coin` give the draws. -/
def actBy {M : Type → Type 1} [Monad M] (draw : {β : Type} → PMF β → M β)
    (nonce : Team Γ → Party Γ.ρ → Twist Γ.R → M (Latent Γ × Pair)) (coin : Team Γ → M (ℤ × Bool)) (room : Prop) :
    (x : (Γ.test U Z).Act) → (Γ.test U Z).Slot → M (x.Reply × (Γ.test U Z).Slot)
  | .start _, z => pure ((), z)
  | .toss e, z => do let ω ← draw (tossed Γ.ρ Γ.R); pure (some ω, { z with tossed := some (e, ω) })
  | .draw i tw, z => do let y ← nonce z.team i tw; pure (some (image a.2 y.2), z.opened a.2 i tw y)
  | .last i tw msg shift, z => if room then do
      let y ← nonce z.team i tw; let k := (keyOf d a).pub
      pure (some (image a.2 y.2), { z.opened a.2 i tw y with
        closed := some (pickAt g z.team.order.rules k (muOf g k.pk msg) (cellsAt z.team.order.rules.ten (image a.2 y.2) + shift),
          z.Others i (z.images · ≠ none)) })
    else pure (none, z)
  | .score i c, z => match z.drawn i with
    | none => pure (none, z)
    | some y => do
      let n ← draw ((Γ.test U Z).score d (keyOf d a) z.team i y.2.1 c)
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if z.Others i (z.scored · ≠ none) then do
        let E ← coin z.team; let v := E.1 + ∑ l ∈ z.team.set \ U.1, (z'.scores l).elim 0 (·.1)
        pure (some v, { z' with shown := some v, plain := E.2 })
      else pure (none, z')
  | .release _, z => pure (some (∑ l ∈ z.team.set \ U.1, (z.drawn l).elim 0 (·.2.2) +
      shifted ((z.closed.bind (·.1)).getD 0) d.secret), { z with released := True })
/-- The steered messages after a call. -/
def logged : (x : (Γ.test U Z).Act) → x.Reply → List Bytes → List Bytes
  | .last _ _ msg _, some _, l => msg :: l
  | _, _, l => l
def coreBy {Q : Type} {R : Q → Type} (nonce : Team Γ → Party Γ.ρ → Twist Γ.R → Prog Q R (Latent Γ × Pair))
    (coin : Team Γ → Prog Q R (ℤ × Bool)) (n : ℕ) (x : (Γ.test U Z).Act) (c : Core U Z) : Prog Q R (x.Reply × Core U Z) :=
  (fun r => (r.1, r.2, logged U Z x r.1 c.2)) <$> (Γ.test U Z).route (F := id) N (·.toSeen) (fun A => { team := A }) Test.Act.refuse
    (actBy U Z g d a sample nonce coin (c.2.length < N.a)) n x c.1
/-- Each draw is made when it is needed. -/
def plain : (x : Low U Z) → Core U Z → Prog Empty (fun e => e.elim) (x.Ans × Core U Z)
  | .hash x, c => pure (g x, c)
  | .core _ _ n x, c => coreBy U Z g N d a (fun A i w => sample ((Γ.test U Z).draw d (keyOf d a) A i w)) (fun A => sample (Γ.row A.order.row).coin) n x c
  | .list .., c | .grow .., c | .arm _, c => pure ((), c)
  | .seed _, c => (·, c) <$> sample (Common.unif B32)
  | .deal .., c => (·, c) <$> sample (Common.unif _)
  | .hide .., c => (·, c) <$> sample (Common.unif Score)

end Glaze.Game.Sess
