import GyreHelped.Engine.Proof.Carry.KeyTheta
/-! # A signing batch's part of the link, as a statement

For each signing batch of the planted run that hands off lanes in the cell, a bijection of the middle game's draws that moves
only that batch's honest streams (its two takes, between honest helpers) and the draws of its handed-off lanes, under which every
table that agrees with the moved one on that batch's takes, and reaches the cell with a win, is linked to the draws in all that
the batch decides (`SignLinked`): its processes' moves are twins, it passes alike with the same public part, and each honest
helper's outputs differ by polynomials of the outputs' degrees that are zero at the corrupt helpers, whose lanes at each handed-off
lane turn the simulator's lane into the value of that hand-off's draw. It is built from Prepares (the clear change), Hides (the
honest tapes and covers) and Deal.Moves (the streams). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- Two tables agree at the places of the signing batch `rid`'s dealing. -/
structure BatchAgree (rid : Rid p) (ω ω' : Table p L) : Prop where
  streams : ∀ (k : Fin 8) (a b : Role p) (y : Fin p.len),
    ω.1 (rid.run, .inl (rid.task, rid.nonces), k, a, b, y) = ω'.1 (rid.run, .inl (rid.task, rid.nonces), k, a, b, y)
/-- Two tables agree outside the signing batch `rid`'s dealing. -/
structure BatchOff (rid : Rid p) (ω ω' : Table p L) : Prop where
  streams : ∀ sl : Slot p, ¬ (sl.1 = rid.run ∧ sl.2.1 = .inl (rid.task, rid.nonces)) → ω.1 sl = ω'.1 sl
  keys : ω.2 = ω'.2

/-- The numbers of the hand-offs of lanes of the signing batch `rid` in the cell: the places below `n` of its lanes among the
planted run's lanes. -/
def handedOf (π : State p L) (r : Run p) (n : ℕ) (rid : Rid p) : Finset ℕ :=
  (range n).filter fun k => ∃ a, (π.lanes r)[k]? = some a ∧ a.1.rid = rid

/-- A change of the values of one lane, as polynomials: `ξ`, `x` and `E`, and the values of `m`. -/
abbrev LanePoly := Vec 5 Fq[X] × Vec 6 Fq[X] × Vec 6 Fq[X] × Vec 5 Fq[X]

section Link
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The outputs of group `g` of the signing batch `rid` at helper `b`, as it keeps them at its last echo. -/
def outAt (ω : Table p L) (s : State p L) (rid : Rid p) (b : Fin p.M) (g : ℕ) : Option (Circuit.Out p.κ Fq) :=
  (s.member rid b).bind fun y => (lastOut (y.signAt expandA ω) y.view).bind fun outs =>
    if h : g < y.task.val then some (outs ⟨g, h⟩) else none
/-- The values of lane `l` of group `g` in the simulator's run, through `D₀ + 1` honest helpers (`D₀ + κ` for `m`), as `laneVal`
reads them. -/
def simLane (ω : Table p L) (s : State p L) (rid : Rid p) (g : ℕ) (l : Fin p.κ) : Circuit.Lane :=
  let out (b : Fin p.M) := outAt expandA ω s rid b g
  let pt := lanePt l
  ⟨through (p.J (p.D₀ + 1)) pt fun b => ((out b).map (·.xi)).getD 0,
    through (p.J (p.D₀ + 1)) pt fun b => ((out b).map (·.x)).getD 0,
    through (p.J (p.D₀ + 1)) pt fun b => ((out b).map (·.e)).getD 0,
    through (p.J (p.D₀ + p.κ)) pt fun b => ((out b).map fun o i => (o.m i).value).getD 0⟩
/-- **A signing batch's part of the link** of the game's table `ω₁` and the simulator's draws `x`, for the batch `rid` of the
planted run `r` of the cell `π`. The moves of the batch's processes read no planting, and the lanes are read under the matrix of the
batch's own key. -/
structure SignLinked (gp n : ℕ) (π : State p L) (r : Run p) (rid : Rid p) (ω₁ : Table p L) (x : Draws p L n) : Prop where
  /-- Each move of a process of the batch gives the same answer and state on both tables. -/
  procs : ∀ s mv n' (y : Proc p p.κ), Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → mv.proc = some (.inl n') →
    s.batches[n']? = some y → y.run = rid.run → y.task = rid.task → y.nonces = some rid.nonces →
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω₁ mv s)
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) x.1 mv s)
  /-- The batch passes alike at each of its processes, with the same public part of each group. -/
  passes : ∀ s (y : Proc p p.κ), Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → y ∈ s.batches →
    y.run = rid.run → y.task = rid.task → y.nonces = some rid.nonces →
    ((∃ outs, y.signAt expandA ω₁ y.view = .pass outs) ↔ ∃ outs, y.signAt expandA x.1 y.view = .pass outs) ∧
    ∀ outs₁ outs₂, y.signAt expandA ω₁ y.view = .pass outs₁ → y.signAt expandA x.1 y.view = .pass outs₂ →
      ∀ g, pubOf (outs₁ g) = pubOf (outs₂ g)
  /-- Each group's outputs at the honest helpers differ by polynomials of their degrees that are zero at the corrupt helpers, and
  at each handed-off lane the game's lane is the value of the draw of that hand-off. -/
  outs : ∀ g, ∃ P : LanePoly, (∀ i, (P.1 i).natDegree ≤ p.D₀) ∧ (∀ i, (P.2.1 i).natDegree ≤ p.D₀) ∧
    (∀ i, (P.2.2.1 i).natDegree ≤ p.D₀) ∧ (∀ i, (P.2.2.2 i).natDegree ≤ p.D₀ + p.κ - 1) ∧
    (∀ b ∈ p.Ch, (∀ i, (P.1 i).eval (helperPt b) = 0) ∧ (∀ i, (P.2.1 i).eval (helperPt b) = 0) ∧
      (∀ i, (P.2.2.1 i).eval (helperPt b) = 0) ∧ ∀ i, (P.2.2.2 i).eval (helperPt b) = 0) ∧
    (∀ b, b ∉ p.Ch → ∀ o₁ o₂, outAt expandA ω₁ π rid b g = some o₁ → outAt expandA x.1 π rid b g = some o₂ →
      o₁.xi = o₂.xi + (fun i => (P.1 i).eval (helperPt b)) ∧ o₁.x = o₂.x + (fun i => (P.2.1 i).eval (helperPt b)) ∧
      o₁.e = o₂.e + (fun i => (P.2.2.1 i).eval (helperPt b)) ∧
      (fun i => (o₁.m i).value) = (fun i => (o₂.m i).value) + fun i => (P.2.2.2 i).eval (helperPt b)) ∧
    ∀ k a (hk : k < n), (π.lanes r)[k]? = some a → a.1.rid = rid → a.2.1 = g → ∀ b (y : Proc p p.κ), b ∉ p.Ch →
      π.member rid b = some y →
      let D : Vec 6 Fq := (a.pub.map (·.2)).getD 0
      let dl := Circuit.Draw.lane (expandA y.pk.1) D (x.2.2.2.2 ⟨k, hk⟩)
      let sv := simLane expandA x.1 π rid g a.2.2
      (fun i => (P.1 i).eval (lanePt a.2.2)) = dl.xi - sv.xi ∧ (fun i => (P.2.1 i).eval (lanePt a.2.2)) = dl.x - sv.x ∧
      (fun i => (P.2.2.1 i).eval (lanePt a.2.2)) = dl.e - sv.e ∧ (fun i => (P.2.2.2 i).eval (lanePt a.2.2)) = dl.m - sv.m
end Link

/-- **A signing batch's part of the bijection of a cell.** For a cell that some table reaches with a win, its planted run `r` and a
signing batch `rid` of `r`, a bijection of the draws that moves only `rid`'s two takes and the draws of `rid`'s handed-off lanes,
under which every table that agrees with the moved one on `rid`'s takes and reaches the cell with a win is linked in all that the
batch decides. -/
def SignTheta : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L) (r : Run p) (rid : Rid p), p.Ok → π.born[gp]? = some r → rid.run = r →
    (∃ ω, Reached H expandA sl ω π ∧ ∃ b, WonAt H expandA sl gp n ω (b, π)) →
  ∃ Λ : Draws p L n ≃ Draws p L n, ∀ x, BatchOff rid (Λ x).1 x.1 ∧ (Λ x).2.1 = x.2.1 ∧ (Λ x).2.2.1 = x.2.2.1 ∧
    (Λ x).2.2.2.1 = x.2.2.2.1 ∧ (∀ k : Fin n, k.val ∉ handedOf π r n rid → (Λ x).2.2.2.2 k = x.2.2.2.2 k) ∧
    ∀ ω₁, BatchAgree rid ω₁ (Λ x).1 → Reached H expandA sl ω₁ π → (∃ b, WonAt H expandA sl gp n ω₁ (b, π)) →
      SignLinked H expandA sl gp n π r rid ω₁ x
end GyreHelped.Engine
