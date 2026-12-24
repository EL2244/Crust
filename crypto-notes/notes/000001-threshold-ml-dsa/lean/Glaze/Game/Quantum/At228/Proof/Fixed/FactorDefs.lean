import Glaze.Game.Quantum.At228.Proof.Fixed.Plan
import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Calm
import Glaze.Game.Proof.Fixed.FactorDefs
/-! # The game as one program over units

The parties keep the shown part of their draws, and each draw is a call on the unit of party, pool and attempt. Oracles, coins and the
argument are draws of the program. -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Only Tied Wp first)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (Over Slot)
end Glaze.Game.At228.Fixed
namespace Glaze.Game.At228.Fixed.Factor
export Glaze.Game.Fixed.Factor (Seen cap drawing operating)
end Glaze.Game.At228.Fixed.Factor
noncomputable section
namespace Glaze.Game.At228.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {α : Type}

/-! ## The layers below the operations -/
abbrev Table (Γ : Setting) := (world₃ Γ).env.σ
def hashes : (x : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table Γ → PMF (Hashes₃ Γ x × Table Γ) := (world₃ Γ).env.answer
abbrev Low (Γ : Setting) := (Kept × Option Opening) × Ideal Γ × Table Γ
abbrev Mid (Γ : Setting) := Rounds Γ × Low Γ
variable (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
def low : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Low Γ → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Low Γ) :=
  under (under hashes ((scheme₃ Γ).link bad i)) (argue i os)
def mid (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) :
    (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Mid Γ → PMF (Two (Hashes Γ) Ask.Ans x × Mid Γ) := under (low bad i os) (adapt i pair sent)

/-! ## Steps and moves -/
variable (run : ℕ)
def inside (y : Inner Γ) (t : Seen × Low Γ) : Over (Slot Γ) Γ.R ((Said Γ × State₂ Γ) × Seen × Low Γ) :=
  let s := y.2.2
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1), r.2.1), r.1.2.2, r.2.2)) <$>
    ((control s.1.1 i run y.2.1 s.1.2.1).serve (operating i s.1.1) (s.1.2.2, t.1)).serve (drawing (mid bad i os s.1.2.2.pair y.1)) (s.2, t.2)
def outside : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → Seen × Low Γ → Over (Slot Γ) Γ.R (Steps.Ans Γ y × Seen × Low Γ)
  | .inl y, t => (fun r => (r.1, t.1, r.2)) <$> sample (low bad i os y t.2)
  | .inr y, t => inside bad i os run y t
structure Run (Γ : Setting) where
  (log : Log (scheme₃ Γ)) (state : Party Γ.ρ → (scheme₃ Γ).State × Seen) (shared : Ideal Γ) (table : Table Γ)
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
def hosting : (x : Move (scheme₃ Γ)) → Run Γ → Over (Slot Γ) Γ.R (x.Reply × Run Γ)
  | .oracle x, w => (fun r => (r.1, { w with table := r.2 })) <$> sample (hashes x w.table)
  | .corrupt _, w => pure (none, w)
  | .ideal c x, w => if ∀ i ∈ c, w.log.Corrupt i then
      (fun r => (some r.1, { w with shared := r.2 })) <$> sample (ideal₂ w.log.Corrupt c x.1 w.shared) else pure (none, w)
  | .step i run x, w =>
    if ¬ w.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      if Empty₃ x then pure (some ((.inner .refused, none), []), { w with log := w.log.add (.step i run x (.inner .refused, none) []) }) else
      (fun r => (some ((r.1.1, r.2.2.1.2), []), ⟨w.log.add (.step i run x (r.1.1, r.2.2.1.2) []),
          update w.state i ((r.1.2, r.2.2.1.1), r.2.1), r.2.2.2.1, r.2.2.2.2⟩)) <$>
        (outer i (x.map id (·.1)) (w.state i).1.1).serve (outside w.log.Corrupt i (x.elim (fun _ _ => none) (·.2)) run)
          ((w.state i).2, ((w.state i).1.2, none), w.shared, w.table)
    else pure (none, w)
def first (a : Rho × Mat) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (scheme₃ Γ).State :=
  ((dealt (a, image a.2 d.secret) d K i, fun _ => none), 0, fun _ => none)
def verdict (f : Forgery (types Γ)) (w : Run Γ) : PMF Prop :=
  (lawWith hashes ((model₃ Γ Qa Qs Qr).unapproved 0 f ⟨w.log, fun i => (w.state i).1, w.shared⟩) w.table).map Prod.fst
variable (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) (a : Rho × Mat)
def whole : Over (Slot Γ) Γ.R Prop := do
  let T ← sample (world₃ Γ).env.start; let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
  let pub : (types Γ).Pub := ((a, image a.2 d.secret), d.estimate ∅)
  let r ← (A (pub, fun i => if i ∈ C then some (first a d K i) else none)).serve (hosting Qa Qs Qr)
    ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (first a d K i, {}), {}, T⟩
  sample (verdict Qa Qs Qr r.1 r.2)
/-- **The program over units.** -/
def env : Over (Slot Γ) Γ.R Prop := Prod.fst <$> (whole C Qa Qs Qr A a).serve cap (Qa * honest C)

end Glaze.Game.At228.Fixed.Factor
