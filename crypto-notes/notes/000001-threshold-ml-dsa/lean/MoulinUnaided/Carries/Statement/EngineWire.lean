import MoulinUnaided.Carries.Statement.Party
import MoulinUnaided.Statement.EngineWire
/-! # `MoulinUnaided.Statement.EngineWire`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. This file has no claim. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)
open MoulinUnaided.Engine.Shared (Naming noStr)
variable {G : Setup} {α β : Type}

variable (Γ : Suite G)

variable {Γ}

variable (F : Face G)
variable {F} (ρ : Rules G) (s : Crs G)
def partiesC : (x : Op F) → Parties G → Mid F (x.Ans × Parties G)
  | .base x, h => (·.1, h) <$> answerC ρ s (realC ρ s) (.base x) ⟨[], [], [], []⟩
  | .look, h => pure (h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), h)
  | .start j t W, h => h.run h.runs.length j (answerC ρ { s with W := W } (realC ρ s) (.start j t))
  | .step c r held v y, h => do
    let some a := h.runs[c]? | pure (none, h)
    let some (e, k) := a.wait | pure (none, h)
    let given := if e = some .one then if a.party ∈ a.dg.1.new then y + (if a.party ∈ a.dg.1.old then h.own c else 0) else 0 else a.given
    let coin := if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0)
    h.run c a.party fun w => w.settle (realC ρ s) c { a with dg := (a.dg.1, r :: a.dg.2), given := given }
      (k ⟨r.body, held, given, coin, if e = some .four then v.2 else 0, none⟩)
  | .pass c v, h => do
    let some a := h.runs[c]? | pure (none, h)
    if a.Leads ∧ a.kept.isSome ∧ c ∉ h.passed then
      (fun r => (r, if r.isSome then { h with passed := c :: h.passed } else h)) <$> (realC ρ s).pass ⟨h.runs, [], [], []⟩ c a v
    else pure (none, h)

variable (L : Limits) (W₀ : Party G → Matrix)

variable (K : After F α)
/-- The parties' code runs over the later game `K`, and the primitives are real. -/
def belowC : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    Open K Γ (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$>
      ((ofCoins (partiesC ρ s x z.1.1)).serve K.around z.1.2).via fun y => .ask (.inl y) .ret
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> (primitives x z.2).via fun y => .ask (.inr y) .ret
/-- The real game with the streams of honest pairs left open. -/
def openGameC (A : Attacker F Γ α) : Open K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (wired L A (i, s)).serve (belowC ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
/-- **The chance of a win on real messages.** Each pair of honest parties has a uniform key for each key name. -/
def chanceC (A : Attacker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (toPrf K (openGameC ρ L K A)).serve (underKeys Γ.F) fun _ => none)
/-- What real messages cost. -/
def costC (A : Attacker F Γ α) (n q : ℕ) : ℝ := let D := openGameC ρ L K A
  prfMany (.random K.ν) Γ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) + guesses Γ n q
end MoulinUnaided.EngineWire
