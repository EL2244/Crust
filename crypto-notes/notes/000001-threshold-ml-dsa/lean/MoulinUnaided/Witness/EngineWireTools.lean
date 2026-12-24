import MoulinUnaided.Statement.Tosses
import MoulinUnaided.Proof.EngineWire.Tags
/-! # Controls and witnesses for tags and tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Classical Function Finset Tosses
open scoped ENNReal

/-- **Control.** Without its term the claim on tags is false: a tag with one value passes though nobody made it. -/
def TagTermNeeded : Prop := ¬ ∀ (X Tag : Type) [Fintype Tag] [Inhabited Tag] (A : Prog (Tags.Call X Tag) Tags.Call.Ans Prop),
  wins (Tags.host true) (fun _ => none) A ≤ wins (Tags.host false) (fun _ => none) A
variable (P : Plan) (s : P.S) (j : P.Id) (k : P.Fp × P.W → P.κ)
abbrev Calls := Prog (Call P) (Call.Ans P)
/-- Party `j` alone holds a piece, and the view `k c` lists the commitment `c`. -/
def Alone : Prop := P.who s = {j} ∧ ¬ P.seeded s ∧ ∀ c, P.list s (k c) j = c
/-- Party `j` commits and opens, and a reader reads the toss. -/
def honestToss : Calls P (Option (P.V × P.U)) :=
  .ask (.commit s j) fun c => .ask (.reveal s j (k c)) fun r => .ask (.read s (k c) fun _ => r) .ret
/-- **An honest toss completes in both forms**, with the distribution of the toss. -/
def Completes : Prop := ∀ (P : Plan) s j k real, Alone P s j k → P.late s = {j} →
  (lawWith (host real) (honestToss P s j k) (.init P)).map Prod.fst = P.μ.map fun v => some (v, default)
/-- The holder reads `G` at the total 0, commits to the piece 0 and opens. It wins if the reader gets the value that it saw. -/
def chooser : Calls P Prop := .ask (.G (.toss s 0)) fun v => .ask (.G (.commit s j default)) fun y =>
  .ask (.read s (k (y.1, y.2 + P.enc 0)) fun _ => default) fun r => .ret (r = some (v, default))
/-- **Control.** With no honest holder the adversary knows the value before it commits, in both forms. -/
def Foreseen : Prop := ∀ (P : Plan) s j k real, Alone P s j k → wins (host real) (.init P) (chooser P s j k) = 1

theorem tagTermNeeded : TagTermNeeded := fun h => by
  have := h Unit Unit (.ask (.test () ()) .ret)
  rw [wins_eq_r, wins_eq_r, win_ask, win_ask] at this
  simp [Tags.host, win_ret, mean_map, ind, mean_const] at this
theorem foreseen : Foreseen := fun P s j k real ⟨h1, h2, h3⟩ => by
  simp [wins_eq_r, chooser, win_ask, win_ret, host, Tosses.hash, value, State.init, mean_map, mean_bind, h1, h3, total, expand, h2, ind,
    mean_const]
theorem completes : Completes := fun P s j k real ⟨h1, h2, h3⟩ h4 => by
  refine ext_mean fun g => ?_
  cases real <;> simp [honestToss, lawWith, host, Tosses.hash, vow, opening, value, State.init, mean_map, mean_bind, h1, h3, h4, total,
    expand, h2, mean_const]
end MoulinUnaided.EngineWire.Witness
