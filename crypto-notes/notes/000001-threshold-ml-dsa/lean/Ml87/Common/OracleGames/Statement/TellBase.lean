import Ml87.Common.OracleGames.Statement.HidePlain
import Common.OracleGames.Statement.HideStems
import Common.Prog
import Ml87.Common.Dist
import Ml87.Common.Tools.Mean
import Common.Oracle
import Common.Basic
-- A copy of `Common.OracleGames.Statement.TellBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Games with flagged calls -/
noncomputable section
namespace Common.Tell
open Classical
variable {Q Q' Ω σ M α : Type} {R : Q → Type} {R' : Q' → Type}

/-- A program whose calls carry a flag. -/
abbrev Player (R : Q → Type) (α : Type) := Prog (Bool × Q) (fun c => R c.2) α
/-- o marks the calls of oracles. -/
def asks (o : Q → Bool) (c : Bool × Q) : Bool := c.1 && o c.2
/-- The handler h, which keeps its state at an ask. -/
def quiet (o : Q → Bool) (h : (x : Q) → σ → R x × σ) (c : Bool × Q) (s : σ) : R c.2 × σ :=
  ((h c.2 s).1, if asks o c then s else (h c.2 s).2)
/-- The chance of the event E on the player's result, the uniform draws and the last state. -/
def chance [Fintype Ω] [Nonempty Ω] (o : Q → Bool) (h : Ω → (x : Q) → σ → R x × σ) (s : σ) (D : Player R α)
    (E : α → Ω → σ → Prop) : ℝ :=
  (mean (unif Ω) fun ω => Ahead.val (quiet o (h ω)) (fun a s => ind (E a ω s)) D s).toReal
/-- The one premise on asks: the rule Hide at each μ, with the terms c sqrt μ and m μ, for the hosts whose sets hold
whole stems of β (Common.OracleGames.Statement.HideStems). With β = id these are all hosts. -/
def Resists (o : Q → Bool) (D : Player R α) (c m : ℝ) (β : Q → Q := id) : Prop :=
  0 ≤ c ∧ 0 ≤ m ∧ ∀ μ, 0 ≤ μ → Hide.ResistsOn (Prod.map id β) (Hide.playerLaw (asks o) D) μ (c * √μ) (m * μ)
end Common.Tell
