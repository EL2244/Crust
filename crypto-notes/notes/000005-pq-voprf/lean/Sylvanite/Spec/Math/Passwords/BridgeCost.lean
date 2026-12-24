import Sylvanite.Spec.Math.Passwords.BridgeCostBase
/-! Costs of a game's steps: a weight for each kind of call, and games whose steps are costed under an invariant. -/
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp

/-- A weight for each kind of call. -/
structure Price where
  (block rand hard gen corrupt eval load start fin : ℕ := 0)

variable {K St SK G α : Type} {RG : G → Type}
def Price.of (a : Price) : Call K St SK → ℕ
  | .block _ => a.block | .rand _ => a.rand | .hard .. => a.hard
  | .oprf .gen => a.gen | .oprf (.corrupt _) => a.corrupt | .oprf (.evaluate ..) => a.eval
  | .oprf (.validate ..) => a.load | .oprf (.blind ..) => a.start | .oprf (.finalize ..) => a.fin

/-- Random strings have the length that was asked for. -/
def Call.fit : ∀ q : Call K St SK, q.Ans → Prop
  | .rand n, r => r.length = n
  | _, _ => True

abbrev Sp (a : Price) (P : α → Prop) (c : Hon K St SK α) (n : ℕ) : Prop := SP a.of Call.fit P c n

/-- Under the invariant `I`, step `q` costs at most `v q`. The index of `I` is what is left of a budget `U` for
the weights `u`. -/
structure Game.Costed (g : Game G RG α) (a : Price) (v₀ : ℕ) (v u : G → ℕ) (U : ℕ) where
  I : ℕ → g.σ ℕ ℕ ℕ → Prop
  init : Sp a (I U) g.init v₀
  step : ∀ q m s, I (u q + m) s → Sp a (fun o => I m o.2) (g.step q s) (v q)
  tick : ∀ n m s, I m s → I m (g.tick n s)

end Sylvanite.Pw
