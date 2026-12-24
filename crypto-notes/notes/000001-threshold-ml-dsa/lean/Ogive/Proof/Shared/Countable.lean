import Ogive.Statement.Oracles
/-! # The answers of all oracles are countable -/
namespace Ogive
open Common
variable {f : Form} {Γ : Setting}
instance : Countable Γ.D.Coins := Γ.D.countable.1
instance : Countable Γ.D.Noise := Γ.D.countable.2
instance Use.countable (x : Use Γ) : Countable x.Ans := by cases x <;> infer_instance
instance Point.countable (x : Point f Γ) : Countable x.Ans := by cases x <;> infer_instance
instance Keyed.countable (x : Keyed Γ) : Countable x.Ans := by cases x <;> infer_instance
instance Side.countable (z : Side f Γ) : Countable z.Ans := by cases z <;> infer_instance
instance Ora.countable (z : Ora f Γ) : Countable z.Ans := by cases z <;> infer_instance
instance Ora.countable_reply (z : Ora f Γ) : Countable z.Reply := by
  rcases z with y | x | x <;> infer_instance
end Ogive
