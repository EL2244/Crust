import Refine.Yedoma.Statement.Facts
/-! # Three small claims -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma

/-- The code follows the steps wire and readyOf. -/
def MembersFollow : Prop := ∀ (C σ W S : Type) (I : gates.Gates C W S) (G : Gates σ W S) R, Tracks I G R → ∀ c s, R c s → ∀ a : Member W,
  (∀ n : Usize, Follows (gates.wire I c a n) (G.wire n.val a s) Eq R) ∧ Tells (gates.ready I c a) ((G.readyOf a s).map (·.1)) (·.val = ·)
/-- The values of h. -/
def Rows : Prop := ∀ kind s, Shape.of s = shape kind → profile.Shape.rows s ⦃ r => r.val = (shape kind).rows ⦄
/-- A Start with counts in range reads as its request, and each name fits its ten bytes. -/
def StartReads : Prop := ∀ r : Request, 0 < r.gates.length → r.gates.length ≤ r.attempts.length → r.attempts.length ≤ 16 →
  Head.decode r.start = .ok ⟨{ r with approved := none, attempts := [], gates := [] }, r.approved.isSome, r.attempts.length, r.gates.length⟩ ∧
  ∀ i (x : Name), (r.attempts ++ r.gates)[i]? = some x → x.index < 2 ^ 16 → x.Fits ((r.start.drop (140 + 10 * i)).take 10)

end Refine.Yedoma
