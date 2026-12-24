import Graupel.Statement.Coarse
/-! # Graupel: the rounding of w to fewer bits -/
namespace Graupel.Coarse
open Common
/-- The formula of rd in specs/graupel.md, with 14 - d bits in place of 14. -/
def Formula : Prop := ∀ d w i, (roundCoarse d w i).val = (2 ^ (14 - d.val + 1) * (w i).val + q) / (2 * q) % 2 ^ (14 - d.val)
/-- Five values on nine bits, at the two ends of the range. -/
def Vectors : Prop :=
  [8183, 8184, 8185, 8372232, 8372233].map (fun x : ℕ => (roundCoarse 5 (fun _ => (x : Fq)) 0).val) = [0, 0, 1, 511, 0]
/-- widen forgets the top d bits and nothing else. -/
def Forgets : Prop := ∀ d v v', widen d v = widen d v' ↔ Graupel.lowBits d v = Graupel.lowBits d v'
/-- At d = 0 the rounding is Graupel's, and the other two maps change nothing. -/
def Full : Prop := ∀ w v, roundCoarse 0 w = round14 w ∧ widen 0 v = v ∧ Graupel.lowBits 0 v = v
def Claims : Prop := Formula ∧ Vectors ∧ Forgets ∧ Full
end Graupel.Coarse
