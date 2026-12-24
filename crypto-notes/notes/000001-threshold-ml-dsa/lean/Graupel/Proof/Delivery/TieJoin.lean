import Graupel.Statement.Delivery.Attempt
open Common
/-! # Graupel: the response from the summed shares, for the hop to the generator's real game in Passing -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Graupel.Live
open Common (avg)
open Common.Hop (avg_const avg_le_avg)
open scoped ENNReal
variable {t : Task}

/-- The response for the sums Y of the shares and the rounded w. -/
def responseAt (A : Mat) (s : Pair) (Y : Vec 5 Fq × Vec 6 Fq) (w : Rounded) (j : Fin 16) (c : Challenge) : Response :=
  let t := _root_.Common.image A s; let pk : PK := ⟨anyTable.ρ, A, high t⟩; let k := rankedOffset A w j
  let z := Y.1 + scale c (modq s.1) + offset k
  let t0 := t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
  ⟨z, Y.2 + scale c (modq s.2) - scale c t0, hint pk c (highPart A w k) z⟩
end Graupel.Luck.Tie
