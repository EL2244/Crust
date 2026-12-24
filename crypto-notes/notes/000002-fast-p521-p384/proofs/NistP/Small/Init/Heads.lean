import NistP.Small.Init.Ifma521Laws
import NistP.Small.Init.Ifma384Laws
import NistP.Small.Init.Ifma128521Laws
import NistP.Small.Init.Ifma128384Laws
import NistP.Small.Init.Avx2521Laws
import NistP.Small.Init.Avx2384Laws
import NistP.Small.Init.Mulx521Laws
import NistP.Small.Init.Mulx384Laws
import NistP.Small.Init.Neon521Laws
import NistP.Small.Init.Neon384Laws
import NistP.Small.Init.Words384Laws
import NistP.Small.Init.Sve521Laws
import NistP.Small.Init.Sve384Laws
/-! # What the words before the tables say -/
namespace NistP.Small.Init
open NistP.Small.Text
set_option maxRecDepth 100000

/-- Field, dump, head, how many of its words init is shown to write, and cpu, for the listed values of cpu. -/
def made : List (ℕ × Dump × List ℕ × ℕ × ℕ) :=
  [3, 35, 163, 515, 579, 1539, 8707].map (fun c => (0, Text.Ifma521.dump c, Text.Ifma521.head c, Ifma521.known c, c)) ++
  [3, 35, 163, 515, 579, 1539, 8707].map (fun c => (1, Text.Ifma384.dump c, Text.Ifma384.head c, Ifma384.known c, c)) ++
  [16387, 16963].map (fun c => (12, Text.Ifma128521.dump c, Text.Ifma128521.head c, Ifma128521.known c, c)) ++
  [16387, 16963].map (fun c => (13, Text.Ifma128384.dump c, Text.Ifma128384.head c, Ifma128384.known c, c)) ++
  [34, 162].map (fun c => (2, Text.Avx2521.dump c, Text.Avx2521.head c, Avx2521.known c, c)) ++
  [34, 162].map (fun c => (3, Text.Avx2384.dump c, Text.Avx2384.head c, Avx2384.known c, c)) ++
  [2, 66, 1026, 8194].map (fun c => (4, Text.Mulx521.dump c, Text.Mulx521.head c, Mulx521.known c, c)) ++
  [2, 66, 1026, 8194].map (fun c => (5, Text.Mulx384.dump c, Text.Mulx384.head c, Mulx384.known c, c)) ++
  [4, 12, 20, 28, 268, 284].map (fun c => (6, Text.Neon521.dump c, Text.Neon521.head c, Neon521.known c, c)) ++
  [4, 12, 20, 28].map (fun c => (7, Text.Neon384.dump c, Text.Neon384.head c, Neon384.known c, c)) ++
  [268, 284].map (fun c => (8, Text.Words384.dump c, Text.Words384.head c, Words384.known c, c)) ++
  [2052, 2060, 2068, 2076, 2316, 2332].map (fun c => (9, Text.Sve521.dump c, Text.Sve521.head c, Sve521.known c, c)) ++
  [2052, 2060, 2068, 2076, 2316, 2332].map (fun c => (10, Text.Sve384.dump c, Text.Sve384.head c, Sve384.known c, c))

/-- STATUS: in each case the head holds cpu in CPU, its bits DIT, SB and PAIRS in MODE, its PACE with COLD, else the constants of the dump, a stamp that is not 0, and from word 256 on the programs of the dump (program 21, where there is one, before program 15);
behind them lie fewer than eight words that init does not write.  Two heads have the same stamp only over the same field. -/
theorem heads : made.length = 54 ∧ made.all (fun (_, D, head, known, cpu) => head[109]? == some cpu && head[129]? == some (cpu &&& 280) && head[119]? == some (Prep.paceOf cpu + 4) &&
    D.constants.zipIdx.all (fun e => [109, 119, 129].contains e.2 || head[e.2]? == some e.1) && head.getD stampAt 0 != 0 &&
    (head.take known).drop 256 == (D.programs.take 15 ++ D.programs.drop 21 ++ (D.programs.take 21).drop 15).flatten && head.length < known + 8 && head.length % 8 == 0) ∧
    made.all (fun x => made.all fun y => (x.1 == y.1) == (x.2.2.1.getD stampAt 0 == y.2.2.1.getD stampAt 0)) := ⟨by kernel_decide, by kernel_decide, by kernel_decide⟩

end NistP.Small.Init
