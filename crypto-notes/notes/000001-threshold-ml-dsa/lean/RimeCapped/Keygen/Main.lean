import RimeCapped.Main
import RimeCapped.Keygen.Join.Top
import RimeCapped.Keygen.Join.Figures
import RimeCapped.Keygen.Witness.Met
import RimeCapped.Keygen.Witness.Clash
import RimeCapped.Keygen.Witness.Won
import RimeCapped.Keygen.Witness.Finish
/-! # Rime under two counts, with key generation on messages: the theorems

The statement is in Statement/Keygen, and Claim there gives the order of reading. -/
namespace RimeCapped.Keygen.Main
/-- Key generation on messages costs written terms over the game with an ideal key. -/
theorem toIdealKey : ToIdealKey := Keygen.toIdealKey
/-- Theorem 1 with key generation, at each honest party. -/
theorem unforgeableWithKeys : UnforgeableWithKeys := unforgeableWithKeys_of RimeCapped.Main.unforgeable
/-- The same from MLWE with continuous errors. -/
theorem continuousWithKeys : ContinuousWithKeys := continuousWithKeys_of RimeCapped.Main.unforgeableContinuous
/-- Corollary 1 under static corruption. -/
theorem corollary : Corollary := corollary_of RimeCapped.Main.unforgeable
/-- The same from MLWE with continuous errors. -/
theorem corollaryContinuous : CorollaryContinuous := corollaryContinuous_of RimeCapped.Main.unforgeableContinuous
/-- The calls of the reductions to the three primitives. -/
theorem shapes : Shapes := Keygen.shapes
/-- The bound in numbers at the eight rows. -/
theorem figuresWithKeys : FiguresWithKeys := figuresWithKeys_of toIdealKey RimeCapped.Main.figures
/-- The premises can be met at the eight rows. -/
theorem met : Wit.Met := Wit.met
/-- They exclude an exact sampler on grid pieces. -/
theorem clash : Wit.Clash := Wit.clash
/-- The game can be won if identity keys fail. -/
theorem won : Wit.Won := Wit.won
/-- Honest parties that finish hold one group, whose key comes from their pieces. -/
theorem agrees : Finish.Agrees := Finish.agrees
/-- They finish on clean tables at whose values the primitives work. -/
theorem ends : Finish.Ends := Finish.ends
/-- Such tables exist for all primitives that work at a few inputs. -/
theorem endsMet : Finish.Met := Finish.met
end RimeCapped.Keygen.Main
