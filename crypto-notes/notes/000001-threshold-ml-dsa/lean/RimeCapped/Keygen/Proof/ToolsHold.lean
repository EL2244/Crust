import RimeCapped.Keygen.Proof.ToolsPrf
import Rime.Proof.Tools.All
namespace RimeCapped.Keygen
theorem tools : Tools :=
  let t := Rime.tools
  ⟨t.composes, t.plays, t.owns, t.passes, t.meets, t.hides, t.valued, t.simulates, t.fixes, t.renyi, t.tables, t.keyed, t.redraws, t.factors,
    t.collides, t.splits, t.renames, t.birthdays, Hybrid.prfs t.fixes, t.forges, t.pairs, t.solves, t.steps⟩
end RimeCapped.Keygen
