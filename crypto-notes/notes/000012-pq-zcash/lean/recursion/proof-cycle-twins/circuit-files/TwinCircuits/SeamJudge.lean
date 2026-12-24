import TwinCircuits.RegistryEnds
import TwinCircuits.JudgeWithSlots
import TwinCircuits.UniformOnPoints
/-! The theorem judge with slots, with its premises read off testGates, and the one function on points. -/
namespace RecursiveGate
open CompiledCircuits Gt
attribute [local irreducible] okT twinOfH hisOk DerivationTables.recWide alone in
theorem endJudge [DerivationTables.Shp] {c z ct ct' a key key' y xb sv x kg} (h : c.ts = 1) (t : testGates c z ct ct' a key key' y xb sv x kg = true) : let s : HistoryJudge.Ct := ⟨gtT c z ct' a key' y xb x.ν, kg, c, h, [1, 3, 5], x.b, x.μ⟩
    ∃ o k, type_of% (@HistoryJudge.Ct.judge s o k) ∧ type_of% @unif :=
  have u := spH (Bool.and_eq_true_iff.1 t).2; have o := And.intro u.1.1 fun i m => ((twinH_of u.1.1 u.1.2).2 i m).1; ⟨o, u.2.1, @HistoryJudge.Ct.judge _ o u.2.1, unif⟩
#print axioms endJudge
end RecursiveGate
