import Refine.NunatakCores.Proof.Circuit.Runs.Add
import Refine.NunatakCores.Proof.Circuit.Runs.Lines
import Refine.NunatakCores.Proof.Circuit.Runs.Carry
/-! # The code of circuit.rs runs the scripts -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable (W : Words64) {C B P : Type} (G : circuit.Gates C B P) {c c' : C}
include W

theorem add_runs (columns : alloc.vec.Vec (alloc.vec.Vec B)) {out} (h : weight (lists columns.val) < 2 ^ 32)
    (e : Gate.add G (lists columns.val) c = ok (out, c')) : circuit.add G c columns ⦃ r d => r.val = out ∧ d = c' ⦄ :=
  Sim.add_runs W G columns h e
theorem lines_runs {chain a} (words : alloc.vec.Vec (alloc.vec.Vec B)) (more : Slice (alloc.vec.Vec (alloc.vec.Vec B))) {out}
    (ha : IsChain chain a) (h1 : weight a.inner + weight a.lines + words.val.length < 2 ^ 16)
    (h2 : ∀ w ∈ words.val[0]?, w.val.length < 2 ^ 8 ∧ ∀ m ∈ more.val, m.val.length ≤ w.val.length ∧ weight (lists m.val) < 2 ^ 16)
    (e : Gate.lines G a (lists words.val) (more.val.map (lists ·.val)) c = ok (out, c')) :
    circuit.lines G c chain words more ⦃ r d => lists r.val = out ∧ d = c' ⦄ :=
  Sim.lines_runs' G W words more ha h1 h2 e
theorem carry_runs (y pairs : Slice B) (j : Slice P) {out} (h : y.val.length < 2 ^ 32)
    (e : Gate.carry G y.val pairs.val j.val c = ok (out, c')) : circuit.carry G c y pairs j ⦃ r d => r = out ∧ d = c' ⦄ :=
  have _ := W; Sim.carry_runs' G y pairs j h e

omit W in
theorem runsCircuits : RunsCircuits := fun W _ _ _ G _ _ =>
  ⟨fun columns _ => add_runs W G columns, fun _ _ words more _ => lines_runs W G words more, fun y pairs j _ => carry_runs W G y pairs j⟩

end Refine.NunatakCores.Proof
