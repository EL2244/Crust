import Aggregate.Honest.Proof.Kernel.Met
import Aggregate.Honest.Proof.Sample
import Aggregate.Honest.Statement.Shown

/-! # The kernel's tests give the witness for the module digest -/

open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Mod.Scheme Aggregate.Honest.Sample

namespace Aggregate.Honest.Kernel

theorem shown {list ly w} (hl : Mod.Fidelity.Tie.lays.lookup 18 = some ly) (h : ∃ L, Tie.read list = some L ∧
    Run.Met ly L words 8 1 (fun _ j i => if j < 66 then (Value.wordsOf message).getD i 0 else 0) w) : Shown list := by
  intro F₀ file P sol hf hk F
  obtain ⟨L, hL, h⟩ := h
  let Z := sysOf F 18 (words.map (·.toFin))
  obtain rfl : ly = layOf Z := Option.some.inj (hl.symm.trans (by rfl))
  have hM : Z.Ms = mats L := by
    show (Tie.read (file 18)).elim _ mats = _
    rw [hf, hL]; rfl
  have := of_witness (P := P) (sol := sol) hk (h.witness _ Z rfl hM (List.map_map.trans rfl) rfl rfl) (h.claim Z hM rfl)
  exact ⟨⟨_, this.1⟩, this.2⟩

end Aggregate.Honest.Kernel
