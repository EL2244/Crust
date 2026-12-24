import Refine.Serac.Proof.Printed
import Refine.Serac.Witness.Keys
import Refine.Serac.Statement.Tables
/-! # The rows 17 of 25 and 5 of 9 exist, with their chains, and two premises of the tie are met -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine
open serac.profile (Profile)

def seventeen : Profile := ⟨.Second, 17#usize, 480#usize, ⟨.Coarse, 25#usize, 8#usize, 2#usize, 0#usize, 19#usize, 6#usize, 11#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 9#usize, 0#usize, false⟩, false⟩
def fiveOfNine : Profile := ⟨.First, 5#usize, 384#usize, ⟨.Coarse, 9#usize, 4#usize, 2#usize, 0#usize, 18#usize, 6#usize, 10#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 1#usize, 0#usize, false⟩, false⟩
def noiseOf (m m' : Usize) (a a' : U64) : noise.Noise := ⟨Array.make 2#usize [⟨m, a⟩, ⟨m', a'⟩]⟩
/-- **The premises of OnPrinted are met on both rows.** -/
theorem printed_rows : (Row seventeen ∧ IsNoise (noiseOf 10#usize 2#usize 131015505#u64 30#u64) seventeen ∧ stages seventeen = 2 ∧ T seventeen = 17) ∧
    Row fiveOfNine ∧ IsNoise (noiseOf 11#usize 3#usize 254385452#u64 81#u64) fiveOfNine ∧ stages fiveOfNine = 2 ∧ N fiveOfNine = 9 :=
  ⟨⟨⟨by simp [seventeen, table, T, N, f, slots, kept], by simp [seventeen, stages], by simp [seventeen, T, f], by simp [seventeen, nats], rfl⟩,
      MoulinCores.Main.rows.2 (480, 9, ⟨(10, 131015505), (2, 30)⟩) (by simp), rfl, rfl⟩,
    ⟨by simp [fiveOfNine, table, T, N, f, slots, kept], by simp [fiveOfNine, stages], by simp [fiveOfNine, T, f], by simp [fiveOfNine, nats], rfl⟩,
      MoulinCores.Run.PrintedFirst.by_rule, rfl, rfl⟩
/-- **Each holder of each row stands in a profile of the model,** with a share that fits, for each set of signers. -/
theorem placed (p : Profile) (h : Row p) (j : Usize) (hj : j.val < N p) (S : ℕ) (hS : Chosen p S) :
    ∃ sh π c i, sh.group.profile = p ∧ sh.me = j ∧ Terms.At π sh c S i := by
  obtain ⟨sh, -, fit, -, -, rfl, rfl, -⟩ := share p h j hj
  have m := Terms.Proof.models_model h
  obtain ⟨c, hc⟩ := m.crews.2 S hS
  exact ⟨sh, _, c, ⟨_, hj⟩, rfl, rfl, fit, m, hc, rfl⟩
open Refine.NunatakCores (Bit) in
/-- Gates that compute on bits in the clear. -/
def clear : tables.Sums Unit Bit Bit :=
  let copy : core.marker.Copy Bit := ⟨⟨.ok, fun _ b => .ok b⟩⟩
  ⟨⟨copy, ⟨copy⟩, fun _ _ => .ok 0#usize, fun _ a b => .ok (a + b, ()), fun _ a => .ok (1 + a, ()), fun _ a b => .ok (a * b, ()), fun _ a b => .ok (a + b, ()),
    fun _ l e => .ok ((l.val.map fun x => x.1 * x.2).sum + e.elim 0 id, ())⟩, fun _ l one => .ok ((l.val.map id).sum + one.toNat, ())⟩
/-- **True gates exist.** They are not those of the engine's builder. -/
theorem summing : Summing clear (fun _ => True) id id :=
  ⟨⟨fun _ _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩, fun _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩, fun _ _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩,
    fun _ _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩, fun _ _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩⟩, fun _ _ _ _ _ e _ => ⟨trivial, (congrArg Prod.fst (Result.ok_injective e)).symm⟩⟩

end Refine.Serac.Witness
