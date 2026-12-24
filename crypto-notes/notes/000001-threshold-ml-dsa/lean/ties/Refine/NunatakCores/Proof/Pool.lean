import Refine.NunatakCores.Proof.Pool.Sweeps
import Refine.NunatakCores.Proof.Pool.Admits
import Refine.NunatakCores.Proof.Pool.Pass
import Refine.NunatakCores.Proof.Pool.Counts
import Refine.NunatakCores.Proof.Pool.Knows
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

theorem pools_holds : Pools := fun _ ρ p L => ⟨Pool.find_spec ρ p, Pool.attempt_spec ρ p,
  fun i hi => ⟨Pool.close_spec ρ p i (by simpa using hi), fun part => Pool.spend_spec ρ p i part (by simpa using hi)⟩,
  fun i hi => Pool.drop_item_spec ρ p i (by simpa using hi), Pool.close_flights_spec ρ p, Pool.fail_spec ρ p L, Pool.clear_spec ρ p,
  fun places h => Pool.lock_spec ρ p L places (by simpa using h),
  fun o h1 h2 => ⟨Pool.admits_spec ρ p L o h1 h2, fun made h3 h4 h5 =>
    Pool.pass_spec ρ p L o h1 h2 made h3 (by simpa using h4) (by simpa using h5)⟩⟩

theorem kept_injective : Function.Injective kept := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simpa only [kept, Kept.mk.injEq, Pool.nameId_inj, Pool.stand_inj, pool.Held.mk.injEq] using h
theorem opened_injective : Function.Injective (opened id) := by
  rintro ⟨a, b, c, d, e, f, g, i⟩ ⟨a', b', c', d', e', f', g', i'⟩ h
  simp only [opened, Opened.mk.injEq, Prod.mk.injEq, Pool.bytes_eq, Option.map_id_fun, id_eq] at h
  obtain ⟨⟨rfl, h1⟩, h2, h3, h4, h5, rfl, rfl⟩ := h
  rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3,
    Option.map_injective (fun _ _ => Pool.bytes_eq.1) h4,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Pool.nameId_inj.1) h5)]
theorem whole_holds : Whole := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [memory, Memory.mk.injEq] at h
  rw [alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 kept_injective h.1), alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 opened_injective h.2)]

end Refine.NunatakCores
