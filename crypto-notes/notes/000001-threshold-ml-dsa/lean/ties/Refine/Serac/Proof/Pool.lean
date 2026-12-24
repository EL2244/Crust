import Refine.Serac.Proof.Pool.Sweeps
import Refine.Serac.Proof.Pool.Admits
import Refine.Serac.Proof.Pool.Pass
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores.Pool (bytes_eq)

theorem pools_holds : Pools := fun _ _ ρ p L => ⟨Pool.find_spec ρ p, Pool.pool_spec ρ p,
  fun start k => ⟨Pool.kit_spec ρ p start k, Pool.drop_named_spec ρ p start k, Pool.attempt_spec ρ p start k⟩,
  fun i hi => ⟨Pool.close_spec ρ p i (by simpa using hi), fun part => Pool.bound_spec ρ p i part (by simpa using hi)⟩,
  Pool.close_flights_spec ρ p, Pool.fail_spec ρ p L, fun places h => Pool.lock_spec ρ p L places (by simpa using h),
  fun o S h1 h2 => ⟨Pool.admits_spec ρ p L o S h1 h2, fun made h3 h4 => Pool.pass_spec ρ p L o S h1 h2 made h3
    (by simp only [Memory.count, Pool.items_length] at h4; omega) (by simp only [Memory.count, Pool.attempts_length] at h4; omega)⟩⟩

@[step] theorem pool_default_spec : pool.Pool.Insts.CoreDefaultDefault.default ⦃ p => ∀ (φ : Type) (ρ : pool.Flight → φ), memory ρ p = {} ⦄ := by
  unfold pool.Pool.Insts.CoreDefaultDefault.default
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp [memory, ha, hb, hc, hd]

theorem keptOf_injective : Function.Injective keptOf := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simpa only [keptOf, Kept.mk.injEq, Pool.nameId_inj, Pool.stand_inj, pool.Held.mk.injEq] using h
theorem openedOf_injective : Function.Injective (openedOf id) := by
  rintro ⟨a, b, c, f, g, i⟩ ⟨a', b', c', f', g', i'⟩ h
  simp only [openedOf, Opened.mk.injEq, Prod.mk.injEq, bytes_eq, Option.map_id_fun, id_eq] at h
  obtain ⟨⟨rfl, h1⟩, h2, h5, rfl, rfl⟩ := h
  rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Pool.nameId_inj.1) h5)]
theorem whole_holds : Whole := by
  refine ⟨spec_mono pool_default_spec fun p h => h _ id, ?_⟩
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [memory, Memory.mk.injEq] at h
  rw [alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 keptOf_injective h.1),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 openedOf_injective h.2.2.2),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun x y e => ?_) h.2.1),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun x y e => ?_) h.2.2.1)]
  · simp only [Prod.mk.injEq, bytes_eq] at e
    exact Prod.ext e.1 (Prod.ext (UScalar.eq_of_val_eq e.2.1) e.2.2)
  · simp only [Prod.mk.injEq, Pool.nameId_inj] at e
    exact Prod.ext e.1 e.2

end Refine.Serac.Proof
