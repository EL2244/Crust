import NistP.GoSmall.Asm.Steps
import NistP.GoSmall.Asm.TriosLanes
import NistP.GoSmall.Asm.TriosPasses
/-! # double and steps of trios_arm64.s, without SVE2 (the word sve is 0) and with it (1) -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Trace
variable {env : Env}

theorem zeros (V : Vector) (m n : ℕ) (a : V.planes = n) (b : V.read (.replicate n 0) = .replicate n 0) (c : V.range 21 = .replicate n (0, 0)) : V.Holds m 21 (.replicate n 0) 0 := by
  refine ⟨by simp [a], by rw [b, c]; exact List.forall₂_iff_get.2 ⟨by simp, by simp⟩, ?_⟩
  rw [b, List.sum_eq_zero, mul_zero]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  simp [List.eq_of_mem_replicate (List.of_mem_zip he).2]

/-- STATUS: double384 runs the formulas of the doubling n times modulo p, in constant time. -/
theorem double384_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_double384" (abi sve) trios384 params384.p "double" := by
  have (K) (hK : K ∈ kinds) (e : K.limbs = 8) (hl : Loaded env (armFor K.sve)) : Performs env (armFor K.sve) ("Lgo_double" ++ K.name) (abi K.sve) trios384 params384.p "double" := by
    obtain ⟨_, _, _, l, h⟩ := double_passes K hK
    have := lanes_ok K hK
    rw [Kind.vector, Kind.prime, if_pos e, if_pos e, trios384, ← e] at this
    rw [trios384, ← e]; exact double_ok hl table_inlines l (by omega) h this
  exact fun | 0, _ => this _ (.head _) rfl | 1, _ => this _ (.tail _ (.head _)) rfl

/-- STATUS: double521 runs the formulas of the doubling n times modulo p, in constant time. -/
theorem double521_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_double521" (abi sve) trios521 params521.p "double" := by
  have (K) (hK : K ∈ kinds) (e : K.limbs = 9) (hl : Loaded env (armFor K.sve)) : Performs env (armFor K.sve) ("Lgo_double" ++ K.name) (abi K.sve) trios521 params521.p "double" := by
    obtain ⟨_, _, _, l, h⟩ := double_passes K hK
    have := lanes_ok K hK
    rw [Kind.vector, Kind.prime, if_neg (by omega), if_neg (by omega), trios521, ← e] at this
    rw [trios521, ← e]; exact double_ok hl table_inlines l (by omega) h this
  exact fun | 0, _ => this _ (.tail _ (.tail _ (.head _))) rfl | 1, _ => this _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl

/-- STATUS: steps384 does its task on n columns, in constant time. -/
theorem steps384_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_steps384" (abi sve) trios384 params384.p "steps" := by
  have (K) (hK : K ∈ kinds) (e : K.limbs = 8) (hl : Loaded env (armFor K.sve)) : Performs env (armFor K.sve) ("Lgo_steps" ++ K.name) (abi K.sve) trios384 params384.p "steps" := by
    obtain ⟨_, _, _, l, h⟩ := steps_passes K hK
    have := lanes_ok K hK
    rw [Kind.vector, Kind.prime, if_pos e, if_pos e, trios384, ← e] at this
    rw [trios384, ← e]; exact steps_ok hl table_inlines l (by omega) h this (e ▸ zeros trios384 _ 8 rfl (by decide) rfl)
  exact fun | 0, _ => this _ (.head _) rfl | 1, _ => this _ (.tail _ (.head _)) rfl

/-- STATUS: steps521 does its task on n columns, in constant time. -/
theorem steps521_ok : ∀ sve < 2, Loaded env (armFor sve) → Performs env (armFor sve) "Lgo_steps521" (abi sve) trios521 params521.p "steps" := by
  have (K) (hK : K ∈ kinds) (e : K.limbs = 9) (hl : Loaded env (armFor K.sve)) : Performs env (armFor K.sve) ("Lgo_steps" ++ K.name) (abi K.sve) trios521 params521.p "steps" := by
    obtain ⟨_, _, _, l, h⟩ := steps_passes K hK
    have := lanes_ok K hK
    rw [Kind.vector, Kind.prime, if_neg (by omega), if_neg (by omega), trios521, ← e] at this
    rw [trios521, ← e]; exact steps_ok hl table_inlines l (by omega) h this (e ▸ zeros trios521 _ 9 rfl (by decide) rfl)
  exact fun | 0, _ => this _ (.tail _ (.tail _ (.head _))) rfl | 1, _ => this _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl

end NistP.GoSmall.Asm.Arm
