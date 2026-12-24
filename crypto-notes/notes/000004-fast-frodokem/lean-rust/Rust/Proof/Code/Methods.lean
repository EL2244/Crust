import Rust.Proof.Code.Api

/-! The methods that make keys. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [o : Outside] [Contracts]

namespace Standard

omit o in
@[step] theorem param_set_spec (alg : fastfrodo.frodo.Algorithm) : alg.param_set ⦃ ps => vParamSet ps = paramSet alg ⦄ := by
  simp [fastfrodo.frodo.Algorithm.param_set, vParamSet, paramSet]

theorem generate (alg : fastfrodo.frodo.Algorithm) (n : Nat) :
    (fastfrodo.frodo.DecapsulationKey.generate alg).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun key => key.alg = alg ∧
      Holds (paramSet alg) key.key (some (Seq.take (draw n).bytes (seed_len (params (paramSet alg)))))) r ⦄ := by
  unfold fastfrodo.frodo.DecapsulationKey.generate
  running
  step as ⟨ps, hp⟩
  apply WP.spec_bind (generate_spec ps)
  rintro ⟨r, _⟩ ⟨rfl, hr⟩
  running
  rw [hp] at hr
  rcases r with key | _ <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, OkIff, map_ok] using hr

theorem from_bytes (alg : fastfrodo.frodo.Algorithm) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.DecapsulationKey.from_bytes alg bytes ⦃ r => OkIff (is_loadable (params (paramSet alg)) (by8 bytes.val))
      (fun key => key.alg = alg ∧ Holds (paramSet alg) key.key none ∧ skOf key.key = by8 bytes.val) r ⦄ := by
  unfold fastfrodo.frodo.DecapsulationKey.from_bytes
  step as ⟨ps, hp⟩
  step with load_spec as ⟨r, hr⟩
  rw [hp] at hr
  rcases r with key | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok]; exact ⟨hr.1, rfl, hr.2⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok, core.convert.FromSame.from]; exact hr

theorem from_seed (alg : fastfrodo.frodo.Algorithm) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.DecapsulationKey.from_seed alg bytes ⦃ r => OkIff (is_seed_form (params (paramSet alg)) (by8 bytes.val))
      (fun key => key.alg = alg ∧
        Holds (paramSet alg) key.key (some (Seq.take (by8 bytes.val) (seed_len (params (paramSet alg)))))) r ⦄ := by
  unfold fastfrodo.frodo.DecapsulationKey.from_seed
  step; step
  step as ⟨ps, hp⟩
  step as ⟨r, h1, h2⟩
  rw [hp] at h1 h2
  rcases r with _ | key
  · step; exact fun x => by simpa using h1.2 x
  · simp only [WP.spec_ok]; exact ⟨h1.1 rfl, rfl, h2⟩

theorem public_from_bytes (alg : fastfrodo.frodo.Algorithm) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.EncapsulationKey.from_bytes alg bytes ⦃ r => OkIff (bytes.val.length = pk_len (params (paramSet alg)))
      (fun key => key.alg = alg ∧ HoldsPublic (paramSet alg) key.key ∧ pkOf key.key = by8 bytes.val) r ⦄ := by
  unfold fastfrodo.frodo.EncapsulationKey.from_bytes
  step
  step as ⟨ps, hp⟩
  step as ⟨r, h1, h2⟩
  rw [hp] at h1 h2; rw [len_by8] at h1
  rcases r with _ | key
  · step; exact fun x => by simpa using h1.2 x
  · simp only [WP.spec_ok]; exact ⟨h1.1 rfl, rfl, ⟨h2.1, h2.2.1⟩, h2.2.2⟩

end Standard

namespace Ephemeral

omit o in
@[step] theorem param_set_spec (alg : fastfrodo.frodo.ephemeral.Algorithm) : alg.param_set ⦃ ps => vParamSet ps = paramSet alg ⦄ := by
  simp [fastfrodo.frodo.ephemeral.Algorithm.param_set, vParamSet, paramSet]

theorem generate (alg : fastfrodo.frodo.ephemeral.Algorithm) (n : Nat) :
    (fastfrodo.frodo.ephemeral.DecapsulationKey.generate alg).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun key => key.alg = alg ∧
      Holds (paramSet alg) key.key (some (Seq.take (draw n).bytes (seed_len (params (paramSet alg)))))) r ⦄ := by
  unfold fastfrodo.frodo.ephemeral.DecapsulationKey.generate
  running
  step as ⟨ps, hp⟩
  apply WP.spec_bind (generate_spec ps)
  rintro ⟨r, _⟩ ⟨rfl, hr⟩
  running
  rw [hp] at hr
  rcases r with key | _ <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, OkIff, map_ok] using hr

theorem from_bytes (alg : fastfrodo.frodo.ephemeral.Algorithm) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.ephemeral.DecapsulationKey.from_bytes alg bytes ⦃ r => OkIff (is_loadable (params (paramSet alg)) (by8 bytes.val))
      (fun key => key.alg = alg ∧ Holds (paramSet alg) key.key none ∧ skOf key.key = by8 bytes.val) r ⦄ := by
  unfold fastfrodo.frodo.ephemeral.DecapsulationKey.from_bytes
  step as ⟨ps, hp⟩
  step with load_spec as ⟨r, hr⟩
  rw [hp] at hr
  rcases r with key | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok]; exact ⟨hr.1, rfl, hr.2⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok, core.convert.FromSame.from]; exact hr

theorem public_from_bytes (alg : fastfrodo.frodo.ephemeral.Algorithm) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.ephemeral.EncapsulationKey.from_bytes alg bytes ⦃ r => OkIff (bytes.val.length = pk_len (params (paramSet alg)))
      (fun key => key.alg = alg ∧ HoldsPublic (paramSet alg) key.key ∧ pkOf key.key = by8 bytes.val) r ⦄ := by
  unfold fastfrodo.frodo.ephemeral.EncapsulationKey.from_bytes
  step
  step as ⟨ps, hp⟩
  step as ⟨r, h1, h2⟩
  rw [hp] at h1 h2; rw [len_by8] at h1
  rcases r with _ | key
  · step; exact fun x => by simpa using h1.2 x
  · simp only [WP.spec_ok]; exact ⟨h1.1 rfl, rfl, ⟨h2.1, h2.2.1⟩, h2.2.2⟩

end Ephemeral

end FrodoAsm.Verus.Kem
