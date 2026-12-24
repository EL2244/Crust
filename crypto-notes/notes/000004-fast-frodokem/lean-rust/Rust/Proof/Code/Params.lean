import Rust.Proof.Steps

/-! The functions of frodo::params meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

set_option hygiene false in
macro "params_num" : tactic => `(tactic| first
  | (simp_all [params, vParamSet, vLevel, column, packed_len, pk_len, sk_len, c2_len, ct_len, seed_len, rate, noise_len,
      riding_blocks, Verus.mod, global_simps]; done)
  | (simp [params, vParamSet, vLevel, column, packed_len, pk_len, sk_len, c2_len, ct_len, seed_len, rate, noise_len,
      riding_blocks, Verus.mod, global_simps] at *; scalar_tac))

@[step] theorem frodo.params.ParamSet.b_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.b self ⦃ r =>
      r.val = (params (vParamSet self)).b ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.b
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.log_q_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.log_q self ⦃ r =>
      r.val = (params (vParamSet self)).log_q ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.log_q
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.packed_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.packed_len self ⦃ r =>
      r.val = packed_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.packed_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.pk_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.pk_len self ⦃ r =>
      r.val = pk_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.pk_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.n_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.n self ⦃ r =>
      r.val = (params (vParamSet self)).n ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.n
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.wide_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.wide_len self ⦃ r =>
      r.val = 16 * (params (vParamSet self)).n ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.wide_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.sec_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.sec_len self ⦃ r =>
      r.val = (params (vParamSet self)).len_sec / 8 ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.sec_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.sk_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.sk_len self ⦃ r =>
      r.val = sk_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.sk_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.salt_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.salt_len self ⦃ r =>
      r.val = (params (vParamSet self)).len_salt / 8 ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.salt_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.c2_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.c2_len self ⦃ r =>
      r.val = c2_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.c2_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.ct_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.ct_len self ⦃ r =>
      r.val = ct_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.ct_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.rate_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.rate self ⦃ r =>
      r.val = rate (vParamSet self) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.rate
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.se_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.se_len self ⦃ r =>
      r.val = (params (vParamSet self)).len_se / 8 ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.se_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.riding_blocks_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.riding_blocks self ⦃ r =>
      r.val = riding_blocks (params (vParamSet self)).n ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.riding_blocks
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.table_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.table self ⦃ r =>
      is_table (vParamSet self) (by8 r.val) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.table
  have key : ∀ {P : Int → Prop}, (∀ i : Fin 12, P i.val) → ∀ i : Int, 0 ≤ i ∧ i < 12 → P i := fun h i hi => by
    have := h ⟨i.toNat, by omega⟩
    rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
  cases l <;> simp only [WP.spec_ok] <;> refine ⟨rfl, key fun i => ?_, key fun i => ?_⟩ <;> fin_cases i <;>
    simp [word, Seq.index, by8, Aeneas.Std.Array.make, params, vParamSet, vLevel, column, table_5]

@[step] theorem frodo.params.ParamSet.first_noise_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.first_noise_len self ⦃ r =>
      mod (r.val : Int) (rate (vParamSet self) : Int) = 0 ∧
      (16 * (params (vParamSet self)).n ≤ r.val ∧ r.val < 16 * (params (vParamSet self)).n + rate (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.first_noise_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.noise_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.noise_len self ⦃ r =>
      mod (r.val : Int) (rate (vParamSet self) : Int) = 0 ∧
      32 * (params (vParamSet self)).n + 128 ≤ r.val ∧
      (r.val : Int) = noise_len (vParamSet self) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.noise_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.seed_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.seed_len self ⦃ r =>
      r.val = seed_len (params (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.seed_len
  cases l <;> cases e <;> step* <;> params_num

@[step] theorem frodo.params.ParamSet.keygen_noise_len_spec (self : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.params.ParamSet.keygen_noise_len self ⦃ r =>
      mod (r.val : Int) (rate (vParamSet self) : Int) = 0 ∧
      (32 * (params (vParamSet self)).n ≤ r.val ∧ r.val < 32 * (params (vParamSet self)).n + rate (vParamSet self)) ⦄ := by
  obtain ⟨l, g, e⟩ := self
  unfold fastfrodo.frodo.params.ParamSet.keygen_noise_len
  cases l <;> cases e <;> step* <;> params_num

end FrodoAsm.Verus.Kem
