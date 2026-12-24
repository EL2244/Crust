import Refine.Mldsa.Abs
import Rust.Std.Spec
/-! # The parameter sets -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem par_stock (set : params.Set) : Stock (par set) := by
  cases set <;> simp [par, Stock]
@[step] theorem params_spec (set : params.Set) : params.Set.params set ⦃ p => ParamsIs p (par set) ⦄ := by
  cases set <;> simp only [params.Set.params, spec_ok] <;>
    refine ⟨par_stock _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [par] <;> decide +kernel
@[step] theorem pk_len_spec (set : params.Set) : params.Set.pk_len set ⦃ n => n.val = (par set).pkLen ⦄ := by
  cases set <;> simp only [params.Set.pk_len, params.Set.params, bind_tc_ok] <;> step* <;> simp_all [par, Params.pkLen] <;>
    decide +kernel
@[step] theorem sk_len_spec (set : params.Set) : params.Set.sk_len set ⦃ n => n.val = (par set).skLen ⦄ := by
  cases set <;> simp only [params.Set.sk_len, params.Set.params, bind_tc_ok] <;> step* <;> simp_all [par, Params.skLen] <;>
    decide +kernel
@[step] theorem sig_len_spec (set : params.Set) : params.Set.sig_len set ⦃ n => n.val = (par set).sigLen ⦄ := by
  cases set <;> simp only [params.Set.sig_len, params.Set.params, bind_tc_ok] <;> step* <;> simp_all [par, Params.sigLen] <;>
    decide +kernel
@[step] theorem w1_len_spec (set : params.Set) :
    params.Set.w1_len set ⦃ n => n.val = 32 * bitlen ((q - 1) / (2 * (par set).gamma2) - 1) * (par set).k ⦄ := by
  cases set <;> simp only [params.Set.w1_len, params.Set.params, bind_tc_ok] <;> step* <;> simp_all [par] <;>
    decide +kernel

end Refine.Mldsa
