import Refine.Glaze.Proof.KeyCheck.Gamma
import Refine.Glaze.Proof.KeyCheck.Dealt
import Refine.Glaze.Proof.Start.Fits
/-! # The tests of from_dealer on public values -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (adjoint wideOf get_fin ofFn_get sq_range fits128 wide_val wide_ext mass)

theorem named_spec (row d rest v b) (hd : RowIn d) : key.named row d rest v b ⦃ r => r = true ↔ Named row d rest v b ⦄ := by
  obtain ⟨c, e, s⟩ := spec_imp_exists (sized_spec row d rest)
  obtain ⟨a, ea, w⟩ := spec_imp_exists (variances_spec d hd)
  have eb : (b.1.val, b.2.val) = (d.m0.val, d.b.val) ↔ b = (d.m0, d.b) := by simp [Prod.ext_iff, IScalar.eq_equiv]
  have e0 : row.number = 0#u8 ↔ row.number.val = 0 := UScalar.eq_equiv _ _
  unfold key.named Named
  simp only [ea, Start.pairs_eq, Start.pair_eq, bind_tc_ok, w, eb, ← s, e0]
  by_cases n1 : c = true <;> by_cases n0 : row.number.val = 0 <;> by_cases n2 : pairs v.val = [(rowOf d).v₁, (rowOf d).v₂] <;>
    simp_all

end Refine.Glaze.KeyCheck
