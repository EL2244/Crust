-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Refine.Flat.Proof.Math.Sides
import Refine.Flat.Proof.SliceLoops
import Rust.FlatVerifyRegistered.Funs.WeightsPlain
/-! # The weights of the places of a transform -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Refine.Flat Rust aggregate_flat_verify_registered
open Aggregate.Flat (eqR zeta)

theorem N_val : mldsa.N.val = 256 := by simp [mldsa.N]
theorem K_val : mldsa.K.val = 6 := by simp [mldsa.K]
theorem L_val : mldsa.L.val = 5 := by simp [mldsa.L]

theorem reversed : ∀ i < 256, (BitVec.ofNat 8 i).reverse.toNat = ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 := by
  decide +kernel

theorem zeta_spec (i : Usize) (hi : i.val < 256) :
    mldsa.ntt_point i ⦃ r => r.val < 8380417 ∧ (r.val : ZMod 8380417) = zeta i.val ⦄ := by
  unfold mldsa.ntt_point core.num.U8.reverse_bits
  step as ⟨a, ha⟩
  have e : a.bv = BitVec.ofNat 8 i.val := by
    apply BitVec.eq_of_toNat_eq
    show a.val = _
    rw [ha, UScalar.cast_val_eq]; simp
  have hb : (⟨a.bv.reverse⟩ : U8).val = ∑ b ∈ range 8, if i.val.testBit b then 2 ^ (7 - b) else 0 := by
    rw [← reversed i.val hi, ← e]; rfl
  generalize (⟨a.bv.reverse⟩ : U8) = b at hb ⊢
  step as ⟨c, hc⟩
  have hc' : c.val = b.val := by rw [hc]; simp
  step as ⟨d, hd⟩
  step as ⟨f, hf⟩
  refine WP.spec_mono (powq_spec _ _) fun r hr => ⟨hr ▸ Nat.mod_lt _ (by decide), ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_pow, hf, hd, hc', hb, _root_.Aggregate.Flat.zeta_form]
  rfl

theorem point_weight_spec {n : ℕ} {p : ℕ → Fq} (xu : Slice fq.F) (hx : Pt IsF xu.val n p) (z : U32) (hz : z.val < 8380417) :
    weights.plain.point_weight xu z ⦃ r =>
      IsF r (∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fq ((z.val : ZMod 8380417) ^ 2 ^ b))) ⦄ := by
  unfold weights.plain.point_weight weights.plain.point_weight_loop
  have hl : xu.len.val = n := by simpa using hx.1
  step with fq_ONE_spec as ⟨one, h1⟩
  refine index_loop _ (fun k s => IsF s.1 (∏ b ∈ range k, (1 - p b + p b * algebraMap _ Fq ((z.val : ZMod 8380417) ^ 2 ^ b))) ∧
    s.2.val < 8380417 ∧ (s.2.val : ZMod 8380417) = (z.val : ZMod 8380417) ^ 2 ^ k) _ _ _ _ (by simp)
    ⟨by simpa using h1, hz, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, q⟩ hk e ⟨hs, hq, hq'⟩
    have := hx.1
    dsimp only at hs hq hq'
    simp only [weights.plain.point_weight_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have hf' : IsF f (p k.val) := hf ▸ hx.get (by omega)
    step with fq_ONE_spec as ⟨f1, h1'⟩
    step with fq_sub_spec h1' hf' as ⟨f2, h2⟩
    step as ⟨f3, hf3⟩
    have hf3' : IsF f3 (p k.val) := hf3 ▸ hx.get (by omega)
    step with fq_scale_spec hf3' q hq as ⟨f4, h4⟩
    step with fq_add_spec h2 h4 as ⟨f5, h5⟩
    step with fq_mul_spec hs h5 as ⟨f6, h6⟩
    step with mulq_spec as ⟨q', h7⟩
    refine ⟨_, rfl, ?_, h7 ▸ Nat.mod_lt _ (by decide), ?_⟩
    · rw [prod_range_succ, ← hq', map_natCast]; exact h6
    · show (q'.val : ZMod 8380417) = _
      rw [h7, ZMod.natCast_mod, Nat.cast_mul, hq', pow_succ, pow_mul, sq]
  · rintro it it' ⟨s, q⟩ e ⟨hs, -⟩
    simp only [weights.plain.point_weight_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hl ▸ hs⟩

theorem transform_table_spec {ρ p : ℕ → Fq} (rho xu : Slice fq.F) (hr : Pt IsF rho.val 8 ρ) (hx : Pt IsF xu.val 8 p) :
    weights.plain.transform_table rho xu ⦃ r => Pt IsF r.val 256 (omega ρ p) ⦄ := by
  unfold weights.plain.transform_table weights.plain.transform_table_loop
  step with fq_eq_table_spec rho hr (by omega) as ⟨eq, he⟩
  rw [← N_val]
  refine pushing_loop _ _ _ rfl ?_ ?_
  · intro i it it' v hi e hl
    rw [N_val] at hi
    have := he.1
    simp only [weights.plain.transform_table_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have hf' : IsF f (eqR 8 ρ i.val) := hf ▸ he.get (by omega)
    step with zeta_spec i hi as ⟨z, hz, hz'⟩
    step with point_weight_spec xu hx z hz as ⟨f1, h1⟩
    step with fq_mul_spec hf' h1 as ⟨f2, h2⟩
    have := usize_big
    step as ⟨v', hv'⟩
    exact ⟨f2, v', by rw [omega, ← hz']; exact h2, hv', rfl⟩
  · intro it it' v e
    simp [weights.plain.transform_table_loop.body, e]

end Refine.FlatRegistered.Code
