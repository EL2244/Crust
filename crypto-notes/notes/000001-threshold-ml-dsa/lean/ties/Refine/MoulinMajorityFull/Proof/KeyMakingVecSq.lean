import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Rust.MoulinMajorityFull.Funs.Key
open Moulin
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem S_spec : key.S ⦃ r => r.val = 2816 ⦄ := by
  unfold key.S fips.LEN_L fips.LEN_K
  have hL : fips.L.val = 5 := by simp [fips.L]
  have hK : fips.K.val = 6 := by simp [fips.K]
  have hN : fips.N.val = 256 := by simp [fips.N]
  have := big
  step*

theorem pow2_spec (x : I64) (hx : x.val.natAbs < 2 ^ 31) : core.num.I64.pow x 2#u32 ⦃ r => r.val = x.val ^ 2 ⦄ := by
  unfold core.num.I64.pow
  have a1 : |x.val| < 2 ^ 31 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hx
  have a2 : x.val ^ 2 < 2 ^ 62 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x.val]
  have a3 : 0 ≤ x.val ^ 2 := sq_nonneg _
  rw [dif_pos (by simp; constructor <;> omega)]
  simp

theorem scale_spec (cls : Params) (b : Usize) : Params.scale cls b ⦃ r => r.val = scaleAt cls b.val ⦄ := by
  unfold Params.scale scaleAt
  have h5 : PART_1.val = 5 := by simp [PART_1]
  split
  · next e =>
    have e : 5 ≤ b.val := by scalar_tac
    step as ⟨x, hx⟩
    simp [hx, e]
  · next e =>
    have e : ¬ 5 ≤ b.val := by scalar_tac
    step as ⟨x, hx⟩
    simp [hx, e]

theorem squares_spec (cls : Params) (hs : ∀ b, (scaleAt cls b).natAbs < 2 ^ 31) :
    key.squares cls ⦃ v => v.val.length = 2816 ∧ ∀ i < 2816, Fp1 v.val[i]! ((scaleAt cls (i / 256) ^ 2 : ℤ) : Fp) ⦄ := by
  unfold key.squares key.squares_loop
  step with S_spec as ⟨s0, h0⟩
  step with S_spec as ⟨s1, h1⟩
  refine span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => s.val.length = k ∧
    ∀ i < k, Fp1 s.val[i]! ((scaleAt cls (i / 256) ^ 2 : ℤ) : Fp)) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s _ hi e ⟨hl, hs'⟩
    have := big
    unfold key.squares_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step with scale_spec cls i1 as ⟨i2, hi2⟩
    step with pow2_spec i2 (by rw [hi2]; exact hs _) as ⟨i3, hi3⟩
    step as ⟨f, hf⟩
    step as ⟨s', hs''⟩
    refine ⟨_, rfl, by simp [hs'', hl], fun j hj => ?_⟩
    rw [hs'']
    by_cases q : j = i.val
    · subst q
      rw [show ((s.val ++ [f])[i.val]!) = f by simp [hl]]
      rw [hi3, hi2, hi1] at hf
      simpa using hf
    · rw [show (s.val ++ [f])[j]! = s.val[j]! by rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]; simp [List.getElem_append_left (show j < s.val.length by omega)]]
      exact hs' j (by omega)
  · intro it it' s e ⟨hl, hs'⟩
    unfold key.squares_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ hl, h1 ▸ hs'⟩

end Refine.MoulinMajorityFull.Key
