import Refine.Glaze.Proof.Link.Ring
/-! # The product with a challenge on entries below 2^44 -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sparse
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Refine.Glaze
open Mldsa (intProduct shifted set_get read_spec)

theorem lower_spec (x out : Ints) (j n : Usize) (c : I64) (hj : j.val < 256) (hn : n.val = 256 - j.val) (hc : |c.val| < 2 ^ 1)
    (hx : Small 44 (ip x)) (ho : ∀ k < 256, |(out.val[k]!).val| < 2 ^ 54) :
    ring.mul_sparse_loop0_loop0 ⟨0#usize, n⟩ x out j c ⦃ r => ∀ k < 256, (r.val[k]!).val =
      (out.val[k]!).val + if j.val ≤ k then c.val * (x.val[k - j.val]!).val else 0 ⦄ := by
  unfold ring.mul_sparse_loop0_loop0
  refine spec_mono (moved_loop _ (fun k => (out.val[k]!).val + c.val * (x.val[k - j.val]!).val) j.val 0 _ _ out (by simp) (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e hy
    simp only [ring.mul_sparse_loop0_loop0.body, e, bind_tc_ok]
    have h1 := abs_lt.1 (times_small hc (hx.get i.val (by omega)))
    have h2 := abs_lt.1 (ho (j.val + i.val) (by omega))
    step with read_spec x i (by simp; omega) as ⟨u, eu⟩
    subst eu
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    step with read_spec y p (by simp; omega) as ⟨w, ew⟩
    have : w.val = (out.val[j.val + i.val]!).val := by rw [ew, ep, add_comm]; exact hy
    step as ⟨z, ez⟩
    step as ⟨a, ea⟩
    refine ⟨p, z, by omega, ?_, by rw [ea]⟩
    rw [ez, ev, this, ep, add_comm i.val, Nat.add_sub_cancel_left]
  · intro it it' y e
    simp [ring.mul_sparse_loop0_loop0.body, e]
  · intro r h k hk
    rw [h k hk]
    simp only [show (0#usize).val = 0 from rfl]
    split_ifs <;> first | rfl | omega
theorem upper_spec (x out : Ints) (j n : Usize) (c : I64) (hj : j.val < 256) (hn : n.val = 256 - j.val) (hc : |c.val| < 2 ^ 1)
    (hx : Small 44 (ip x)) (ho : ∀ k < 256, |(out.val[k]!).val| < 2 ^ 54) :
    ring.mul_sparse_loop0_loop1 ⟨n, ring.N⟩ x out j c ⦃ r => ∀ k < 256, (r.val[k]!).val =
      (out.val[k]!).val - if j.val ≤ k then 0 else c.val * (x.val[k + 256 - j.val]!).val ⦄ := by
  unfold ring.mul_sparse_loop0_loop1
  have hN := N_val
  refine spec_mono (moved_loop _ (fun k => (out.val[k]!).val - c.val * (x.val[k + 256 - j.val]!).val) j.val 256 _ _ out
    (by omega) (by omega) (by omega) ?_ ?_) ?_
  · intro i it it' y h0 hi e hy
    simp only [ring.mul_sparse_loop0_loop1.body, e, bind_tc_ok]
    have h1 := abs_lt.1 (times_small hc (hx.get i.val (by omega)))
    have h2 := abs_lt.1 (ho (j.val + i.val - 256) (by omega))
    step with read_spec x i (by simp; omega) as ⟨u, eu⟩
    subst eu
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    step as ⟨p', ep', _⟩
    step with read_spec y p' (by simp; omega) as ⟨w, ew⟩
    have : w.val = (out.val[j.val + i.val - 256]!).val := by rw [ew, ep', ep, add_comm, hN]; exact hy
    step as ⟨z, ez⟩
    step as ⟨a, ea⟩
    refine ⟨p', z, by omega, ?_, by rw [ea]⟩
    rw [ez, ev, this, show p'.val = j.val + i.val - 256 by omega, show j.val + i.val - 256 + 256 - j.val = i.val by omega]
  · intro it it' y e
    simp [ring.mul_sparse_loop0_loop1.body, e]
  · intro r h k hk
    rw [h k hk]
    split_ifs <;> first | rfl | omega

/-- The product, with a bound that follows the size of x. -/
theorem sparse_spec (c x : Ints) (e : ℕ) (he : e ≤ 44) (hc : Small 1 (ip c)) (hx : Small e (ip x)) :
    ring.mul_sparse c x ⦃ r => ip r = intProduct (ip x) (ip c) ∧ Small (e + 9) (ip r) ⦄ := by
  unfold ring.mul_sparse ring.mul_sparse_loop0
  have hN := N_val
  have hp : (2 : ℤ) ^ e ≤ 2 ^ 44 := pow_le_pow_right₀ (by norm_num) he
  have hp0 : (0 : ℤ) < 2 ^ e := by positivity
  refine index_loop _ (fun t y => ∀ k < 256, (y.val[k]!).val = ∑ i ∈ Finset.range t, (ip c)[i]! * shifted (ip x) i k ∧
    |(y.val[k]!).val| ≤ (t : ℤ) * 2 ^ e) _ _ _ _ (by simp) (fun k hk => by rw [repeat_get _ _ _ (by simpa using hk)]; simp) ?_ ?_
  · intro j it it' y hj e' hy
    have hj : j.val < 256 := hN ▸ hj
    simp only [ring.mul_sparse_loop0.body, e', bind_tc_ok]
    step with read_spec c j (by simpa using hj) as ⟨cj, ec⟩
    have hcj : |cj.val| < 2 ^ 1 := ec ▸ hc.get _ hj
    have one (k : ℕ) (hk : k < 256) : |cj.val * shifted (ip x) j.val k| < 2 ^ e := by
      refine times_small hcj ?_
      rw [shifted_ip x _ _ hj hk]
      split_ifs
      · exact hx.get _ (by omega)
      · rw [abs_neg]; exact hx.get _ (by omega)
    have next (z : Ints) (h : ∀ k < 256, (z.val[k]!).val = (y.val[k]!).val + cj.val * shifted (ip x) j.val k) : ∀ k < 256,
        (z.val[k]!).val = ∑ i ∈ Finset.range (j.val + 1), (ip c)[i]! * shifted (ip x) i k ∧
        |(z.val[k]!).val| ≤ ((j.val + 1 : ℕ) : ℤ) * 2 ^ e := fun k hk => by
      rw [h k hk, Finset.sum_range_succ, ip_get! c _ hj, ← ec, ← (hy k hk).1]
      refine ⟨rfl, (abs_add_le _ _).trans ?_⟩
      have := (hy k hk).2
      have := one k hk
      push_cast; linarith
    have bound (k : ℕ) (hk : k < 256) : |(y.val[k]!).val| ≤ 2 ^ 52 := by
      have : (j.val : ℤ) ≤ 256 := by omega
      nlinarith [(hy k hk).2]
    split
    · rename_i h0
      exact (spec_ok _).2 ⟨y, rfl, next y fun k _ => by rw [h0]; simp⟩
    · step as ⟨n, en, _⟩
      step with lower_spec x y j n cj hj (by omega) hcj (hx.mono he) (fun k hk => (bound k hk).trans_lt (by norm_num)) as ⟨y1, h1⟩
      step as ⟨n', en', _⟩
      have b1 (k : ℕ) (hk : k < 256) : |(y1.val[k]!).val| < 2 ^ 54 := by
        have := abs_le.1 (bound k hk)
        have := abs_lt.1 (times_small hcj ((hx.mono he).get (k - j.val) (by omega)))
        rw [h1 k hk, abs_lt]
        split_ifs <;> constructor <;> linarith
      step with upper_spec x y1 j n' cj hj (by omega) hcj (hx.mono he) b1 as ⟨y2, h2⟩
      refine ⟨y2, rfl, next y2 fun k hk => ?_⟩
      rw [h2 k hk, h1 k hk, shifted_ip x _ _ hj hk]
      split_ifs <;> ring
  · intro it it' y e' hy
    simp only [ring.mul_sparse_loop0.body, e', bind_tc_ok]
    rw [hN] at hy
    refine ⟨y, rfl, ip_ext fun k hk => by rw [intProduct_get _ _ k hk, (hy k hk).1], small_iff.2 fun k hk => ?_⟩
    rw [ip_get y k hk, pow_add]
    have := (hy k hk).2
    push_cast at this; linarith

end Refine.GlazeSamples.Score.Sparse
