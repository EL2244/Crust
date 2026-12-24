import Refine.Pingo.Proof.Steps.Prove.Facts
import Refine.Pingo.Proof.Entries
/-! # Entries that fail their tests stay in range, and packing keeps its length -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Squares Finset wire
open Pingo.Pv
namespace Bound.Pv

theorem cut_mem (b : ℕ) (v : ℤ) : 0 ≤ En.cut b v ∧ En.cut b v < 2 ^ b := by
  have : (0 : ℤ) < 2 ^ b := by positivity
  unfold En.cut; split_ifs <;> omega

theorem coded_small {d r} (hr : OnRow d r) {P : Relation.Public} {x : Secrets} (hx : x.Honest r P)
    (ha : ∀ t, |x.a t| ≤ 2 ^ 14) (hm : ∀ i j, |P.matrix i j| < 2 ^ 25) (hn : |x.n| < 2 ^ 40) (hs : ∀ l, 0 ≤ x.sums l ∧ x.sums l < 2 ^ 16)
    (e : Relation.Later) : |En.coded x r P (.inr e)| ≤ 2 ^ 120 := by
  have free (e he) : |(x.filled r P).entry (.inr e)| ≤ 2 ^ 120 := (later_free hr hx ha hm hn hs e he).trans (by split_ifs <;> norm_num)
  obtain ⟨a0, a1⟩ := cut_mem 66 (r.theta - x.gap r P)
  obtain ⟨b0, b1⟩ := cut_mem 66 (r.theta + x.gap r P)
  obtain ⟨c0, c1⟩ := cut_mem 18 x.slack
  obtain ⟨n, en⟩ : ∃ n, n = En.cut 66 (r.theta - x.gap r P) * En.cut 66 (r.theta + x.gap r P) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := en ▸ mul_nonneg a0 b0
  have n1 : n ≤ (2 ^ 66) ^ 2 := by rw [en, pow_two]; exact mul_le_mul a1.le b1.le b0 (by norm_num)
  obtain ⟨y0, y1⟩ := isqrt_small (by norm_num) n1
  obtain ⟨z0, z1⟩ := isqrt_small (n := n - isqrt n ^ 2) (B := 2 ^ 66) (by norm_num) (by have := sq_nonneg (isqrt n); omega)
  cases e with
  | root1 j => exact scan_small _ _ _ (by norm_num) (by omega) j
  | y1 => show |(rest _).1| ≤ _; rw [← en]; show |isqrt _| ≤ _; rw [abs_le]; omega
  | y2 => show |(rest _).2.1| ≤ _; rw [← en]; show |isqrt _| ≤ _; rw [abs_le]; omega
  | z =>
    obtain ⟨-, -, -, -, h1, h2⟩ := restSmall _ n0
    have : (rest n).2.1 ≤ 2 ^ 66 := z1
    show |(rest _).2.2| ≤ _; rw [← en, abs_le]; omega
  | _ => simp only [En.coded]; exact free _ (by simp)

theorem pack_length (hw : Words64) (v : Slice I128) (m : Slice U8) (e : U32) (out : alloc.vec.Vec U8) (hm : m.length < 2 ^ 32)
    (h : Narrow m.val e) (hv : v.length = m.length) (hl : out.length < 2 ^ 62) :
    pack_masked v m e out ⦃ r => r.length = out.length + ((widths m.val e).sum + 7) / 8 ⦄ := by
  set W := widths m.val e with hW
  have mx := hw.max
  have flush (B : ℕ) (hB : B < 2 ^ 66) (o : alloc.vec.Vec U8) (acc : U128) (n : U32) (g : 8 * o.length + n.val = B) :
      pack_masked_loop0_loop0 o acc n ⦃ o' _ n' => 8 * o'.length + n'.val = B ∧ n'.val < 8 ⦄ := by
    unfold pack_masked_loop0_loop0
    refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => 8 * x.1.length + x.2.2.val = B) _ _ _ ?_ g
    rintro ⟨o, acc, n⟩ g
    dsimp only at g
    simp only [pack_masked_loop0_loop0.body]
    split
    · rename_i c
      have c : 8 ≤ n.val := by scalar_tac
      simp only [Std.lift, bind_tc_ok]
      step as ⟨o1, h1⟩
      step as ⟨acc1, h2⟩
      step as ⟨n1, h3⟩
      refine ⟨?_, by omega⟩
      have : o1.length = o.length + 1 := by simp [h1]
      omega
    · rename_i c
      exact (spec_ok _).2 ⟨g, by scalar_tac⟩
  unfold pack_masked
  have L : pack_masked_loop0 ⟨0#usize, m.len⟩ v m e out 0#u128 0#u32 ⦃ o _ n =>
      8 * o.length + n.val = 8 * out.length + off W m.length ∧ n.val < 8 ⦄ := by
    unfold pack_masked_loop0
    refine index_loop _ (fun k r => 8 * r.1.length + r.2.2.val = 8 * out.length + off W k ∧ r.2.2.val < 8) _ _ _ _ (by simp) ⟨by simp [off], by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, acc, n⟩ hi e' ⟨k, hn⟩
      have hi : i.val < m.val.length := by simpa using hi
      have hi' : i.val < v.val.length := hi.trans_le hv.ge
      dsimp only at k hn
      simp only [pack_masked_loop0.body, e', Std.lift, bind_tc_ok]
      have := h.get _ hi
      step as ⟨s, hs⟩
      have c : (UScalar.cast .U32 s).val = m.val[i.val].val := by rw [U8.cast_U32_val_eq, hs]
      step as ⟨b, hb⟩
      have wb : W[i.val]! = b.val := by rw [hW, widths_get _ _ _ hi, hb, c]
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨n1, hn1⟩
      have e2 : off W (i.val + 1) = off W i.val + b.val := by rw [off_succ _ _ (by simpa [hW] using hi), wb]
      have : off W (i.val + 1) ≤ 120 * (i.val + 1) := h.off (i.val + 1) hi
      have : m.length = m.val.length := rfl
      step with flush (8 * out.length + off W (i.val + 1)) (by omega) o _ n1 (by omega) as ⟨o', acc', n', k1, k2⟩
      exact ⟨_, rfl, k1, k2⟩
    · rintro it it' ⟨o, acc, n⟩ e' k
      simpa [pack_masked_loop0.body, e'] using k
  step with L as ⟨o, acc, n, k, hn⟩
  have e1 : W.length = m.length := by simp [hW]
  have : off W m.length ≤ 120 * m.length := h.off _ le_rfl
  have e3 : off W m.length = W.sum := by rw [← e1, off_all]
  rw [e3] at k this
  split
  · rename_i c
    have c : 0 < n.val := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨r, hr⟩
    have : r.length = o.length + 1 := by simp [hr]
    omega
  · rename_i c
    have : n.val = 0 := by scalar_tac
    exact (spec_ok _).2 (by omega)

end Bound.Pv
end Refine.Pingo
