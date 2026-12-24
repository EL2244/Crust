import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinUnaided.Proof.Program.Each
import Refine.MoulinUnaided.Proof.CoreRing
import Refine.MoulinUnaided.Proof.Slots
/-! # src/maps.rs: the transform on blocks, its inverse and the reversal of slots -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset

/-- An entry of the transform, or of its inverse. -/
def entry (up : Bool) (i j : ℕ) : Fp := if up then psi ^ ((2 * i + 1) * j) else (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * j + 1) * i)
theorem rows_orth (k j : Fin 256) : ∑ i : Fin 256, psi ^ ((2 * k.val + 1) * i.val) * psi⁻¹ ^ ((2 * j.val + 1) * i.val) =
    if k = j then 256 else 0 := by
  have e (i : Fin 256) : psi ^ ((2 * k.val + 1) * i.val) * psi⁻¹ ^ ((2 * j.val + 1) * i.val) =
      (psi ^ (2 * ((k.val : ℤ) - j.val))) ^ i.val := by
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ psi_ne, ← zpow_mul]
    congr 1; push_cast; ring
  have hk := k.2; have hj := j.2
  simp only [e]
  rw [sum_pow _ (by omega) (by omega)]
  exact if_congr ⟨fun h => Fin.ext (by omega), fun h => by simp [h]⟩ rfl rfl
theorem slot_back (y : Fin 256 → Fp) : Refine.MoulinUnaided.slot (fun i : Fin 256 => ∑ j : Fin 256, entry false i j * y j) = y := by
  funext k
  simp only [Refine.MoulinUnaided.slot, smul_eq_mul, entry, Bool.false_eq_true, if_false, mul_sum]
  rw [sum_comm]
  have (j : Fin 256) : ∑ i : Fin 256, psi ^ ((2 * k.val + 1) * i.val) * ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * j.val + 1) * i.val) * y j) =
      if k = j then y j else 0 := by
    rw [sum_congr rfl fun i _ => show _ = (256 : Fp)⁻¹ * y j *
      (psi ^ ((2 * k.val + 1) * i.val) * psi⁻¹ ^ ((2 * j.val + 1) * i.val)) by ring, ← mul_sum, rows_orth]
    split
    · rw [mul_right_comm, inv_mul_cancel₀ ne256, one_mul]
    · exact mul_zero _
  rw [sum_congr rfl fun j _ => this j, sum_ite_eq, if_pos (mem_univ _)]
theorem n_val : moulin_core.ntt.N.val = 256 := by unfold moulin_core.ntt.N; rfl
/-- A sum against a matrix of blocks reads one block. -/
theorem block_sum {n i : ℕ} (hn : 256 ∣ n) (hi : i < n) (f : ℕ → ℕ → Fp) :
    ∑ j ∈ range n, (if i / 256 = j / 256 then f (j % 256) j else 0) = ∑ k ∈ range 256, f k (256 * (i / 256) + k) := by
  rw [← sum_filter]
  refine sum_bij' (fun j _ => j % 256) (fun k _ => 256 * (i / 256) + k) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_filter, mem_range]
  · intro j _; omega
  · intro k hk; omega
  · intro j hj; omega
  · intro k hk; omega
  · intro j hj; rw [hj.2, Nat.div_add_mod]

variable [X : Ext] {s : Slice U64} {y : ℕ → Fp} {n : ℕ}
theorem block_spec (h : Each Word s.val 256 y) (up : Bool) :
    (if up then moulin_core.ntt.forward s else moulin_core.ntt.inverse s) ⦃ r =>
      Each Word r.val 256 fun i => ∑ k ∈ range 256, entry up i k * y k ⦄ := by
  cases up
  · refine spec_mono (inverse_spec (a := fun i => ∑ j : Fin 256, entry false i j * y j) (by rw [slot_back]; exact h.below))
      fun r hr => Each.of_below (hr.congr (funext fun i => Fin.sum_univ_eq_sum_range (fun k => entry false i k * y k) 256))
  · refine spec_mono (forward_spec h.below) fun r hr => Each.of_below (hr.congr (funext fun i => ?_))
    exact Fin.sum_univ_eq_sum_range (fun k => entry true i k * y k) 256
theorem transform_spec (hn : 256 ∣ n) (h : Each Word s.val n y) (up : Bool) :
    maps.transform s up ⦃ r => Each Word r.val n fun i => ∑ k ∈ range 256, entry up (i % 256) k * y (256 * (i / 256) + k) ⦄ := by
  have N := n_val; have le : n ≤ Usize.max := h.1 ▸ s.property
  unfold maps.transform maps.transform_loop
  refine spec_bind (Usize.div_spec _ (by omega)) fun m hm => ?_
  replace hm : m.val = n / 256 := by simpa [h.1, N] using hm
  refine range_loop _ (n / 256) (fun b (x : Slice U64 × Bool) => x.2 = up ∧ Each Word x.1.val n fun i =>
    if i < 256 * b then ∑ k ∈ range 256, entry up (i % 256) k * y (256 * (i / 256) + k) else y i) _ _ _ hm (by simp)
    ⟨rfl, by simpa⟩ ?_ ?_
  · rintro b it it' ⟨x, _⟩ hb e ⟨rfl, hx⟩
    have key {k : Slice U64 → Result (Slice U64)} {up : Bool} (hk : ∀ s, k s = if up then moulin_core.ntt.forward s else
        moulin_core.ntt.inverse s) (hx : Each Word x.val n fun i => if i < 256 * b.val then
          ∑ k ∈ range 256, entry up (i % 256) k * y (256 * (i / 256) + k) else y i) : (do
        let i ← moulin_core.ntt.N * b
        let i1 ← moulin_core.ntt.N * b
        let i2 ← i1 + moulin_core.ntt.N
        let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) x ⟨i, i2⟩
        let s1 ← k s
        ok (ControlFlow.cont (it', back s1, up) : ControlFlow _ (Slice U64))) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.2 = up ∧
          Each Word s'.1.val n fun i => if i < 256 * (b.val + 1) then
            ∑ k ∈ range 256, entry up (i % 256) k * y (256 * (i / 256) + k) else y i ⦄ := by
      refine spec_bind (Usize.mul_spec (by rw [N]; omega)) fun i e1 => ?_
      refine spec_bind (Usize.mul_spec (by rw [N]; omega)) fun i1 e2 => ?_
      refine spec_bind (Usize.add_spec (by rw [e2, N]; omega)) fun i2 e3 => ?_
      rw [N] at e1 e2 e3
      refine spec_bind (hx.run (m := 256) (by omega) (by omega)) ?_
      rintro ⟨u, back⟩ ⟨hu, hback⟩
      dsimp only at hu hback
      refine spec_bind (hk u ▸ block_spec hu up) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [hback]
      refine hx.setSlice (by omega) hr (fun j hj => ?_) fun j _ c => if_congr (by omega) rfl rfl
      rw [if_pos (by omega), show (i.val + j) % 256 = j by omega, show 256 * ((i.val + j) / 256) = i.val by omega]
      exact sum_congr rfl fun k _ => by rw [if_neg (by omega)]
    simp only [maps.transform_loop.body, e, bind_tc_ok]
    split
    · rename_i c; subst c; exact key (up := true) (fun _ => rfl) hx
    · rename_i c; obtain rfl := Bool.eq_false_iff.2 c; exact key (up := false) (fun _ => rfl) hx
  · rintro it ⟨x, _⟩ e ⟨-, hx⟩
    simp only [maps.transform_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by omega)⟩

omit X in
theorem reverse_block {c : U64} {z : Fp} (hc : Word c z) {b half : Usize} (hh : half.val = 128) (hb : 256 * b.val + 256 ≤ n)
    (h : Each Word s.val n y) : maps.reverse_and_scale_loop0_loop0 ⟨0#usize, half⟩ s c b ⦃ r =>
      Each Word r.val n fun i => if i / 256 = b.val then y (256 * b.val + (255 - i % 256)) * z else y i ⦄ := by
  have N := n_val; have le : n ≤ Usize.max := h.1 ▸ s.property
  unfold maps.reverse_and_scale_loop0_loop0
  refine range_loop _ 128 (fun k (x : Slice U64) => Each Word x.val n fun i =>
    if i / 256 = b.val ∧ (i % 256 < k ∨ 255 - i % 256 < k) then y (256 * b.val + (255 - i % 256)) * z else y i) _ _ _ hh (by simp)
    (by simpa) ?_ ?_
  · intro k it it' x hk e hx
    simp only [maps.reverse_and_scale_loop0_loop0.body, e, bind_tc_ok]
    have m : moulin_core.ntt.N * b ⦃ i => i.val = 256 * b.val ⦄ :=
      spec_mono (Usize.mul_spec (by rw [N]; omega)) fun i hi => by rw [hi, N]
    refine spec_bind m fun i e1 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i1 e2 => ?_
    refine spec_bind (hx.read (by omega)) fun low hlow => ?_
    refine spec_bind m fun i2 e3 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i3 e4 => ?_
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i4 e5 => ?_
    replace e5 : i4.val = 256 * b.val + 255 := by have := e5.1; simp at this; omega
    refine spec_bind (Usize.sub_spec (by omega)) fun i5 e6 => ?_
    refine spec_bind (hx.read (by omega)) fun high hhigh => ?_
    simp only [if_neg (show ¬ (i1.val / 256 = b.val ∧ (i1.val % 256 < k.val ∨ 255 - i1.val % 256 < k.val)) by omega)] at hlow
    simp only [if_neg (show ¬ (i5.val / 256 = b.val ∧ (i5.val % 256 < k.val ∨ 255 - i5.val % 256 < k.val)) by omega)] at hhigh
    refine spec_bind (fp_mul hhigh hc) fun f hf => ?_
    refine spec_bind m fun i6 e7 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i7 e8 => ?_
    refine spec_bind (hx.write (y := fun i => if i / 256 = b.val ∧ (i % 256 < k.val + 1 ∨ 255 - i % 256 < k.val) then
      y (256 * b.val + (255 - i % 256)) * z else y i) (by omega) (hf.congr ?_) fun j _ c => if_congr (by omega) rfl rfl) fun x1 hx1 => ?_
    · rw [if_pos (by omega)]; congr 2; omega
    refine spec_bind (fp_mul hlow hc) fun f1 hf1 => ?_
    refine spec_bind m fun i8 e9 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i9 e10 => ?_
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i10 e11 => ?_
    replace e11 : i10.val = 256 * b.val + 255 := by have := e11.1; simp at this; omega
    refine spec_bind (Usize.sub_spec (by omega)) fun i11 e12 => ?_
    refine spec_bind (hx1.write (by omega) (hf1.congr ?_) fun j _ c => if_congr (by omega) rfl rfl) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr⟩
    rw [if_pos (by omega)]; congr 2; omega
  · intro it x e hx
    simp only [maps.reverse_and_scale_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => if_congr (by omega) rfl rfl⟩
omit X in
theorem reverse_spec {c : U64} {z : Fp} (hc : Word c z) (hn : 256 ∣ n) (h : Each Word s.val n y) :
    maps.reverse_and_scale s c ⦃ r => Each Word r.val n fun i => y (256 * (i / 256) + (255 - i % 256)) * z ⦄ := by
  have N := n_val
  unfold maps.reverse_and_scale maps.reverse_and_scale_loop0
  refine spec_bind (Usize.div_spec _ (by omega)) fun m hm => ?_
  replace hm : m.val = n / 256 := by simpa [h.1, N] using hm
  refine range_loop _ (n / 256) (fun b (x : Slice U64) => Each Word x.val n fun i =>
    if i < 256 * b then y (256 * (i / 256) + (255 - i % 256)) * z else y i) _ _ _ hm (by simp) (by simpa) ?_ ?_
  · intro b it it' x hb e hx
    simp only [maps.reverse_and_scale_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec _ (by simp)) fun half hh => ?_
    refine spec_bind (reverse_block hc (by simpa [N] using hh) (by omega) hx) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr.congr fun i _ => ?_⟩
    split
    · rename_i c; rw [if_neg (by omega), if_pos (by omega), c]
    · exact if_congr (by omega) rfl rfl
  · intro it x e hx
    simp only [maps.reverse_and_scale_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => if_pos (by omega)⟩
omit X in
/-- The roots come in inverse pairs. -/
theorem psi_turn {i j : ℕ} (hi : i < 256) : psi⁻¹ ^ ((2 * i + 1) * j) = psi ^ ((2 * (255 - i) + 1) * j) := by
  rw [inv_pow, inv_eq_iff_eq_inv, eq_comm]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, ← add_mul, show 2 * (255 - i) + 1 + (2 * i + 1) = 512 by omega, pow_mul, psi_full, one_pow]
end Refine.MoulinUnaided.Prog.Maps
