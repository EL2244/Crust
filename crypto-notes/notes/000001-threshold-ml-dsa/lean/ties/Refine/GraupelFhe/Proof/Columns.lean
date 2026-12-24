import Refine.GraupelFhe.Proof.Each
/-! # Products of the lock's matrices with columns, on one limb -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {i : ℕ} {L : opening.Limb} {ψ : ZMod (prime i)}

theorem column_eq : opening.COLUMN = .ok 240#usize ∧ opening.LOCK_KEY_LEN = .ok 960#usize := by
  have h : opening.LOCK_KEY_LEN = .ok 960#usize := by
    unfold opening.LOCK_KEY_LEN opening.STRIDE
    obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 60#usize) (y := 16#usize) (by scalar_tac))
    rw [e]; congr 1; scalar_tac
  refine ⟨?_, h⟩
  unfold opening.COLUMN; rw [h, bind_tc_ok]
  obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.div_spec 960#usize (y := 4#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac

theorem multiplier_spec (hK : IsKernel L.row ψ []) (out : Slice U32) (a : Slice I64) (scale : U64) (A : ℕ → ℤ)
    (ho : out.val.length = 256) (hl : 256 ≤ a.val.length) (ha : ∀ k < 256, a.val[k]!.val = A k ∧ |A k| < 2 ^ 62) :
    opening.Limb.multiplier L out a scale ⦃ r => Res r.val 256 fun s =>
      (2 ^ 32 * scale.val * L.crt.val : ZMod (prime i)) * rowValue ψ (fun k => (A k : ZMod (prime i))) s ⦄ := by
  unfold opening.Limb.multiplier
  have b1 := hK.large
  have b2 := hK.small
  step with Portable.p_spec hK.toIsModulus as ⟨p, hp⟩
  step with reduce_slice_spec out a p (by omega) (by omega) (by omega) (fun k hk => (ha k (by omega)).1 ▸ (ha k (by omega)).2)
    as ⟨o1, h1⟩
  have h1' : Res (p := prime i) o1.val 256 fun k => (A k : ZMod (prime i)) := by
    rw [ho] at h1; exact Res.congr (hp ▸ h1) fun k hk => by rw [(ha k hk).1]
  step with Portable.ntt_row hK o1 _ h1' as ⟨o2, h2⟩
  step with Portable.r_spec hK.toIsModulus as ⟨R, hR⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_mono (Portable.smul_spec hK.toIsModulus o2 i3 _ _ h2) fun _ h => h.congr fun k _ => ?_
  rw [e3, e2, e1, hp]; simp only [ZMod.natCast_mod, Nat.cast_mul, val_two32 hR]

theorem multipliers_spec (hK : IsKernel L.row ψ []) (out : Slice U32) (a : Slice (alloc.vec.Vec (alloc.vec.Vec I64)))
    (scale : Slice U64) (cnt : ℕ) (A : ℕ → ℕ → ℤ) (ho : out.val.length = 256 * cnt)
    (ha : ∀ x < cnt, 0 < scale.val.length ∧ x / scale.val.length < a.val.length ∧
      x % scale.val.length < a.val[x / scale.val.length]!.val.length ∧
      256 ≤ (a.val[x / scale.val.length]!.val[x % scale.val.length]!).val.length ∧ ∀ k < 256,
        (a.val[x / scale.val.length]!.val[x % scale.val.length]!).val[k]!.val = A x k ∧ |A x k| < 2 ^ 62) :
    opening.Limb.multipliers L out a scale ⦃ r => r.val.length = 256 * cnt ∧ ∀ x < cnt, Res (chunk 256 x r.val) 256 fun s =>
      (2 ^ 32 * scale.val[x % scale.val.length]!.val * L.crt.val : ZMod (prime i)) *
        rowValue ψ (fun k => (A x k : ZMod (prime i))) s ⦄ := by
  unfold opening.Limb.multipliers opening.Limb.multipliers_loop
  simp only [row_eq]
  step as ⟨m, em⟩
  have hm : m.val = cnt := by scalar_tac
  refine Rust.index_loop _ (fun k (y : Slice U32) => Chunks 256 k (fun x t => Res t 256 fun s =>
      (2 ^ 32 * scale.val[x % scale.val.length]!.val * L.crt.val : ZMod (prime i)) *
        rowValue ψ (fun k => (A x k : ZMod (prime i))) s) y.val out.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro x it it' y hi e hy
    have hyl : y.val.length = 256 * cnt := hy.1.trans ho
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha x (by omega)
    have hc : scale.len.val = scale.val.length := by simp
    have := Nat.mod_lt x.val a0
    simp only [opening.Limb.multipliers_loop.body, e, bind_tc_ok, row_eq]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with chunk_mut (w := 256) (j := x.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i4, e4⟩
    rw [hc] at e4
    step with slice_at as ⟨v, ev⟩
    step as ⟨i5, e5⟩
    rw [hc] at e5
    rw [← e4, ← ev, ← e5] at a2 a3 a4
    step with vec_at as ⟨v1, ev1⟩
    step as ⟨i6, e6⟩
    rw [hc] at e6
    step with slice_at as ⟨k, ek⟩
    rw [← ev1, ← deref_val] at a3 a4
    have l1 : s.val.length = 256 := by rw [hs]; exact chunk_length (by omega)
    step with multiplier_spec hK s _ k (A x) l1 a3 a4 as ⟨s2, h2⟩
    exact ⟨_, rfl, hy.step (hbk s2 h2.1) (by rw [ek, e6] at h2; exact h2)⟩
  · intro it it' y e hy
    simp only [opening.Limb.multipliers_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hm ▸ hy.2.1⟩

theorem columns_spec (hK : IsKernel L.row ψ []) (x : Slice U32) (vectors : Slice Words) (at' : Usize) (cnt : ℕ)
    (g : ℕ → ℕ → ZMod (prime i)) (hx : x.val = List.replicate (256 * cnt) 0#u32) (hc : cnt ≤ 4 * vectors.val.length)
    (hv : ∀ j, ∀ h : j < vectors.val.length, at'.val + 960 ≤ vectors.val[j].val.val.length ∧
      ∀ k < 960, vectors.val[j].val.val[at'.val + k]!.val = (g j k).val) :
    opening.Limb.columns L x vectors at' ⦃ r => r.val.length = 256 * cnt ∧ ∀ c < cnt, Res (chunk 256 c r.val) 256
      (rowValue ψ fun e => if e < 240 then g (c / 4) (240 * (c % 4) + e) else 0) ⦄ := by
  unfold opening.Limb.columns opening.Limb.columns_loop
  simp only [row_eq]
  have ho : x.val.length = 256 * cnt := by rw [hx, List.length_replicate]
  step as ⟨m, em⟩
  have hm : m.val = cnt := by scalar_tac
  refine Rust.index_loop _ (fun k (y : Slice U32) => Chunks 256 k (fun c t => Res t 256
      (rowValue ψ fun e => if e < 240 then g (c / 4) (240 * (c % 4) + e) else 0)) y.val x.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro c it it' y hi e hy
    have hyl : y.val.length = 256 * cnt := hy.1.trans ho
    obtain ⟨v1, v2⟩ := hv (c.val / 4) (by omega)
    have v3 := vectors.val[c.val / 4].val.slice.property
    have v4 : at'.val + 960 ≤ Usize.max := le_trans v1 v3
    simp only [opening.Limb.columns_loop.body, e, bind_tc_ok, row_eq, column_eq.1, zz_ref]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨fr, ef⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i6, e6⟩
    step as ⟨s, bk, hs, hs', hbk⟩
    step as ⟨i7, e7⟩
    step as ⟨z, ez⟩
    have hz : z = vectors.val[c.val / 4] := by rw [ez]; congr 1
    rw [← hz] at v1 v2
    step as ⟨i9, e9⟩
    step with vec_part_read as ⟨s1, h1⟩
    have r1 : Res s1.val 240 fun e => g (c / 4) (240 * (c % 4) + e) := by
      rw [h1, show i9.val - fr.val = 240 by omega]
      refine ⟨by rw [List.length_take, List.length_drop]; omega, fun k hk => ?_⟩
      rw [← v2 _ (by omega), show at'.val + (240 * (c.val % 4) + k) = fr.val + k by omega]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_drop]
    have r2 := r1.1
    step as ⟨s2, h2⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have p1 : Put 256 c.val (bk s2).val y.val ((List.replicate 256 0#u32).setSlice! 0 s1.val) := by
      rw [hbk, h2, Slice.setSlice!_val, e3, Nat.mul_comm, ← chunk_replicate (n := 256 * cnt) (j := c.val) (by omega), ← hx,
        ← hy.2.2 _ le_rfl]
      exact put_head (by omega) (by omega)
    have p2 := p1.1
    step with chunk_mut (w := 256) (j := c.val) as ⟨s3, bk1, hs3, hbk1⟩
    have r3 : Res s3.val 256 fun e => if e < 240 then g (c / 4) (240 * (c % 4) + e) else 0 := by
      rw [hs3, p1.2.1]; exact res_head r1 (by omega)
    step with Portable.ntt_row hK s3 _ r3 as ⟨s4, h4⟩
    exact ⟨_, rfl, hy.step (p1.trans (hbk1 s4 h4.1)) h4⟩
  · intro it it' y e hy
    simp only [opening.Limb.columns_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hm ▸ hy.2.1⟩

theorem multiply_row_spec (hK : IsKernel L.row ψ []) (out values x : Slice U32) (columns : Usize)
    (V X : ℕ → ℕ → ZMod (prime i)) (F : ℕ → ZMod (prime i)) (ho : out.val = List.replicate 256 0#u32)
    (hv : 256 * columns.val ≤ values.val.length ∧ ∀ c < columns.val, ∀ s < 256, values.val[256 * c + s]!.val = (V c s).val)
    (hx : 256 * columns.val ≤ x.val.length ∧ ∀ c < columns.val, ∀ s < 256, x.val[256 * c + s]!.val = (X c s).val)
    (hF : ∀ s < 256, ∑ c ∈ range columns.val, V c s * X c s * (2 ^ 32)⁻¹ = rowValue ψ F s) :
    opening.Limb.multiply_row L out values x columns ⦃ r => Res r.val 256 F ⦄ := by
  unfold opening.Limb.multiply_row opening.Limb.multiply_row_loop
  apply spec_bind (Pₘ := fun o : opening.Limb × Slice U32 => o.1 = L ∧ Res o.2.val 256 (rowValue ψ F))
  · refine Rust.index_loop _ (fun k (y : Slice U32) => Res y.val 256 fun s => ∑ c ∈ range k, V c s * X c s * (2 ^ 32)⁻¹)
      _ _ _ _ (by simp) (ho ▸ (res_zeros 256).congr (by simp)) ?_ ?_
    · intro c it it' y hi e hy
      have v1 := hv.1
      have x1 := hx.1
      simp only [opening.Limb.multiply_row_loop.body, e, bind_tc_ok, row_eq]
      step as ⟨i1, e1⟩
      step with from_read as ⟨s, hs⟩
      step as ⟨i2, e2⟩
      step with from_read as ⟨s1, hs1⟩
      have p1 : Pre s.val 256 (V c) := by rw [hs, e1, Nat.mul_comm]; exact pre_drop (by omega) (hv.2 c hi)
      have p2 : Pre s1.val 256 (X c) := by rw [hs1, e2, Nat.mul_comm]; exact pre_drop (by omega) (hx.2 c hi)
      step with Portable.mac_spec hK.toIsModulus y s s1 256 _ _ _ hy p1 p2 as ⟨o, h⟩
      exact ⟨_, rfl, h.congr fun k _ => by rw [sum_range_succ]⟩
    · intro it it' y e hy
      simp only [opening.Limb.multiply_row_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, hy.congr hF⟩
  · rintro ⟨_, o⟩ ⟨rfl, h⟩
    exact spec_mono (Portable.intt_row hK o 1#u64 F h) fun _ h => h.congr fun k _ => by simp

theorem multiply_rows_spec (hK : IsKernel L.row ψ []) (out values x : Slice U32) (columns : Usize) (rows : ℕ)
    (V : ℕ → ℕ → ℕ → ZMod (prime i)) (X F : ℕ → ℕ → ZMod (prime i)) (ho : out.val = List.replicate (256 * rows) 0#u32)
    (hc : columns.val ≤ 32) (hr : rows ≤ 64)
    (hv : 256 * (rows * columns.val) ≤ values.val.length ∧ ∀ r < rows, ∀ c < columns.val, ∀ s < 256,
      values.val[256 * (r * columns.val + c) + s]!.val = (V r c s).val)
    (hx : 256 * columns.val ≤ x.val.length ∧ ∀ c < columns.val, ∀ s < 256, x.val[256 * c + s]!.val = (X c s).val)
    (hF : ∀ r < rows, ∀ s < 256, ∑ c ∈ range columns.val, V r c s * X c s * (2 ^ 32)⁻¹ = rowValue ψ (F r) s) :
    opening.Limb.multiply_rows L out values x columns ⦃ o => Res o.val (256 * rows) fun π => F (π / 256) (π % 256) ⦄ := by
  unfold opening.Limb.multiply_rows opening.Limb.multiply_rows_loop
  simp only [row_eq]
  have hol : out.val.length = 256 * rows := by rw [ho, List.length_replicate]
  step as ⟨m, em⟩
  have hm : m.val = rows := by scalar_tac
  refine Rust.index_loop _ (fun k (y : Slice U32) => Chunks 256 k (fun r t => Res t 256 (F r)) y.val out.val)
    _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro r it it' y hi e hy
    have hyl : y.val.length = 256 * rows := hy.1.trans hol
    have hr' : r.val < rows := by omega
    have v1 := hv.1
    have v2 : (r.val + 1) * columns.val ≤ rows * columns.val := Nat.mul_le_mul_right _ hr'
    rw [Nat.add_mul] at v2
    simp only [opening.Limb.multiply_rows_loop.body, e, bind_tc_ok, row_eq]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with chunk_mut (w := 256) (j := r.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i4, e4⟩
    have v3 : r.val * i4.val = 256 * (r.val * columns.val) := by rw [e4]; ring
    step as ⟨i5, e5⟩
    step with from_read as ⟨s1, hs1⟩
    have h0 : s.val = List.replicate 256 0#u32 := by rw [hs, hy.2.2 _ le_rfl, ho, chunk_replicate (by omega)]
    have h1 : 256 * columns.val ≤ s1.val.length ∧ ∀ c < columns.val, ∀ s < 256, s1.val[256 * c + s]!.val = (V r c s).val := by
      rw [hs1, e5, v3]
      refine ⟨by rw [List.length_drop]; omega, fun c hc s hs => ?_⟩
      rw [← hv.2 r hr' c hc s hs, show 256 * (r.val * columns.val + c) + s = 256 * (r.val * columns.val) + (256 * c + s) by ring]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    step with multiply_row_spec hK s s1 x columns (V r) X (F r) h0 h1 hx (hF r hr') as ⟨s2, h2⟩
    exact ⟨_, rfl, hy.step (hbk s2 h2.1) h2⟩
  · intro it it' y e hy
    simp only [opening.Limb.multiply_rows_loop.body, e, bind_tc_ok]
    refine ⟨y, rfl, res_of_rows (hy.1.trans hol) fun r hr => (hy.2.1 r (by omega)).congr fun j hj => ?_⟩
    rw [show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega]

theorem read_limb_spec (out all : Slice U32) (ho : out.val.length = 960) (ha : all.val.length = 15360) :
    opening.read_limb out all ⦃ r => r.val.length = 960 ∧ ∀ n < 960, r.val[n]! = all.val[256 * (n / 16) + n % 16]! ⦄ := by
  unfold opening.read_limb opening.read_limb_loop
  have hs : opening.STRIDE = 16#usize := by unfold opening.STRIDE; rfl
  simp only [column_eq.2, bind_tc_ok, hs]
  step as ⟨m, em⟩
  refine Rust.index_loop _ (fun k (y : Slice U32) => Chunks 16 k (fun r t => ∀ j < 16, t[j]! = all.val[256 * r + j]!) y.val out.val)
    _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro r it it' y hi e hy
    have hyl : y.val.length = 960 := hy.1.trans ho
    have hr : r.val < 60 := by scalar_tac
    simp only [opening.read_limb_loop.body, e, bind_tc_ok, hs, opening.placed, row_eq, bind_assoc]
    step as ⟨a, ea⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨fr, ef⟩
    step as ⟨i3, e3⟩
    step with chunk_mut (w := 16) (j := r.val) as ⟨s, bk, h1, hbk⟩
    step as ⟨i4, e4⟩
    step with part_read as ⟨s1, h2⟩
    have l1 : s.val.length = 16 := by rw [h1]; exact chunk_length (by omega)
    have l2 : s1.val.length = 16 := by rw [h2, List.length_take, List.length_drop]; omega
    step as ⟨s2, h3⟩
    refine ⟨_, rfl, hy.step (hbk s2 (h3 ▸ l2)) fun j hj => ?_⟩
    rw [h3, h2, show i4.val - fr.val = 16 by omega, show fr.val = 256 * r.val by omega]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop]
  · intro it it' y e hy
    simp only [opening.read_limb_loop.body, e, bind_tc_ok]
    refine ⟨y, rfl, hy.1.trans ho, fun n hn => ?_⟩
    rw [← hy.2.1 (n / 16) (by scalar_tac) (n % 16) (by omega), chunk_get _ (by omega), Nat.div_add_mod]

end Refine.GraupelFhe
