import Refine.SeedEngine.Proof.Kernels.Narrow
/-! # Cells of numbers of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kernels
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Gr
open Roots (set_same set_other sget)

theorem byte_at (x : U64) {j : ℕ} (hj : j < 8) : ((core.num.U64.to_le_bytes x).val[j]!).val = x.val / 256 ^ j % 256 := by
  have l : j < (core.num.U64.to_le_bytes x).val.length := by simpa using hj
  rw [getElem!_pos _ j l, ← bytes_getD l, u64_to_le]
  simp [le, hj]

theorem quarters_spec (w : Array U64 4#usize) :
    draw.kernels.quarters w ⦃ r => ∀ i < 16, (r.val[i]!).val = (w.val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 ⦄ := by
  unfold draw.kernels.quarters draw.kernels.quarters_loop0 draw.kernels.quarters_loop1
  refine spec_bind (index_loop _ (fun k (r : Array U8 32#usize) => ∀ j < 8 * k, (r.val[j]!).val = (w.val[j / 8]!).val / 256 ^ (j % 8) % 256)
    (fun r => ∀ j < 32, (r.val[j]!).val = (w.val[j / 8]!).val / 256 ^ (j % 8) % 256) _ _ _ (by simp) (by simp) ?_ ?_) fun b p => ?_
  · rintro i it it' y hi nx p
    have hi : i.val < 4 := hi
    have yl : y.val.length = 32 := y.property
    simp only [draw.kernels.quarters_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget w i hi, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨u, back, hu, ul, hback⟩
    have bl : (core.num.U64.to_le_bytes w.val[i.val]!).val.length = 8 := (core.num.U64.to_le_bytes _).property
    have : u.length = (core.num.U64.to_le_bytes w.val[i.val]!).to_slice.length := by rw [ul]; simp; omega
    step as ⟨v, hv⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hback, hv, Array.val_to_slice, write_at (by omega), bl]
    split
    · rw [byte_at _ (by omega), show j / 8 = i.val by omega, show j % 8 = j - i1.val by omega]
    · exact p j (by omega)
  · rintro it it' y nx p
    simp only [draw.kernels.quarters_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
  have := side_val
  refine spec_mono (fill_loop _ (fun i (v : U16) => v.val = (w.val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16) _ _ _ (by simp) (by show _ ≤ 16; omega) ?_ ?_)
    fun r q i hi => q.1 i (by simp) (by omega)
  · rintro i it it' y - hi nx - -
    simp only [draw.kernels.quarters_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i1, h1⟩
    simp only [aget b i1 (by show _ < 32; omega), bind_tc_ok]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    simp only [aget b i4 (by show _ < 32; omega), aset y i _ (by show _ < 16; omega), bind_tc_ok, spec_ok]
    refine ⟨_, ?_, rfl⟩
    rw [u16_from_le]
    show number (bytes [b.val[i1.val]!, b.val[i4.val]!]) = _
    rw [bytes_cons, bytes_cons, number_cons, number_cons, byte_val, byte_val, p _ (by omega), p _ (by omega), show i1.val / 8 = i.val / 4 by omega,
      show i4.val / 8 = i.val / 4 by omega, show i4.val % 8 = 2 * (i.val % 4) + 1 by omega, show i1.val % 8 = 2 * (i.val % 4) by omega, pow_succ,
      ← Nat.div_div_eq_div_mul, show 2 ^ (16 * (i.val % 4)) = 256 ^ (2 * (i.val % 4)) by rw [pow_mul, pow_mul]; rfl]
    simp only [bytes_nil, number, List.map_nil, Nat.ofDigits_nil]
    omega
  · rintro it it' y nx
    simp only [draw.kernels.quarters_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

/-- v holds the first k digits of 16 bits. -/
def Packed (k v : ℕ) (f : ℕ → ℕ) : Prop := v < 2 ^ (16 * k) ∧ ∀ t < k, v / 2 ^ (16 * t) % 2 ^ 16 = f t
theorem Packed.next {k : ℕ} {f : ℕ → ℕ} {x y u : U64} {s : Usize} (h : Packed k x.val f) (hk : k < 4) (hf : u.val = f k) (lt : f k < 2 ^ 16)
    (hs : s.val = 16 * k) (hy : y.val = u.val <<< s.val % U64.size) : Packed (k + 1) (x ||| y).val f := by
  have hy : y.val = f k * 2 ^ (16 * k) := by
    rw [hy, hs, hf, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    interval_cases k <;> omega
  rw [Scalar.or_high h.1 hy]
  obtain ⟨h1, h2⟩ := h
  refine ⟨by interval_cases k <;> omega, fun t ht => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with l | rfl
  · rw [← h2 t l]
    interval_cases k <;> interval_cases t <;> omega
  · interval_cases t <;> omega

theorem cell_spec (x : Array U64 16#usize) : draw.kernels.cell x ⦃ r => IsCell r ∧ r.all = x ⦄ := by
  unfold draw.kernels.cell draw.kernels.cell_loop0
  let I (k : ℕ → ℕ) (s : Array U64 4#usize × Array U64 4#usize) : Prop := ∀ i < 4,
    Packed (k i) (s.1.val[i]!).val (fun t => (x.val[4 * t + i]!).val % 2 ^ 16) ∧ Packed (k i) (s.2.val[i]!).val fun t => (x.val[4 * t + i]!).val / 2 ^ 32 % 2 ^ 16
  refine spec_bind (index_loop _ (fun k => I fun _ => k) (I fun _ => 4) _ _ _ (by simp)
    (fun i _ => by simp only [Packed, repeat_zero]; simp) ?_ ?_) ?_
  · rintro k it it' ⟨lo, hi⟩ hk nx p
    have hk : k.val < 4 := hk
    simp only [draw.kernels.cell_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := I fun _ => k.val + 1) ?_ fun ⟨_, _⟩ q => (spec_ok _).2 ⟨_, rfl, q⟩
    unfold draw.kernels.cell_loop0_loop0
    refine index_loop _ (fun j => I fun i => if i < j then k.val + 1 else k.val) _ _ _ _ (by simp) (by simpa using p) ?_ ?_
    · rintro j it it' ⟨lo, hi⟩ hj nx p
      have hj : j.val < 4 := hj
      have pj := p j.val hj
      simp only [lt_irrefl, if_false] at pj
      simp only [draw.kernels.cell_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget lo j hj, aget hi j hj, lift]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      simp only [aget x i2 (by show _ < 16; omega), bind_tc_ok]
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      simp only [aset lo j _ hj, bind_tc_ok]
      step as ⟨i9, h9⟩
      step as ⟨i10, h10⟩
      simp only [aget x i10 (by show _ < 16; omega), bind_tc_ok]
      step as ⟨i12, h12⟩
      step as ⟨i14, h14⟩
      step as ⟨i15, h15⟩
      simp only [aset hi j _ hj, bind_tc_ok, spec_ok]
      have mask : (65535#u64 : U64).val = 2 ^ 16 - 1 := rfl
      refine ⟨_, rfl, fun i h4 => ?_⟩
      simp only [aset_at lo j _ hj, aset_at hi j _ hj]
      by_cases c : i = j.val
      · subst c
        simp only [if_true, Nat.lt_succ_self]
        exact ⟨pj.1.next hk (by rw [Scalar.and_low mask, h2, h1]) (Nat.mod_lt _ (by norm_num)) h5 h6,
          pj.2.next hk (by rw [Scalar.and_low mask, h12, h10, h9, Nat.shiftRight_eq_div_pow]) (Nat.mod_lt _ (by norm_num)) h14 h15⟩
      · simp only [c, if_false, show i < j.val + 1 ↔ i < j.val by omega]
        exact p i h4
    · rintro it it' ⟨lo, hi⟩ nx p
      simp only [draw.kernels.cell_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, fun i h4 => ?_⟩
      have := p i h4
      beta_reduce at this
      rwa [if_pos (show i < (4#usize : Usize).val from h4)] at this
  · rintro it it' ⟨lo, hi⟩ nx p
    simp only [draw.kernels.cell_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
  rintro ⟨lo, hi⟩ p
  refine spec_bind (quarters_spec hi) fun a ha => spec_bind (quarters_spec lo) fun b hb => (spec_ok _).2 ⟨fun l hl => ?_, rfl⟩
  have e : quarter l < 16 ∧ quarter l / 4 = l % 4 ∧ quarter l % 4 = l / 4 := by unfold quarter; omega
  have := p (l % 4) (by omega)
  simp only [nats_at]
  rw [ha _ e.1, hb _ e.1, e.2.1, e.2.2, this.1.2 _ (show l / 4 < 4 by omega), this.2.2 _ (show l / 4 < 4 by omega)]
  simp only [Nat.div_add_mod, and_self]

theorem smut {α : Type} [Inhabited α] (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i = ok (v.val[i.val]!, v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (Slice.index_mut_usize_spec v i h)
  rw [e, getElem!_pos]

theorem split_spec (cells : Slice (Array draw.kernels.Cell 8#usize)) (count g : Usize) (x : Slice U64) (hg : g.val < 8)
    (hc : (count.val + 15) / 16 ≤ cells.val.length) (hx : 16 * ((count.val + 15) / 16) ≤ x.val.length) : draw.kernels.split cells g x count ⦃ r =>
      r.val.length = cells.val.length ∧ ∀ b < cells.val.length, ∀ k < 8, if b < (count.val + 15) / 16 ∧ k = g.val then
        IsCell r.val[b]!.val[k]! ∧ r.val[b]!.val[k]!.all.val = (x.val.drop (16 * b)).take 16 else r.val[b]!.val[k]! = cells.val[b]!.val[k]! ⦄ := by
  obtain ⟨all, rest, e, al, ap⟩ := chunks_spec 16#usize (by simp) x
  have al : all.val.length = x.val.length / 16 := al
  have := side_val
  unfold draw.kernels.split draw.kernels.split_blocks draw.kernels.split_blocks_loop
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨n, hn⟩
  have hn : n.val = (count.val + 15) / 16 := by rw [hn, this]; rfl
  refine spec_mono (each_loop _ (fun b (v : Array draw.kernels.Cell 8#usize) => ∀ k < 8, if k = g.val then
    IsCell v.val[k]! ∧ v.val[k]!.all.val = (x.val.drop (16 * b)).take 16 else v.val[k]! = cells.val[b]!.val[k]!) _ _ (by omega) ?_ ?_)
    fun r ⟨l, p, q⟩ => ⟨l, fun b hb k hk => ?_⟩
  · rintro b it it' y hb nx l e
    simp only [draw.kernels.split_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget all b (by omega), smut y b (by omega)]
    refine spec_bind (cell_spec _) fun c ⟨c1, c2⟩ => ?_
    simp only [aset y.val[b.val]! g c hg, bind_tc_ok, spec_ok]
    refine ⟨_, fun k _ => ?_, rfl⟩
    rw [aset_at _ _ _ hg]
    split
    · exact ⟨c1, by rw [c2, ap _ (by omega)]; rfl⟩
    · rw [e]
  · rintro it it' y nx
    simp only [draw.kernels.split_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · by_cases c : b < n.val
    · have := p b c k hk
      simpa only [← hn, c, true_and] using this
    · rw [if_neg (by omega), q b (by omega)]

end Refine.SeedEngine.Proof.Kernels
