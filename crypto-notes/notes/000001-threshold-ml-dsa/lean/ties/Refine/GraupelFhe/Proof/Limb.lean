import Refine.GraupelFhe.Proof.Transform
import Refine.GraupelFhe.Proof.Helpers
/-! # The methods of one limb -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {i : ℕ} {L : opening.Limb}

theorem val_two32 {p : ℕ} {r : U64} (h : r.val = 2 ^ 32 % p) : (r.val : ZMod p) = 2 ^ 32 := by
  rw [h, ZMod.natCast_mod]; norm_num
/-- Slot s of the common order is a slot of the own order. -/
theorem slot_own {ψ z u : ZMod (prime i)} {rows : List Usize} {order : Array U8 256#usize} (hr : RowOrder i z u rows)
    (ho : EntryOrder i ψ order) (c : ℕ → ZMod (prime i)) {r j : ℕ} (h : r < 60) (hj : j < 256) :
    wholeValue ψ z u c (256 * rows[r]!.val + order.val[j]!.val) = slotOf i (256 * r + j) c := by
  have := order.val[j]!.hBounds
  have hb : order.val[j]!.val < 256 := by scalar_tac
  obtain ⟨h1, h2, h3⟩ := hr.2.1 r h
  rw [slotOf_eq, wholeValue, wholeValue, show (256 * rows[r]!.val + order.val[j]!.val) % 256 = order.val[j]!.val by omega,
    show (256 * rows[r]!.val + order.val[j]!.val) / 2560 = rows[r]!.val / 10 by omega,
    show (256 * rows[r]!.val + order.val[j]!.val) / 256 % 10 = rows[r]!.val % 10 by omega, ho.1 j hj, h2, h3,
    show (256 * r + j) % 256 = j by omega, show (256 * r + j) / 2560 = r / 10 by omega,
    show (256 * r + j) / 256 % 10 = r % 10 by omega]
theorem onto_of_inj {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < n) (hi : ∀ j < n, ∀ j' < n, f j = f j' → j = j') :
    ∀ k < n, ∃ j < n, f j = k := fun k hk => by
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := fun j : Fin n => (⟨f j, hf j j.isLt⟩ : Fin n))
    (fun j j' e => Fin.ext (hi j j.isLt j' j'.isLt (congrArg Fin.val e))) ⟨k, hk⟩
  exact ⟨j, j.isLt, congrArg Fin.val e⟩
/-- Each slot of the own order is reached. -/
theorem own_onto {ψ z u : ZMod (prime i)} {rows : List Usize} {order : Array U8 256#usize} (hr : RowOrder i z u rows)
    (ho : EntryOrder i ψ order) {s : ℕ} (hs : s < 15360) :
    ∃ r < 60, ∃ j < 256, s = 256 * rows[r]!.val + order.val[j]!.val := by
  obtain ⟨r, h1, e1⟩ := onto_of_inj (f := fun r => rows[r]!.val) (fun r h => (hr.2.1 r h).1)
    (fun r h r' h' e => hr.2.2 r h r' h' (UScalar.eq_of_val_eq e)) (s / 256) (by omega)
  obtain ⟨j, h2, e2⟩ := onto_of_inj (f := fun j => order.val[j]!.val) (fun j _ => by scalar_tac)
    (fun j h j' h' e => ho.2 j h j' h' (UScalar.eq_of_val_eq e)) (s % 256) (by omega)
  exact ⟨r, h1, j, h2, by rw [e1, e2]; omega⟩
theorem res_of_rows {p n : ℕ} {l : List U32} {f : ℕ → ZMod p} (hl : l.length = 256 * n)
    (h : ∀ r < n, Res (chunk 256 r l) 256 fun j => f (256 * r + j)) : Res l (256 * n) f :=
  ⟨hl, fun s hs => by
    have := (h (s / 256) (by omega)).of_chunk (s % 256) (by omega)
    rwa [Nat.div_add_mod] at this⟩

@[step] theorem Limb.slots_spec (hL : IsLimb i L) (out x : Slice U32) (n : ℕ) (c : ℕ → ZMod (prime i))
    (ho : out.val.length = 15360) (hn : n ≤ 15360) (hx : Res x.val n c) : opening.Limb.slots L out x ⦃ r =>
      Res r.val 15360 fun s => 2 ^ 32 * slotOf i s fun k => if k < n then c k else 0 ⦄ := by
  obtain ⟨ψ, z, u, ψ₀, hw, hr, he, -, -⟩ := hL
  unfold opening.Limb.slots opening.Limb.slots_loop
  simp only [degree_eq, bind_tc_ok, zz_mut, alloc.vec.Vec.deref_mut, lift]
  step as ⟨a, ha⟩
  have ha' : a.val.val = List.replicate 15360 0#u32 := ha
  have hal : a.val.val.length = 15360 := by rw [ha', List.length_replicate]
  have hxl := hx.1
  step with vec_head_mut as ⟨s, back, hs, hb⟩
  step as ⟨s1, e1⟩
  have h1 : Res (back s1).slice.val 15360 fun k => if k < n then c k else 0 := by
    show Res (back s1).val _ _
    rw [hb, e1, ha']
    exact res_head hx hn
  step with Portable.ntt_whole hw _ _ h1 as ⟨s3, h3⟩
  apply spec_bind (Pₘ := fun o : Slice U32 => Res o.val 15360 fun s => slotOf i s fun k => if k < n then c k else 0)
  · refine Rust.index_loop _ (fun k y => Chunks 256 k (fun r t => Res t 256 fun j =>
      slotOf i (256 * r + j) fun k => if k < n then c k else 0) y.val out.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
    · intro r it it' y hi e hy
      have hi' : r.val < 60 := by simpa using hi
      have hyl : y.val.length = 15360 := hy.1.trans ho
      have hrl := hr.1
      have hrr := (hr.2.1 r hi').1
      have h3l := h3.1
      simp only [opening.Limb.slots_loop.body, e, bind_tc_ok, zz_ref, row_eq]
      step with vec_at as ⟨m, em⟩
      step as ⟨at', eat⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with chunk_mut (w := 256) (j := r.val) as ⟨t, bk, ht, hbk⟩
      step as ⟨i4, e4⟩
      have hm : m.val < 60 := em ▸ hrr
      have h7 : 256 * m.val + 256 ≤ (⟨s3⟩ : alloc.vec.Vec U32).val.length := show _ ≤ s3.val.length by omega
      step with vec_chunk_read (w := 256) (j := m.val) as ⟨t1, ht1⟩
      have l1 : t.val.length = 256 := by rw [ht]; exact chunk_length (by omega)
      have l2 : t1.val.length = 256 := by rw [ht1]; exact chunk_length h7
      step as ⟨t2, l3, ht2⟩
      refine ⟨_, rfl, hy.step (hbk t2 l3) ⟨l3, fun j hj => ?_⟩⟩
      have hb : L.order.val[j]!.val < 256 := by scalar_tac
      beta_reduce
      rw [ht2 j hj, ht1, chunk_get _ hb, ← slot_own hr he _ hi' hj, em]
      exact h3.2 _ (by omega)
    · intro it it' y e hy
      simp only [opening.Limb.slots_loop.body, e, bind_tc_ok]
      exact ⟨y, rfl, res_of_rows (n := 60) (hy.1.trans ho) hy.2.1⟩
  · intro o h4
    step with Portable.r_spec hw.toIsModulus as ⟨r, hr⟩
    exact spec_mono (Portable.smul_spec hw.toIsModulus o r _ _ h4) fun _ h => h.congr fun k _ => by rw [val_two32 hr]
theorem two32_ne {K : kernel.portable.Portable} {p : ℕ} (hK : IsModulus K p) : (2 ^ 32 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hK.prime⟩
  exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one (two_unit hK.large))
@[step] theorem Limb.coefficients_spec (hL : IsLimb i L) (out v : Slice U32) (scale : U64) (c : ℕ → ZMod (prime i))
    (ho : out.val.length = 15360) (hv : Res v.val 15360 fun s => 2 ^ 32 * slotOf i s c) :
    opening.Limb.coefficients L out v scale ⦃ r => Res r.val 15360 fun k => (scale.val : ZMod (prime i)) * c k ⦄ := by
  obtain ⟨ψ, z, u, ψ₀, hw, hr, he, -, -⟩ := hL
  have : Fact (prime i).Prime := ⟨hw.prime⟩
  unfold opening.Limb.coefficients opening.Limb.coefficients_loop
  apply spec_bind (Pₘ := fun o : opening.Limb × Slice U32 => o.1 = L ∧ Res o.2.val 15360 (wholeValue ψ z u fun k => 2 ^ 32 * c k))
  · refine Rust.index_loop _ (fun k y => y.val.length = 15360 ∧ ∀ r < k, ∀ j < 256,
      (chunk 256 L.rows.val[r]!.val y.val)[L.order.val[j]!.val]! = v.val[256 * r + j]!) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
    · rintro r it it' y hi e ⟨hyl, hy⟩
      have hi' : r.val < 60 := by simpa using hi
      have hrl := hr.1
      have hrr := (hr.2.1 r hi').1
      have hvl := hv.1
      simp only [opening.Limb.coefficients_loop.body, e, bind_tc_ok, row_eq]
      step with vec_at as ⟨m, em⟩
      have hm : m.val < 60 := em ▸ hrr
      step as ⟨at', eat⟩
      step as ⟨i1, e1⟩
      step with chunk_mut (w := 256) (j := m.val) as ⟨t, bk, ht, hbk⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step with chunk_read (w := 256) (j := r.val) as ⟨t1, ht1⟩
      have l1 : t.val.length = 256 := by rw [ht]; exact chunk_length (by omega)
      have l2 : t1.val.length = 256 := by rw [ht1]; exact chunk_length (by omega)
      have l0 := he.2
      step as ⟨t2, l3, ht2⟩
      obtain ⟨p1, p2, p3⟩ := hbk t2 l3
      refine ⟨_, rfl, p1.trans hyl, fun r' hr' j hj => ?_⟩
      by_cases d : r' = r.val
      · rw [d, ← em, p2, ht2 j hj, ht1, chunk_get _ hj]
      · rw [p3 _ fun h => d (hr.2.2 r' (by omega) r hi' (UScalar.eq_of_val_eq (em ▸ h))), hy r' (by omega) j hj]
    · rintro it it' y e ⟨hyl, hy⟩
      simp only [opening.Limb.coefficients_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, rfl, hyl, fun s hs => ?_⟩
      obtain ⟨r, h1, j, h2, rfl⟩ := own_onto hr he hs
      have hb : L.order.val[j]!.val < 256 := by scalar_tac
      rw [← chunk_get _ hb, hy r h1 j h2, hv.2 _ (by omega), slot_own hr he _ h1 h2]
      simp only [slotOf, valueAt, mul_sum, mul_assoc]
  · rintro ⟨_, o⟩ ⟨rfl, h4⟩
    dsimp only at h4 ⊢
    step with Portable.p_spec hw.toIsModulus as ⟨p, hp⟩
    step with Portable.r_spec hw.toIsModulus as ⟨r, hr⟩
    have h5 : p.val.Prime := hp ▸ hw.prime
    have h6 : 2 < p.val := by have := hw.large; omega
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine spec_mono (Portable.intt_whole hw o b _ h4) fun _ h => h.congr fun k _ => ?_
    have ha : (a.val : ZMod (prime i)) = (2 ^ 32)⁻¹ := by
      rw [ea, inv_cast hp, val_two32 hr]
    rw [eb, hp, ZMod.natCast_mod, Nat.cast_mul, ha]
    have := two32_ne hw.toIsModulus
    generalize (2 ^ 32 : ZMod (prime i)) = R at this ⊢
    field_simp

end Refine.GraupelFhe
