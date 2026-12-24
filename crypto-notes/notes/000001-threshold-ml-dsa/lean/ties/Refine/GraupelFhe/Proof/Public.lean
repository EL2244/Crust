import Refine.GraupelFhe.Proof.Limb
import Refine.GraupelFhe.Proof.Tables
/-! # The calls of Kernel, and the two orders of slots -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {p : ℕ} {K : kernel.Kernel} {ψ z u : ZMod p}

theorem suits_eq (n : Usize) (h : 256 ∣ n.val) : kernel.suits n = .ok true := by
  obtain ⟨m, hm⟩ := h
  have e : (n &&& 31#usize) = 0#usize := UScalar.eq_of_val_eq (by
    rw [UScalar.val_and]
    show n.val &&& (2 ^ 5 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega)
  simp [kernel.suits, e, lift]

@[step] theorem Kernel.p_spec (hK : IsModulus (inner K) p) : kernel.Kernel.p K ⦃ r => r.val = p ⦄ := by
  cases K; exact Portable.p_spec hK
@[step] theorem Kernel.r_spec (hK : IsModulus (inner K) p) : kernel.Kernel.r K ⦃ r => r.val = 2 ^ 32 % p ⦄ := by
  have := hK.large
  unfold kernel.Kernel.r
  step as ⟨a, ha⟩
  step with Kernel.p_spec hK as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha]; simp [U64.size, U64.numBits]
@[step] theorem Kernel.mul_spec (hK : IsModulus (inner K) p) (out a b : Slice U32) (f g : ℕ → ZMod p) (hn : 256 ∣ out.val.length)
    (ha : Pre a.val out.val.length f) (hb : Pre b.val out.val.length g) :
    kernel.Kernel.mul K out a b ⦃ r => Res r.val out.val.length fun k => f k * g k * (2 ^ 32)⁻¹ ⦄ := by
  cases K
  unfold kernel.Kernel.mul
  simp only [suits_eq (Slice.len out) (by simpa using hn), bind_tc_ok]
  have := ha.1
  have := hb.1
  step
  step
  step
  exact Portable.mul_spec hK out a b f g ha hb
@[step] theorem Kernel.mac_spec (hK : IsModulus (inner K) p) (out a b : Slice U32) (n : ℕ) (e f g : ℕ → ZMod p) (hn : 256 ∣ n)
    (ho : Res out.val n e) (ha : Pre a.val n f) (hb : Pre b.val n g) :
    kernel.Kernel.mac K out a b ⦃ r => Res r.val n fun k => e k + f k * g k * (2 ^ 32)⁻¹ ⦄ := by
  cases K
  have hl := ho.1
  unfold kernel.Kernel.mac
  simp only [suits_eq (Slice.len out) (by simpa [hl] using hn), bind_tc_ok]
  have := ha.1
  have := hb.1
  step
  step
  step
  exact Portable.mac_spec hK out a b n e f g ho ha hb
@[step] theorem Kernel.add_spec (hK : IsModulus (inner K) p) (a b : Slice U32) (n : ℕ) (f g : ℕ → ZMod p) (hn : 256 ∣ n)
    (ha : Res a.val n f) (hb : Pre b.val n g) : kernel.Kernel.add K a b ⦃ r => Res r.val n fun k => f k + g k ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.add
  simp only [suits_eq (Slice.len a) (by simpa [hl] using hn), bind_tc_ok]
  have := hb.1
  step
  step
  exact Portable.add_spec hK a b n f g ha hb
@[step] theorem Kernel.sub_spec (hK : IsModulus (inner K) p) (a b : Slice U32) (n : ℕ) (f g : ℕ → ZMod p) (hn : 256 ∣ n)
    (ha : Res a.val n f) (hb : Pre b.val n g) : kernel.Kernel.sub K a b ⦃ r => Res r.val n fun k => f k - g k ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.sub
  simp only [suits_eq (Slice.len a) (by simpa [hl] using hn), bind_tc_ok]
  have := hb.1
  step
  step
  exact Portable.sub_spec hK a b n f g ha hb
@[step] theorem Kernel.smul_spec (hK : IsModulus (inner K) p) (a : Slice U32) (k : U64) (n : ℕ) (f : ℕ → ZMod p) (hn : 256 ∣ n)
    (ha : Res a.val n f) : kernel.Kernel.smul K a k ⦃ r => Res r.val n fun j => (k.val : ZMod p) * f j ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.smul
  simp only [suits_eq (Slice.len a) (by simpa [hl] using hn), bind_tc_ok]
  step
  exact Portable.smul_spec hK a k n f ha
@[step] theorem Kernel.lincomb_strided_spec (hK : IsModulus (inner K) p) (out a : Slice U32) (stride : Usize) (k : Slice U64)
    (hn : 256 ∣ out.val.length) (hl : ∀ j < k.val.length, j * stride.val + out.val.length ≤ a.val.length)
    (ha : ∀ x ∈ a.val, x.val < 2 ^ 30) :
    kernel.Kernel.lincomb_strided K out a stride k ⦃ r => Res (p := p) r.val out.val.length fun s =>
      ∑ j ∈ range k.val.length, (k.val[j]!.val : ZMod p) * (a.val[j * stride.val + s]!.val : ℕ) ⦄ := by
  cases K
  unfold kernel.Kernel.lincomb_strided
  simp only [suits_eq (Slice.len out) (by simpa using hn), bind_tc_ok]
  step
  exact Portable.lincomb_strided_spec hK out a stride k hl ha
theorem Kernel.intt_row (hK : IsKernel (inner K) ψ []) (a : Slice U32) (k : U64) (f : ℕ → ZMod p)
    (ha : Res a.val 256 (rowValue ψ f)) : kernel.Kernel.intt K a k ⦃ r => Res r.val 256 fun j => (k.val : ZMod p) * f j ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.intt
  simp only [suits_eq (Slice.len a) (by simp [hl]), bind_tc_ok]
  step
  exact Portable.intt_row hK a k f ha
theorem Kernel.ntt_whole (hK : IsKernel (inner K) ψ [(7, z), (11, u)]) (a : Slice U32) (c : ℕ → ZMod p) (ha : Res a.val 15360 c) :
    kernel.Kernel.ntt K a ⦃ r => Res r.val 15360 (wholeValue ψ z u c) ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.ntt
  simp only [suits_eq (Slice.len a) (by simp [hl]), bind_tc_ok]
  step
  exact Portable.ntt_whole hK a c ha
theorem Kernel.intt_whole (hK : IsKernel (inner K) ψ [(7, z), (11, u)]) (a : Slice U32) (k : U64) (c : ℕ → ZMod p)
    (ha : Res a.val 15360 (wholeValue ψ z u c)) :
    kernel.Kernel.intt K a k ⦃ r => Res r.val 15360 fun j => (k.val : ZMod p) * c j ⦄ := by
  cases K
  have hl := ha.1
  unfold kernel.Kernel.intt
  simp only [suits_eq (Slice.len a) (by simp [hl]), bind_tc_ok]
  step
  exact Portable.intt_whole hK a k c ha

variable {i : ℕ} {L : opening.public.PublicLimb} {ψ z u ψ₀ : ZMod (prime i)}

@[step] theorem to_own_order_spec (hL : IsPublicLimb i L ψ z u ψ₀) (slots out : Slice U32) (κ : ZMod (prime i))
    (c : ℕ → ZMod (prime i)) (hs : Res slots.val 15360 fun s => κ * slotOf i s c) (ho : out.val.length = 15360) :
    opening.public.PublicLimb.to_own_order L slots out ⦃ r => Res r.val 15360 fun s => κ * wholeValue ψ z u c s ⦄ := by
  have hr := hL.rows
  have he := hL.order
  unfold opening.public.PublicLimb.to_own_order opening.public.PublicLimb.to_own_order_loop
  simp only [degree_eq, row_eq, bind_tc_ok]
  step as ⟨n, en⟩
  have hn : n.val = 60 := by rw [en]
  refine Rust.index_loop _ (fun k y => y.val.length = 15360 ∧ ∀ r < k, ∀ j < 256,
    (chunk 256 L.rows.val[r]!.val y.val)[L.order.val[j]!.val]! = slots.val[256 * r + j]!) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro r it it' y hi e ⟨hyl, hy⟩
    have hi' : r.val < 60 := by omega
    have hrl := hr.1
    have hrr := (hr.2.1 r hi').1
    have hvl := hs.1
    simp only [opening.public.PublicLimb.to_own_order_loop.body, e, bind_tc_ok, row_eq]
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
    simp only [opening.public.PublicLimb.to_own_order_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, hyl, fun s hs' => ?_⟩
    obtain ⟨r, h1, j, h2, rfl⟩ := own_onto hr he hs'
    have hb : L.order.val[j]!.val < 256 := by scalar_tac
    beta_reduce
    rw [← chunk_get _ hb, hy r (by omega) j h2, hs.2 _ (by omega), slot_own hr he _ h1 h2]
@[step] theorem to_common_order_spec (hL : IsPublicLimb i L ψ z u ψ₀) (own out : Slice U32) (κ : ZMod (prime i))
    (c : ℕ → ZMod (prime i)) (hs : Res own.val 15360 fun s => κ * wholeValue ψ z u c s) (ho : out.val.length = 15360) :
    opening.public.PublicLimb.to_common_order L own out ⦃ r => Res r.val 15360 fun s => κ * slotOf i s c ⦄ := by
  have hr := hL.rows
  have he := hL.order
  unfold opening.public.PublicLimb.to_common_order opening.public.PublicLimb.to_common_order_loop
  simp only [degree_eq, row_eq, bind_tc_ok]
  step as ⟨n, en⟩
  have hn : n.val = 60 := by rw [en]
  refine Rust.index_loop _ (fun k y => Chunks 256 k (fun r t => Res t 256 fun j =>
    κ * slotOf i (256 * r + j) c) y.val out.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro r it it' y hi e hy
    have hi' : r.val < 60 := by omega
    have hyl : y.val.length = 15360 := hy.1.trans ho
    have hrl := hr.1
    have hrr := (hr.2.1 r hi').1
    have h3l := hs.1
    simp only [opening.public.PublicLimb.to_common_order_loop.body, e, bind_tc_ok, row_eq]
    step with vec_at as ⟨m, em⟩
    have hm : m.val < 60 := em ▸ hrr
    step as ⟨at', eat⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with chunk_mut (w := 256) (j := r.val) as ⟨t, bk, ht, hbk⟩
    step as ⟨i4, e4⟩
    step with chunk_read (w := 256) (j := m.val) as ⟨t1, ht1⟩
    have l1 : t.val.length = 256 := by rw [ht]; exact chunk_length (by omega)
    have l2 : t1.val.length = 256 := by rw [ht1]; exact chunk_length (by omega)
    step as ⟨t2, l3, ht2⟩
    refine ⟨_, rfl, hy.step (hbk t2 l3) ⟨l3, fun j hj => ?_⟩⟩
    have hb : L.order.val[j]!.val < 256 := by scalar_tac
    beta_reduce
    rw [ht2 j hj, ht1, chunk_get _ hb, ← slot_own hr he _ hi' hj, em]
    exact hs.2 _ (by omega)
  · intro it it' y e hy
    simp only [opening.public.PublicLimb.to_common_order_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, res_of_rows (n := 60) (hy.1.trans ho) (hn ▸ hy.2.1)⟩

end Refine.GraupelFhe
