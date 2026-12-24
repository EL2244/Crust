import Refine.GraupelFhe.Proof.Limb
import Refine.GraupelFhe.Proof.Tables
/-! # The loops of Ring over its six limbs -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {r : opening.Ring}

/-- Limb i of the words v holds the n residues f i. -/
def Each (n : ℕ) (v : List U32) (f : (i : ℕ) → ℕ → ZMod (prime i)) : Prop :=
  v.length = 6 * n ∧ ∀ i < 6, Res (chunk n i v) n (f i)
theorem limb_le {n i : ℕ} (hi : i < 6) : n * i + n ≤ 6 * n := by nlinarith
theorem Each.congr {n v} {f g : (i : ℕ) → ℕ → ZMod (prime i)} (h : Each n v f) (e : ∀ i < 6, ∀ k < n, f i k = g i k) :
    Each n v g := ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩
theorem each_iff {n v} {f : (i : ℕ) → ℕ → ZMod (prime i)} :
    Each n v f ↔ v.length = 6 * n ∧ ∀ i < 6, ∀ k < n, v[n * i + k]!.val = (f i k).val :=
  ⟨fun h => ⟨h.1, fun i hi => (h.2 i hi).of_chunk⟩,
    fun h => ⟨h.1, fun i hi => res_chunk (h.1 ▸ limb_le hi) (h.2 i hi)⟩⟩
theorem limbs_iff {n v x} : Limbs n v x ↔ Each n v fun _ k => ((x k).val : ℕ) := by
  simp only [each_iff, Limbs, ZMod.val_natCast]
theorem slots_iff {v y} : Slots v y ↔ Each 15360 v fun i s => 2 ^ 32 * slotOf i s (limbOf i y) := each_iff.symm
theorem ring_at (hr : IsRing r) (i : Usize) (h : i.val < 6) : Array.index_usize r i ⦃ l => IsLimb i.val l ⦄ :=
  spec_mono (Array.index_usize_spec r i (by simpa using h)) fun _ e => e ▸ hr.limb i h
theorem IsLimb.modulus {i L} (h : IsLimb i L) : IsModulus L.whole (prime i) := by
  obtain ⟨_, _, _, _, hw, -⟩ := h; exact hw.toIsModulus
theorem mul_facts {i n a b c : ℕ} (ha : a = i * n) (hb : b = i + 1) (hc : c = b * n) : a = n * i ∧ c = n * i + n := by
  subst ha hb hc; exact ⟨Nat.mul_comm .., by ring⟩

theorem from_residues_each (hr : IsRing r) (v : Slice U32) (n : ℕ) (f : (i : ℕ) → ℕ → ZMod (prime i)) (hn : n ≤ 15360)
    (hv : Each n v.val f) : opening.Ring.from_residues r v ⦃ out =>
      Each 15360 out.val.val fun i s => 2 ^ 32 * slotOf i s fun k => if k < n then f i k else 0 ⦄ := by
  unfold opening.Ring.from_residues opening.Ring.from_residues_loop
  simp only [degree_eq, limbs_eq, bind_tc_ok]
  have hl := hv.1
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * 15360 := by rw [eo, List.length_replicate]; omega
  refine Rust.index_loop _ (fun k (x : opening.Ring × Words) => x.1 = r ∧ Chunks 15360 k (fun i t => Res t 15360 fun s =>
    2 ^ 32 * slotOf i s fun k => if k < n then f i k else 0) x.2.val.val o.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * 15360 := hy.1.trans ho
    have := limb_le (n := n) hi'
    simp only [opening.Ring.from_residues_loop.body, e, bind_tc_ok, zz_mut, degree_eq]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s, bk, hs, hbk⟩
    have : i.val * m.val + m.val ≤ v.val.length := by rw [hm, Nat.mul_comm]; omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have : i7.val * m.val ≤ v.val.length := by rw [e7, Nat.add_mul]; omega
    step as ⟨i8, e8⟩
    obtain ⟨f1, f2⟩ := mul_facts e6 e7 e8
    rw [hm] at f1 f2
    step with chunk_read (w := n) (j := i.val) as ⟨s1, h1⟩
    have l1 : s.val.length = 15360 := by rw [hs]; exact chunk_length (by omega)
    step with Limb.slots_spec hL s s1 n (f i) l1 hn (h1 ▸ hv.2 i hi') as ⟨s2, h2⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s2 h2.1) h2⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.from_residues_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩

theorem coefficients_each (hr : IsRing r) (v : Slice U32) (scale : Array U64 6#usize) (c : (i : ℕ) → ℕ → ZMod (prime i))
    (hv : Each 15360 v.val fun i s => 2 ^ 32 * slotOf i s (c i)) : opening.Ring.coefficients r v scale ⦃ out =>
      Each 15360 out.val.val fun i k => (scale.val[i]!.val : ZMod (prime i)) * c i k ⦄ := by
  unfold opening.Ring.coefficients opening.Ring.coefficients_loop
  simp only [degree_eq, limbs_eq, bind_tc_ok]
  have hl := hv.1
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * 15360 := by rw [eo, List.length_replicate]; omega
  refine Rust.index_loop _ (fun k (x : opening.Ring × Words) => x.1 = r ∧ Chunks 15360 k (fun i t => Res t 15360 fun k =>
    (scale.val[i]!.val : ZMod (prime i)) * c i k) x.2.val.val o.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * 15360 := hy.1.trans ho
    simp only [opening.Ring.coefficients_loop.body, e, bind_tc_ok, zz_mut, degree_eq]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with chunk_read (w := 15360) (j := i.val) as ⟨s1, h1⟩
    step with array_at as ⟨k, ek⟩
    have l1 : s.val.length = 15360 := by rw [hs]; exact chunk_length (by omega)
    step with Limb.coefficients_spec hL s s1 k (c i) l1 (h1 ▸ hv.2 i hi') as ⟨s2, h2⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s2 h2.1) (ek ▸ h2)⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.coefficients_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩

theorem mul_each (hr : IsRing r) (a b : Slice U32) (f g : (i : ℕ) → ℕ → ZMod (prime i)) (ha : Each 15360 a.val f)
    (hb : Each 15360 b.val g) : opening.Ring.mul r a b ⦃ out =>
      Each 15360 out.val.val fun i k => f i k * g i k * (2 ^ 32)⁻¹ ⦄ := by
  unfold opening.Ring.mul opening.Ring.mul_loop
  simp only [degree_eq, limbs_eq, bind_tc_ok]
  have hl := ha.1
  have hl' := hb.1
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * 15360 := by rw [eo, List.length_replicate]; omega
  refine Rust.index_loop _ (fun k (x : opening.Ring × Words) => x.1 = r ∧ Chunks 15360 k (fun i t => Res t 15360 fun k =>
    f i k * g i k * (2 ^ 32)⁻¹) x.2.val.val o.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * 15360 := hy.1.trans ho
    simp only [opening.Ring.mul_loop.body, e, bind_tc_ok, zz_mut, degree_eq]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i6, e6⟩
    step with from_read as ⟨s1, h1⟩
    step as ⟨i7, e7⟩
    step with from_read as ⟨s2, h2⟩
    have l1 : s.val.length = 15360 := by rw [hs]; exact chunk_length (by omega)
    have p1 : Pre s1.val s.val.length (f i) := by
      rw [h1, l1, e6, Nat.mul_comm]; exact pre_drop (by omega) (ha.2 i hi').of_chunk
    have p2 : Pre s2.val s.val.length (g i) := by
      rw [h2, l1, e7, Nat.mul_comm]; exact pre_drop (by omega) (hb.2 i hi').of_chunk
    step with Portable.mul_spec hL.modulus s s1 s2 _ _ p1 p2 as ⟨s3, h3⟩
    rw [l1] at h3
    exact ⟨_, rfl, rfl, hy.step (hbk s3 h3.1) h3⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.mul_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩

theorem add_each (hr : IsRing r) (a b : Slice U32) (n : ℕ) (f g : (i : ℕ) → ℕ → ZMod (prime i)) (ha : Each n a.val f)
    (hb : Each n b.val g) : opening.Ring.add r a b ⦃ out => Each n out.val fun i k => f i k + g i k ⦄ := by
  unfold opening.Ring.add opening.Ring.add_loop
  simp only [limbs_eq]
  have hl := ha.1
  have hl' := hb.1
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  refine Rust.index_loop _ (fun k (x : opening.Ring × Slice U32) => x.1 = r ∧ Chunks n k (fun i t => Res t n fun k =>
    f i k + g i k) x.2.val a.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.length = 6 * n := hy.1.trans hl
    have := limb_le (n := n) hi'
    have : i.val * m.val + m.val ≤ a.val.length := by rw [hm, Nat.mul_comm]; omega
    simp only [opening.Ring.add_loop.body, e, bind_tc_ok]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * m.val ≤ a.val.length := by rw [e2, Nat.add_mul]; omega
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    rw [hm] at f1 f2
    step with chunk_mut (w := n) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val * m.val ≤ a.val.length := by rw [e5, Nat.add_mul]; omega
    step as ⟨i6, e6⟩
    obtain ⟨f3, f4⟩ := mul_facts e4 e5 e6
    rw [hm] at f3 f4
    step with chunk_read (w := n) (j := i.val) as ⟨s1, h1⟩
    have p1 : Res s.val n (f i) := by rw [hs, hy.2.2 _ le_rfl]; exact ha.2 i hi'
    step with Portable.add_spec hL.modulus s s1 n _ _ p1 (h1 ▸ (hb.2 i hi').pre) as ⟨s3, h3⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s3 h3.1) h3⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.add_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans hl, hy.2.1⟩

theorem scale_each (hr : IsRing r) (a : Slice U32) (k : Array U64 6#usize) (n : ℕ) (f : (i : ℕ) → ℕ → ZMod (prime i))
    (ha : Each n a.val f) :
    opening.Ring.scale r a k ⦃ out => Each n out.val fun i j => (k.val[i]!.val : ZMod (prime i)) * f i j ⦄ := by
  unfold opening.Ring.scale opening.Ring.scale_loop
  simp only [limbs_eq]
  have hl := ha.1
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  refine Rust.index_loop _ (fun j (x : opening.Ring × Slice U32) => x.1 = r ∧ Chunks n j (fun i t => Res t n fun j =>
    (k.val[i]!.val : ZMod (prime i)) * f i j) x.2.val a.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.length = 6 * n := hy.1.trans hl
    have := limb_le (n := n) hi'
    have : i.val * m.val + m.val ≤ a.val.length := by rw [hm, Nat.mul_comm]; omega
    simp only [opening.Ring.scale_loop.body, e, bind_tc_ok]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * m.val ≤ a.val.length := by rw [e2, Nat.add_mul]; omega
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    rw [hm] at f1 f2
    step with chunk_mut (w := n) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step with array_at as ⟨x, ex⟩
    have p1 : Res s.val n (f i) := by rw [hs, hy.2.2 _ le_rfl]; exact ha.2 i hi'
    step with Portable.smul_spec hL.modulus s x n _ p1 as ⟨s3, h3⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s3 h3.1) (ex ▸ h3)⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.scale_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans hl, hy.2.1⟩

theorem add_constant_each (hr : IsRing r) (c : opening.Ciphertext) (num den : U64) (f : (i : ℕ) → ℕ → ZMod (prime i))
    (hd : den.val < 2 ^ 63) (hq : Nat.Coprime den.val Q) (hc : Each 15360 c.c0.val.val f) :
    opening.Ring.add_constant r c num den ⦃ out => (Each 15360 out.c0.val.val fun i s =>
      f i s + 2 ^ 32 * ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ)) ∧ out.c1 = c.c1 ⦄ := by
  unfold opening.Ring.add_constant opening.Ring.add_constant_loop
  simp only [limbs_eq, zz_ref, bind_tc_ok]
  have hl := hc.1
  step as ⟨x, hx⟩
  step as ⟨m, em⟩
  have hm : m.val = 15360 := by scalar_tac
  apply spec_bind (Pₘ := fun z : Words => Each 15360 z.val.val fun i s =>
      f i s + 2 ^ 32 * ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ))
  swap
  · intro z hz; exact (spec_ok _).2 ⟨hz, rfl⟩
  refine Rust.index_loop _ (fun k (x : opening.Ring × Words) => x.1 = r ∧ Chunks 15360 k (fun i t => Res (p := prime i) t 15360 fun s =>
    f i s + 2 ^ 32 * ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ)) x.2.val.val c.c0.val.val) _ _ _ _ (by simp)
    ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * 15360 := hy.1.trans hl
    simp only [opening.Ring.add_constant_loop.body, e, bind_tc_ok, zz_mut, degree_eq]
    step with array_at as ⟨x1, ex⟩
    step with ring_at hr as ⟨l, hL⟩
    step with Portable.r_spec hL.modulus as ⟨R, hR⟩
    step with array_at as ⟨p, ep⟩
    have hp : p.val = prime i := by rw [ep, primes_val _ hi']
    have b1 := hL.modulus.large
    have b2 := hL.modulus.small
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have h4 : i4.val < p.val := e4 ▸ Nat.mod_lt _ (by omega)
    have h5 : i5.val = i4.val := by scalar_tac
    step as ⟨unit, hu, _⟩
    step with ring_at hr as ⟨l1, hL1⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    obtain ⟨f1, f2⟩ := mul_facts e7 e8 e9
    rw [hm] at f1 f2
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s, bk, hs, hbk⟩
    have p1 : Res s.val 15360 (f i) := by rw [hs, hy.2.2 _ le_rfl]; exact hc.2 i hi'
    have p2 : Pre (alloc.vec.Vec.deref unit).val 15360 fun _ =>
        (2 ^ 32 * ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ) : ZMod (prime i)) := by
      rw [deref_val, hu]
      refine ⟨by rw [List.length_replicate], fun k hk => ?_⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk), Option.getD_some, h5, e4, hp,
        ← ZMod.val_natCast, Nat.cast_mul, val_two32 hR, ex, hx i hi', ZMod.natCast_mod, mul_comm]
    step with Portable.add_spec hL1.modulus s _ 15360 _ _ p1 p2 as ⟨s3, h3⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s3 h3.1) h3⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.add_constant_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans hl, hy.2.1⟩

theorem from_integers_each (hr : IsRing r) (x : Slice I64) (hn : x.val.length ≤ 15360)
    (hx : ∀ k < x.val.length, |x.val[k]!.val| < 2 ^ 62) : opening.Ring.from_integers r x ⦃ out =>
      Each 15360 out.val.val fun i s => 2 ^ 32 * slotOf i s fun k => if k < x.val.length then (x.val[k]!.val : ℤ) else 0 ⦄ := by
  unfold opening.Ring.from_integers opening.Ring.from_integers_loop
  simp only [limbs_eq, zz_ref, bind_tc_ok]
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * x.val.length := by rw [eo, List.length_replicate]; scalar_tac
  apply spec_bind (Pₘ := fun z : Words => Each x.val.length z.val.val fun i k => (x.val[k]!.val : ℤ))
  swap
  · intro z hz; exact from_residues_each hr _ _ _ hn (deref_val _ ▸ hz)
  refine Rust.index_loop _ (fun k (y : Words) => Chunks x.val.length k (fun i t => Res (p := prime i) t x.val.length fun k =>
    (x.val[k]!.val : ℤ)) y.val.val o.val.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · rintro i it it' y hi e hy
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * x.val.length := hy.1.trans ho
    have := limb_le (n := x.val.length) hi'
    have hm : x.len.val = x.val.length := by simp
    have : i.val * x.len.val ≤ 6 * 15360 := Nat.mul_le_mul (by omega) (by omega)
    simp only [opening.Ring.from_integers_loop.body, e, bind_tc_ok, zz_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * x.len.val ≤ 6 * 15360 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    rw [hm] at f1 f2
    step with vec_chunk_mut (w := x.val.length) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step with array_at as ⟨p, ep⟩
    have hp : p.val = prime i := by rw [ep, primes_val _ hi']
    have hb : 2 < p.val ∧ p.val < 2 ^ 30 := by rw [hp]; revert hi'; generalize i.val = j; revert j; decide +kernel
    have l1 : s.val.length = x.val.length := by rw [hs]; exact chunk_length (by omega)
    step with reduce_slice_spec s x p hb.1 hb.2 l1.le (l1 ▸ hx) as ⟨s3, h3⟩
    rw [l1] at h3
    exact ⟨_, rfl, hy.step (hbk s3 h3.1) (hp ▸ h3)⟩
  · rintro it it' y e hy
    simp only [opening.Ring.from_integers_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩

end Refine.GraupelFhe
