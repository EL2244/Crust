import Refine.GlazeSamples.Proof.Bytes.Unpack
import Refine.GlazeSamples.Proof.Bytes.Counters
import Refine.GlazeLasting.Proof.Columns
/-! # Commit, the hash of a message, and the laws on bytes -/
noncomputable section
namespace Refine.GlazeSamples.Packed.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open MoulinUnaided.Ring (big wrap_eq big_add big_sub shl_spec shr_spec pow2_spec)
open Glaze.Argument (labelled_after after_string)
open moulin_mpc.ring.int192 (I192)

theorem wide_lt : Q2 < 2 ^ 176 := by unfold Q2 GlazeLasting.Q Moulin.P; norm_num
theorem wide_pos : 0 < Q2 := by unfold Q2 GlazeLasting.Q Moulin.P; norm_num
theorem cell_lt {k : Kind} (h : k = onP ∨ k = onQ) (w : ZMod k.p) : k.cell * w.val < 2 ^ 176 := by
  have p : 0 < k.p := by rcases h with rfl | rfl <;> [unfold onP Moulin.P; unfold onQ GlazeLasting.Q] <;> norm_num
  have : NeZero k.p := ⟨p.ne'⟩
  exact ((Nat.mul_le_mul_left _ (ZMod.val_lt w).le).trans (Nat.div_mul_le_self _ _)).trans_lt wide_lt
theorem fitting : Fitting := fun k h own w noise => by
  have lo := Int.emod_nonneg (own + k.cell * w.val + noise) (b := Q2) (by exact_mod_cast wide_pos.ne')
  have hi := (Int.emod_lt_of_pos (own + k.cell * w.val + noise) (b := Q2) (by exact_mod_cast wide_pos)).trans (show (Q2 : ℤ) < 2 ^ 176 by exact_mod_cast wide_lt)
  simp only [committed]
  generalize (own + k.cell * w.val + noise) % Q2 = cm at *
  rcases h with rfl | rfl <;> simp only [Kind.bits] <;> norm_num <;> omega
theorem centre_spec {M} (I : wide.Modulus M) (k Is) [L : Modulus.Laws I k Is] (s : I192) (h0 : 0 ≤ big s) (h1 : big s < 2 ^ k.bits) :
    samples.centre I s ⦃ r => big r = 2 ^ k.cut * big s + 2 ^ (k.cut - 1) ⦄ := by
  have c : k.cut = 117 ∧ k.bits = 59 ∨ k.cut = 28 ∧ k.bits = 148 := by rcases L.kind with rfl | rfl <;> simp [Kind.bits]
  unfold samples.centre
  refine spec_bind L.cut fun i hi => spec_bind (shl_spec s i (by omega)) fun a ha => spec_bind L.cut fun j hj => ?_
  refine spec_bind (U32.sub_spec (x := j) (y := 1#u32) (by simp; omega)) fun m ⟨hm, _⟩ => ?_
  have hm : m.val = j.val - 1 := hm
  refine spec_bind (pow2_spec m (by omega)) fun p hp => spec_mono (big_add a p) fun r hr => ?_
  rw [hr, ha, hp, hm, hi, hj]
  rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c2] at h1 <;> rw [c1, wrap_eq (x := big s * _) (by rw [abs_lt]; omega), wrap_eq (by rw [abs_lt]; norm_num; omega), mul_comm]
theorem small_sum {a b c : ℤ} (ha : |a| < 2 ^ 188) (hc : |c| < 2 ^ 188) (h0 : 0 ≤ b) (h1 : b < 2 ^ 176) : |a + b| < 2 ^ 191 ∧ |a + b + c| < 2 ^ 191 ∧ |a + b + c| < 2 ^ 190 := by
  simp only [abs_lt] at *; omega
theorem small_rest {a b : ℤ} (h : b ≤ 2 ^ 190) (h0 : -b ≤ a) (h1 : a < b) : |a| < 2 ^ 191 := by rw [abs_lt]; omega
theorem bigs_get {x : List I192} {v} (h : Bigs x v) (i : ℕ) (h1 : i < x.length) : big x[i] = v[i]! := by
  rw [← h, getElem!_pos _ _ (by simpa using h1), List.getElem_map]
theorem commit_spec [W : Wide.Laws] {M} (I : wide.Modulus M) (k Is) [L : Modulus.Laws I k Is] (own noise : Slice I192) (x : Slice M) (o e w) (ho : Bigs own.val o)
    (he : Bigs noise.val e) (hx : List.Forall₂ Is x.val w) (lo : o.length = w.length) (le : e.length = w.length) (small : ∀ y ∈ o ++ e, |y| < 2 ^ 188) :
    samples.commit I own x noise ⦃ r => let c := (List.range w.length).map fun i => committed k o[i]! w[i]! e[i]!
      Bigs r.samples.val (c.map (·.1)) ∧ Bigs r.rests.val (c.map (·.2)) ⦄ := by
  have lx := hx.length_eq
  have l1 : own.val.length = w.length := by rw [← lo, ← ho, List.length_map]
  have l2 : noise.val.length = w.length := by rw [← le, ← he, List.length_map]
  have cut : k.cut < 192 := by rcases L.kind with rfl | rfl <;> simp
  unfold samples.commit samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
  simp only [moulin_core.secret.Secret.new, bind_tc_ok, bind_assoc]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun a ha => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun b hb => ?_
  refine spec_bind (Pₘ := fun r => r.1.val.length = w.length ∧ r.2.val.length = w.length ∧ ∀ j < w.length,
    big r.1.val[j]! = (committed k o[j]! w[j]! e[j]!).1 ∧ big r.2.val[j]! = (committed k o[j]! w[j]! e[j]!).2) ?_ ?_
  · unfold samples.commit_loop
    refine index_loop _ (fun n (r : alloc.vec.Vec I192 × alloc.vec.Vec I192) => r.1.val.length = w.length ∧ r.2.val.length = w.length ∧ ∀ j < n,
      big r.1.val[j]! = (committed k o[j]! w[j]! e[j]!).1 ∧ big r.2.val[j]! = (committed k o[j]! w[j]! e[j]!).2) _ _ _ _ (by simp)
      ⟨by simp [ha.1, lx], by simp [hb.1, lx], by simp⟩ ?_ ?_
    · rintro i it it' ⟨s, t⟩ hi en ⟨ls, lt, h⟩
      have hi : i.val < w.length := by simpa [lx] using hi
      dsimp only at ls lt h
      simp only [samples.commit_loop.body, en, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
        uncurry_apply_pair]
      step as ⟨p, hp⟩
      step as ⟨v, hv⟩
      have iv : Is v w[i.val]! := by rw [hv, getElem!_pos w _ hi]; exact List.Forall₂.get hx (by omega) hi
      have ep : big p = o[i.val]! := hp ▸ bigs_get ho _ (by omega)
      have so := small o[i.val]! (List.mem_append_left _ (by rw [getElem!_pos o _ (by omega)]; exact List.getElem_mem _))
      have se := small e[i.val]! (List.mem_append_right _ (by rw [getElem!_pos e _ (by omega)]; exact List.getElem_mem _))
      have cl : ((k.cell : ℤ) * (w[i.val]!).val) < 2 ^ 176 := by
        have := Int.ofNat_lt.2 (cell_lt L.kind w[i.val]!)
        rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
      obtain ⟨s1, s2, s3⟩ := small_sum so se (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) cl
      refine spec_bind (L.lifted iv) fun q hq => spec_bind (big_add p q) fun u hu => ?_
      rw [ep, hq, wrap_eq s1] at hu
      step as ⟨z, hz⟩
      have ez : big z = e[i.val]! := hz ▸ bigs_get he _ (by omega)
      refine spec_bind (big_add u z) fun y hy => ?_
      rw [hu, ez, wrap_eq s2] at hy
      refine spec_bind (W.reduce y (hy ▸ s3)) fun m hm => spec_bind L.cut fun c hc => spec_bind (shr_spec m c (by omega)) fun d hd => ?_
      rw [hy] at hm
      have ed : big d = (committed k o[i.val]! w[i.val]! e[i.val]!).1 := by rw [hd, hm, hc]; rfl
      obtain ⟨f1, f2, f3, f4⟩ := fitting k L.kind o[i.val]! w[i.val]! e[i.val]!
      step as ⟨_, back, _, hback⟩
      refine spec_bind (Pₘ := fun g => g = d) (by rw [hback]; step as ⟨g, hg⟩; simp [hg]) ?_
      rintro g rfl
      refine spec_bind (centre_spec I k Is g (ed ▸ f1) (ed ▸ f2)) fun n hn => spec_bind (big_sub m n) fun r hr => ?_
      have er : big m - big n = (committed k o[i.val]! w[i.val]! e[i.val]!).2 := by rw [hn, ed, hm]; rfl
      have p190 : (2 : ℤ) ^ (k.cut - 1) ≤ 2 ^ 190 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [er, wrap_eq (small_rest p190 f3 f4)] at hr
      step as ⟨_, back', _, hback'⟩
      refine ⟨_, rfl, by simp [hback, ls], by simp [hback', lt], fun j hj => ?_⟩
      simp only [hback, hback', alloc.vec.Vec.set_val_eq]
      by_cases c1 : j = i.val
      · subst c1
        rw [getElem!_pos _ _ (by simp; omega), getElem!_pos (List.set ..) _ (by simp; omega), List.getElem_set_self, List.getElem_set_self]
        exact ⟨ed, hr⟩
      · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c1)]
        simpa only [List.getElem!_eq_getElem?_getD] using h j (by omega)
    · rintro it it' ⟨s, t⟩ en h
      simp only [samples.commit_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lx] using h⟩
  · rintro ⟨s, t⟩ ⟨ls, lt, h⟩
    dsimp only at ls lt h
    refine (spec_ok _).2 ⟨List.ext_getElem (by simpa using ls) fun j h1 h2 => ?_, List.ext_getElem (by simpa using lt) fun j h1 h2 => ?_⟩ <;>
      have hj : j < w.length := by simpa using h2
    · have := (h j hj).1
      rw [getElem!_pos s.val _ (by omega)] at this; simpa using this
    · have := (h j hj).2
      rw [getElem!_pos t.val _ (by omega)] at this; simpa using this
theorem hash_spec (context message all : Slice U8) (p v : Usize) (h1 : context.length < 2 ^ 32) (h2 : message.length < 2 ^ 32) (h3 : all.length < 2 ^ 32) :
    samples.hash context p v message all ⦃ h => bytes h.val = sums (bytes context.val) p.val v.val (bytes message.val) (bytes all.val) ⦄ := by
  unfold samples.hash
  simp only [lift, bind_tc_ok]
  refine spec_bind (labelled_after _ "glaze-samples/sums" (by decide) (by decide) (by decide)) fun x hx => ?_
  refine spec_bind (after_string x context hx h1) fun x1 e1 => spec_bind (after_string x1 _ e1 (by simp)) fun x2 e2 => ?_
  refine spec_bind (after_string x2 message e2 h2) fun x3 e3 => spec_bind (after_string x3 all e3 h3) fun x4 e4 => ?_
  refine spec_mono (Mldsa.digest64_spec x4 e4.2) fun r hr => ?_
  rw [hr, Mldsa.labelled_eq _ _ e4.1, sums, Glaze.digest]
  simp [Glaze.stream, Glaze.strings, Glaze.cshake, GlazeLasting.Trees.le_cast]
theorem differ_spec (a : Std.Array U8 64#usize) (b : Slice U8) : samples.differ a b ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄ :=
  GlazeLasting.Trees.differ_holds a b

end Refine.GlazeSamples.Packed.Own
namespace Refine.GlazeSamples.Packed
open Own

theorem claim : Claim := ⟨fun w _ => {
    commit := fun I k Is _ own noise x o e v => commit_spec I k Is own noise x o e v
    size := fun I k Is _ n => size_spec w (bits_of I k Is) n
    pack := fun I k Is _ x out v => pack_spec w (bits_of I k Is) x out v
    unpack := fun I k Is _ b n => unpack_spec w (bits_of I k Is) b n
    write := Unary.write_spec w, read := Unary.read_spec w, hash := hash_spec, differ := differ_spec },
  ⟨read_packed, packed_read, Unary.read_write, fun _ _ _ => Unary.read_some⟩, fitting⟩

end Refine.GlazeSamples.Packed
