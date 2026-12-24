import Refine.GlazeSamples.Proof.Tags.Least
/-! # Keys -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open MoulinUnaided.Ring
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 20000
variable {M : Type} {I : wide.Modulus M} {k : Kind} {Is : M → ZMod k.p → Prop} (L : Modulus.Laws I k Is) [W : Wide.Laws]
include L

omit W in
theorem centre_spec (s : I192) (h0 : 0 ≤ big s) (h1 : big s < 2 ^ k.bits) : samples.centre I s ⦃ r => big r = centre k (big s) ∧ 0 ≤ big r ∧ big r < 2 ^ 177 ⦄ := by
  obtain ⟨-, -, -, -, c1, c2⟩ := cells L.kind
  have top : big s * 2 ^ k.cut < 2 ^ 176 := by
    rw [show 176 = k.bits + k.cut by simp only [Kind.bits]; omega, pow_add]; exact mul_lt_mul_of_pos_right h1 (by positivity)
  have low : 0 ≤ big s * 2 ^ k.cut := mul_nonneg h0 (pow_nonneg (by norm_num) _)
  have half : (2 : ℤ) ^ (k.cut - 1) ≤ 2 ^ 116 := pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : (0 : ℤ) < 2 ^ (k.cut - 1) := by positivity
  unfold samples.centre
  refine spec_bind L.cut fun a ha => spec_bind (shl_spec s a (by omega)) fun x hx => spec_bind L.cut fun b hb => ?_
  step as ⟨c, hc⟩
  refine spec_bind (pow2_spec c (by omega)) fun y hy => spec_mono (big_add x y) fun r hr => ?_
  rw [ha, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hx
  rw [hc, hb] at hy
  rw [hx, hy, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hr
  exact ⟨by rw [hr, centre, mul_comm], by linarith, by linarith⟩
theorem keyed_spec {n d lk s} (g : Slice I32) (a b : Slice I192) (t : samples.Counters) (hn : n ≤ 2 ^ 20) (hg : Smalls g.val d 2048) (ha : Bigs a.val (20 * n) lk)
    (hb : Bigs b.val n s) (hl : ∀ i < 20 * n, |lk i| < 2 ^ 180) (hs : ∀ v < n, 0 ≤ s v ∧ s v < 2 ^ k.bits) (ht : t.val.length = 20 * ((n + 27) / 28)) :
    samples.keyed I g a b t ⦃ r => IsTable Is r n fun i => key k (d (i / n)) (s (i % n)) (lk i) (nats t.val)[(n + 27) / 28 * (i / n) + i % n / 28]! ⦄ := by
  have := room
  have lb : b.len.val = n := hb.1
  have lb' : b.val.length = n := hb.1
  have la : a.val.length = 20 * n := ha.1
  have lg : g.val.length = 20 := hg.1.1
  have q : (0 : ℤ) < Q2 := by rw [q2_val]; norm_num
  obtain ⟨-, -, c2, -⟩ := cells L.kind
  unfold samples.keyed
  simp only [chunk_eq, columns_eq]
  step as ⟨m, hm⟩
  have hm : m.val = (n + 27) / 28 := by rw [hm]; simp [lb']
  refine spec_bind L.zero fun z _ => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (L.clone z)) fun o ⟨_, lo⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  let F (i : ℕ) := key k (d (i / n)) (s (i % n)) (lk i) (nats t.val)[(n + 27) / 28 * (i / n) + i % n / 28]!
  refine spec_bind (Pₘ := fun r => Holds Is r.val (20 * n) F) ?_ fun _ h => (spec_ok _).2 ⟨lb, h⟩
  unfold samples.keyed_loop0
  refine index_loop _ (fun j (x : samples.Counters × alloc.vec.Vec M) => x.1 = t ∧ All x.2.val (20 * n) fun i y => i < j * n → Is y (F i)) _ _ _ _ (by simp)
    ⟨rfl, by scalar_tac, by simp⟩ ?_ ?_
  · rintro c it it' ⟨t', o⟩ hc en ⟨et, e⟩
    obtain rfl : t = t' := et.symm
    have hc : c.val < 20 := hc
    unfold samples.keyed_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (Pₘ := fun x => x.1 = t ∧ All x.2.val (20 * n) fun i y => i < (c.val + 1) * n → Is y (F i)) ?_ fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold samples.keyed_loop0_loop0
    refine index_loop _ (fun j (x : samples.Counters × alloc.vec.Vec M × I192) => x.1 = t ∧ (All x.2.1.val (20 * n) fun i y => i < c.val * n + j → Is y (F i)) ∧
      (j % 28 ≠ 0 → big x.2.2 = shift k (nats t.val)[(n + 27) / 28 * c.val + j / 28]!)) _ _ _ _ (by simp) ⟨rfl, e, by simp⟩ ?_ ?_
    · rintro v it it' ⟨t', o, y⟩ hv en ⟨et, e, hy⟩
      obtain rfl : t = t' := et.symm
      rw [lb] at hv
      have lt := cell_lt hc hv
      have lt' : m.val * c.val + v.val / 28 < 20 * m.val := by rw [Nat.mul_comm]; exact cell_lt hc (by omega)
      have lo : o.val.length = 20 * n := e.1
      unfold samples.keyed_loop0_loop0.body
      simp only [en, bind_tc_ok, chunk_eq, sec_mut, lift]
      step as ⟨i, hi⟩
      refine spec_bind (Pₘ := fun x => x.1 = t ∧ big x.2 = shift k (nats t.val)[(n + 27) / 28 * c.val + v.val / 28]!) ?_ fun xy hxy => ?_
      · split
        · step as ⟨j1, e1⟩
          step as ⟨j2, e2⟩
          step as ⟨j3, e3⟩
          step as ⟨u, eu⟩
          refine spec_bind (shift_spec L u) fun y' hy' => (spec_ok _).2 ⟨rfl, ?_⟩
          have : j3.val < t.val.length := by omega
          rw [hy', eu, ← hm, ← e1, ← e2, ← e3, getElem!_pos (nats t.val) _ (by simpa [nats] using this)]; simp [nats]
        · exact (spec_ok _).2 ⟨rfl, hy (by scalar_tac)⟩
      obtain ⟨t', y1⟩ := xy
      obtain ⟨et, hy1⟩ := hxy
      obtain rfl : t = t' := et.symm
      simp only at hy1 ⊢
      obtain ⟨s0, s1⟩ := shift_lt L.kind (nats t.val)[(n + 27) / 28 * c.val + v.val / 28]!
      step as ⟨x, ex⟩
      have ex : big x = s v := ex ▸ hb.2 _ _
      refine spec_bind (centre_spec L x (ex ▸ (hs v hv).1) (ex ▸ (hs v hv).2)) fun ce ⟨p1, p2, p3⟩ => ?_
      step as ⟨w, ew⟩
      have ew : w.val = d c := ew ▸ hg.1.2 _ _
      have cw : (IScalar.cast .I64 w).val = d c := by rw [← ew]; scalar_tac
      have bd : |big ce * d c| ≤ 2 ^ 177 * 2048 := by
        rw [abs_mul, abs_of_nonneg p2]; exact mul_le_mul p3.le (hg.2 c hc) (abs_nonneg _) (by norm_num)
      refine spec_bind (mul_i64_spec ce _) fun u hu => ?_
      rw [cw, wrap_eq (by linarith)] at hu
      step as ⟨j6, e6⟩
      rw [lb] at e6
      step as ⟨j7, e7⟩
      step as ⟨f, ef⟩
      have ef : big f = lk (c.val * n + v.val) := by rw [← e6, ← e7, ef]; exact ha.2 _ _
      have bl := hl _ lt
      rw [abs_le] at bd; rw [abs_lt] at bl
      refine spec_bind (big_sub u f) fun r hr => spec_bind (big_add r y1) fun r1 hr1 => ?_
      rw [hu, ef, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hr
      rw [hr, hy1, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hr1
      refine spec_bind (W.reduce r1 (abs_lt.2 ⟨by linarith, by linarith⟩)) fun r2 hr2 => ?_
      refine spec_bind (L.split r2 (hr2 ▸ Int.emod_nonneg _ q.ne') (hr2 ▸ Int.emod_lt_of_pos _ q)) fun tu htu => ?_
      obtain ⟨tg, _⟩ := tu
      have h3 : Is tg (big r2 / k.cell : ℤ) := htu.1
      clear htu
      step as ⟨j8, e8⟩
      rw [lb] at e8
      step as ⟨j9, e9⟩
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, rfl, ?_, fun ne => by rw [hy1, show (v.val + 1) / 28 = v.val / 28 by omega]⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, e9, e8]
      refine e.set (fun _ => ?_) fun i _ ne y hy lt => hy (by omega)
      simp only [F, (cell_div_mod hv).1, (cell_div_mod hv).2, key, shifted]
      rwa [hr2, hr1, p1, ex, mul_comm] at h3
    · rintro it it' ⟨t', o, y⟩ en ⟨et, e, -⟩
      unfold samples.keyed_loop0_loop0.body
      simp only [en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, et, e.mono fun i _ y h lt => h (by rw [lb, ← Nat.succ_mul]; exact lt)⟩
  · rintro it it' ⟨t', o⟩ en ⟨-, e⟩
    unfold samples.keyed_loop0.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, holds_of (e.mono fun i hi y h => h (by simpa using hi))⟩

end Refine.GlazeSamples.Tags
