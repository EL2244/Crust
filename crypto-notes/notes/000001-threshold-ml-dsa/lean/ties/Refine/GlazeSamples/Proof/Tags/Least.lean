import Refine.GlazeSamples.Proof.Tags.Base
/-! # Shifts, margins and the least counter -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open MoulinUnaided.Ring
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 20000
variable {M : Type} {I : wide.Modulus M} {k : Kind} {Is : M → ZMod k.p → Prop} (L : Modulus.Laws I k Is)
include L

theorem shift_spec (t : U8) : samples.shift I t ⦃ r => big r = shift k t.val ⦄ := by
  obtain ⟨-, c1, c2, -⟩ := cells L.kind
  obtain ⟨s0, s1⟩ := shift_lt L.kind t.val
  have := room
  unfold samples.shift
  rw [shifts_eq, stride_eq]
  step as ⟨i, hi⟩
  have hi : i.val = 8 := hi.trans (Nat.log2_two_pow (n := 8))
  refine spec_bind L.cell fun c hc => spec_bind (shr_spec c i (by omega)) fun d hd => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have hf : f.val = 97 * t.val % 256 := by scalar_tac
  refine spec_mono (mul_u64_spec d f) fun r hr => ?_
  have e : big d * f.val = shift k t.val := by rw [hd, hc, hi, hf, shift]; push_cast; rfl
  rw [hr, e, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)]
/-- The rest after the shift by b. -/
def after (k : Kind) (r b : ℤ) : ℤ := if r + b < k.cell then r + b else r + b - k.cell
theorem moved_spec (x y : I192) (hx : 0 ≤ big x ∧ big x < k.cell) (hy : 0 ≤ big y ∧ big y < k.cell) :
    samples.moved I x y ⦃ r => big r.1 = after k (big x) (big y) ∧ Mask r.2 (¬ big x + big y < k.cell) ⦄ := by
  obtain ⟨-, c1, c2, -⟩ := cells L.kind
  unfold samples.moved
  refine spec_bind (big_add x y) fun s hs => spec_bind L.cell fun c hc => spec_bind (big_sub s c) fun o ho => spec_bind (sign_spec o) fun w hw => ?_
  rw [wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hs
  rw [hs, hc, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at ho
  step as ⟨w', e⟩
  subst e
  refine spec_bind (select_spec s o hw) fun a ⟨a1, a2⟩ => ?_
  simp only [lift, bind_tc_ok, spec_ok]
  refine ⟨?_, hw.not.congr (by omega)⟩
  unfold after; split
  · rw [a1 (by omega), hs]
  · rw [a2 (by omega), ho]
/-- The rest r keeps the margin m under the counter t. -/
def Keeps (k : Kind) (r m : ℤ) (t : ℕ) : Prop := m ≤ after k r (shift k t) ∧ after k r (shift k t) < k.cell - m
theorem barred_spec {n r m} (a b : Slice I192) (ha : Bigs a.val n r) (hb : Bigs b.val n m) (hr : ∀ v < n, 0 ≤ r v ∧ r v < k.cell) (hm : ∀ v < n, 0 ≤ m v ∧ m v < 2 ^ 180)
    (t : ℕ) (y : I192) (hy : big y = shift k t) :
    samples.least_loop0_loop0 I ⟨0#usize, a.len⟩ a b y 0#u64 ⦃ w => Mask w (¬ ∀ v < n, Keeps k (r v) (m v) t) ⦄ := by
  obtain ⟨-, c1, c2, -⟩ := cells L.kind
  obtain ⟨s0, s1⟩ := shift_lt L.kind t
  have la : a.val.length = n := ha.1
  have lb : b.val.length = n := hb.1
  unfold samples.least_loop0_loop0
  refine index_loop _ (fun j w => Mask w (¬ ∀ v < j, Keeps k (r v) (m v) t)) _ _ _ _ (by simp) (Mask.zero.congr (by simp)) ?_ ?_
  · intro v it it' w hv en hw
    have hv : v.val < n := by simpa [la] using hv
    unfold samples.least_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨x, ex⟩
    have ex : big x = r v := ex ▸ ha.2 _ _
    obtain ⟨r0, r1⟩ := hr v hv; obtain ⟨m0, m1⟩ := hm v hv
    refine spec_bind (moved_spec L x y (by omega) (by omega)) fun zw hzw => ?_
    obtain ⟨z, w0⟩ := zw
    have hz : big z = after k (big x) (big y) := hzw.1
    clear hzw
    have z0 : 0 ≤ big z ∧ big z < k.cell := by rw [hz, after]; split <;> omega
    simp only [ex, hy] at hz
    step as ⟨g, eg⟩
    have eg : big g = m v := eg ▸ hb.2 _ _
    refine spec_bind (big_sub z g) fun p hp => spec_bind (sign_spec p) fun u hu => ?_
    step as ⟨g', eg'⟩
    have eg' : big g' = m v := eg' ▸ hb.2 _ _
    refine spec_bind (big_add z g') fun q hq => spec_bind L.cell fun c hc => spec_bind (big_sub q c) fun o ho => spec_bind (sign_spec o) fun u' hu' => ?_
    rw [wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hp hq
    rw [hq, hc, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at ho
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, (hw.or (hu.or hu'.not)).congr ?_⟩
    have : Keeps k (r v) (m v) t ↔ ¬ (big p < 0 ∨ ¬ big o < 0) := by rw [Keeps, ← hz, hp, ho, eg, eg', not_or, not_not, not_lt, sub_nonneg]; exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [Nat.forall_lt_succ_right, this, not_and_or, not_not]
  · intro it it' w en hw
    unfold samples.least_loop0_loop0.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [la] using hw⟩
omit L in
theorem find_least {p : ℕ → Prop} [DecidablePred p] {c : ℕ} (h : c ≤ 255) (lo : ∀ t < c, ¬ p t) (hi : c < 255 → p c) : ((List.range 255).find? fun t => p t).getD 255 = c := by
  by_cases e : c < 255
  · rw [List.find?_range_eq_some.2 ⟨by simpa using hi e, by simpa using e, by simpa using lo⟩]; rfl
  · rw [List.find?_eq_none.2 fun t ht => by simpa using lo t (by simp at ht; omega)]; simp; omega
theorem least_spec {n r m} (a b : Slice I192) (ha : Bigs a.val n r) (hb : Bigs b.val n m) (hr : ∀ v < n, 0 ≤ r v ∧ r v < k.cell) (hm : ∀ v < n, 0 ≤ m v ∧ m v < 2 ^ 180) :
    samples.least I a b ⦃ c => c.val = ((List.range 255).find? fun t => ∀ v < n, Keeps k (r v) (m v) t).getD 255 ⦄ := by
  unfold samples.least samples.least_loop0
  refine loop.spec_decr_nat (fun c => 255 - c.val) (fun c => ∀ t < c.val, ¬ ∀ v < n, Keeps k (r v) (m v) t) _ _ _ ?_ (by simp)
  intro c lo
  have c1 : c.val ≤ 255 := by scalar_tac
  unfold samples.least_loop0.body
  rw [shifts_eq]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi : i.val = c.val := by scalar_tac
  split
  · have lt : c.val < 255 := by scalar_tac
    refine spec_bind (shift_spec L c) fun y hy => spec_bind (barred_spec L a b ha hb hr hm c.val y hy) fun w hw => ?_
    step as ⟨w1, e1⟩
    step as ⟨w2, e2⟩
    subst e1 e2
    split
    · rename_i z
      rw [spec_ok]; exact (find_least c1 lo fun _ => not_not.1 (hw.eq_zero.1 z)).symm
    · rename_i z
      step as ⟨d, hd⟩
      refine ⟨fun t ht => ?_, by omega⟩
      by_cases e : t = c.val
      · exact e ▸ not_not.1 (mt hw.eq_zero.2 z)
      · exact lo t (by omega)
  · rw [spec_ok]; exact (find_least c1 lo fun h => by scalar_tac).symm
omit L in
theorem margins_spec {n rs} (b : Slice I192) (hb : Bigs b.val n rs) (hr : ∀ v < n, |rs v| < 2 ^ 150) : samples.margins b ⦃ r => Bigs r.val n fun v => margin (rs v) ⦄ := by
  have lb : b.val.length = n := hb.1
  unfold samples.margins
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  unfold samples.margins_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec I192) => All o.val n fun v y => v < j → big y = margin (rs v)) _ _ _ _ (by simp)
    (by rw [hz, show b.len.val = n from lb]; exact all_replicate (by simp)) ?_ ?_
  · intro v it it' o hv en ho
    have hv : v.val < n := by simpa [lb] using hv
    have lo := ho.1
    have r1 := hr v hv
    unfold samples.margins_loop.body
    simp only [en, bind_tc_ok, sec_mut, lift]
    step as ⟨x, ex⟩
    have bx : big x = rs v := ex ▸ hb.2 _ _
    refine spec_bind (sign_spec x) fun w hw => ?_
    step as ⟨w', e⟩
    subst e
    step as ⟨x1, e1⟩
    refine spec_bind (big_negate x1) fun y hy => ?_
    step as ⟨x2, e2⟩
    rw [← ex] at e1 e2; subst e1 e2
    refine spec_bind (select_spec y _ hw) fun s ⟨s1, s2⟩ => ?_
    have hs : big s = |rs v| := by
      rw [bx] at s1 s2 hy
      by_cases c : rs v < 0
      · rw [s1 c, hy, wrap_eq (by rw [abs_neg]; omega), abs_of_neg c]
      · rw [s2 c, bx, abs_of_nonneg (by omega)]
    have a0 := abs_nonneg (rs v)
    have big1 : (IScalar.hcast .U64 params.LARGEST).val = 1024 := by
      have := hcast64 params.LARGEST; simp only [params.LARGEST] at this ⊢; simp at this ⊢
    have big2 : params.MARGIN.val = 47 * 10 ^ 9 := by simp [params.MARGIN]
    refine spec_bind (mul_u64_spec s _) fun p hp => spec_bind (from_i64_spec _) fun q hq => spec_bind (big_add p q) fun u hu => ?_
    rw [hs, big1, wrap_eq (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)] at hp
    rw [hp, hq, big2, wrap_eq (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)] at hu
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact ho.set (fun _ => by rw [hu, margin]; push_cast; ring) fun i _ ne y hy lt => hy (by omega)
  · intro it it' o en ho
    unfold samples.margins_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ho.mono fun i hi y hy => hy (by simpa [lb] using hi)⟩
omit L in
theorem Bigs.all {l n f} (h : Bigs l n f) : All l n fun i y => big y = f i := h
omit L in
theorem bigs_of {l n} {f : ℕ → ℤ} (h : All l n fun i y => big y = f i) : Bigs l n f := h
omit L in
theorem Holds.all {α β : Type} {R : α → β → Prop} {l n f} (h : Holds R l n f) : All l n fun i y => R y (f i) := h
omit L in
theorem holds_of {α β : Type} {R : α → β → Prop} {l n} {f : ℕ → β} (h : All l n fun i y => R y (f i)) : Holds R l n f := h

end Refine.GlazeSamples.Tags
