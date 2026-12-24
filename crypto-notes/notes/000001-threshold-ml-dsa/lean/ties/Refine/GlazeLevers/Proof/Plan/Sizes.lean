import Refine.GlazeLevers.Statement.Plan
import Refine.GlazeLevers.Proof.Session.Long
import Refine.GlazeLasting.Proof.Session.Gate
/-! # Plans, forms and lengths -/
noncomputable section
namespace Refine.GlazeLevers.Sums
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Glaze (Words64)
open GlazeLasting (productBits bits_small clog_small wide_of)
open GlazeLasting.Session (big_size clone_vec)
open MoulinUnaided.Wire (Form formOf formsOf)

theorem degree_val : glaze_lasting_samples.params.DEGREE.val = 256 := by simp [glaze_lasting_samples.params.DEGREE]
theorem kind_small (c : class.Class) : 47 ≤ (kind c).rows ∧ (kind c).rows ≤ 99 ∧ 59 ≤ (kind c).cut ∧ (kind c).cut ≤ 60 ∧ 74 ≤ (kind c).zBits ∧ (kind c).zBits ≤ 77 ∧
    cap c ≤ 65536 := by cases c <;> decide
theorem Plan.small (p : Plan) : 47 ≤ p.rows ∧ p.rows ≤ 99 ∧ 72 ≤ p.sb ∧ p.sb ≤ 73 := by have := kind_small p.cls; unfold Plan.rows Plan.sb; omega
theorem fits_small {p : Plan} (h : p.Fits) : p.samples ≤ 256 ∧ p.last ≤ p.samples ∧ p.groups ≤ 64 ∧ p.products.length ≤ 640 ∧ p.n = 256 * p.samples ∧ 0 < p.samples := by
  have := kind_small p.cls; obtain ⟨a, b, c, d, e, f, -⟩ := h; unfold Plan.n at *; omega
theorem fits_pairs {p : Plan} (h : p.Fits) : ∀ y ∈ p.products, y.1 < p.samples ∧ y.2 < p.samples := by
  intro y hy
  rw [← List.take_append_drop p.samples p.products, List.mem_append, h.2.2.2.2.2.2.1] at hy
  rcases hy with hy | hy
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; simpa using hj
  · have := h.2.2.2.2.2.2.2.1 y hy; omega
theorem widths {s : ℕ} (h : 2 ≤ s) (h' : s ≤ 32) : qb s = (s - 1).log2 + 1 ∧ 1 ≤ qb s ∧ qb s ≤ 5 ∧ s ≤ 2 ^ qb s ∧ yb s ≤ 6 ∧ s < 2 ^ yb s ∧ 2 ≤ cb s ∧ cb s ≤ 7 ∧
    productBits s = cb s + 43 := by
  unfold qb yb cb productBits; interval_cases s <;> decide +kernel
theorem ranked_succ (c s r : ℕ) : ranked (c + 1) s r = ranked c s r ++ if c % s = r then [c] else [] := by
  unfold ranked; rw [List.range_succ, List.filter_append, List.filter_singleton]; split <;> simp_all
theorem ranked_length {s r : ℕ} (h : r < s) (c : ℕ) : (ranked c s r).length = (c + s - 1 - r) / s := by
  induction c with
  | zero => simp [ranked]; omega
  | succ c ih =>
    rw [ranked_succ, List.length_append, ih, show c + 1 + s - 1 - r = c + s - 1 - r + 1 by omega, Nat.succ_div]
    have : s ∣ c + s - 1 - r + 1 ↔ c % s = r := by
      rw [show c + s - 1 - r + 1 = c + s - r by omega, ← Nat.modEq_iff_dvd' (by omega), Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt h, eq_comm]
    by_cases q : c % s = r <;> simp [q, this]
theorem ranked_le (c s r : ℕ) : (ranked c s r).length ≤ c := (List.length_filter_le ..).trans (by simp)
/-- The number j of a rank, and back. -/
theorem ranked_eq {s r : ℕ} (h : r < s) (c : ℕ) : ranked c s r = (List.range (ranked c s r).length).map (r + s * ·) := by
  induction c with
  | zero => simp [ranked]
  | succ c ih =>
    rw [ranked_succ]; split
    · next q =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, ← ih, ranked_length h]
      have := Nat.mod_add_div c s
      have e : (c + s - 1 - r) / s = c / s := by
        rw [show c + s - 1 - r = s - 1 + s * (c / s) by omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      simp [e]; omega
    · simpa using ih
theorem ranked_mem {c s r e : ℕ} : e ∈ ranked c s r ↔ e < c ∧ e % s = r := by simp [ranked]

theorem plan_clone (p) : session.Plan.Insts.CoreCloneClone.clone p = .ok p := by
  have : ∀ x, (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone x = ok x := fun x => by
    obtain ⟨y, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize x fun _ _ => rfl); rw [← h] at e; exact e
  simp [session.Plan.Insts.CoreCloneClone.clone, class.Class.Insts.CoreCloneClone.clone, clone_vec _ this, lift]
variable [C : Class.Laws] (p : session.Plan)
theorem rows_spec : session.Plan.rows p ⦃ r => r.val = (planOf p).rows ⦄ := spec_bind (C.constants _) fun _ h => (spec_ok _).2 h.2.1
theorem bits_spec : session.Plan.bits p ⦃ r => r.val = (planOf p).sb ⦄ := by
  have := kind_small p.class
  unfold session.Plan.bits session.WIDTH
  refine spec_bind (C.constants _) fun c h => ?_
  have := h.2.2.1
  step*
  simp_all [Plan.sb, planOf]
theorem first_spec (g : Usize) (hg : g.val ≤ 65) : session.Plan.first p g ⦃ r => r.val = (planOf p).first g.val ⦄ := by
  have := Plan.small (planOf p); have := big_size
  unfold session.Plan.first session.CLAIMS session.LANES glaze_lasting_samples.params.TOSSED Plan.first
  refine spec_bind (rows_spec p) fun i hi => ?_
  step*
theorem handed_spec (h : p.groups.val ≤ 64) : session.Plan.handed p ⦃ r => r.val = (planOf p).handed ⦄ := by
  unfold session.Plan.handed
  refine spec_bind (first_spec p _ (by omega)) fun i hi => spec_bind (rows_spec p) fun j hj => ?_
  unfold Plan.first at hi
  step*
  simp [Plan.handed, planOf]; omega
omit C in
theorem pads_spec (h : p.groups.val ≤ 64) : session.Plan.pads p ⦃ r => r.val = (planOf p).pads ⦄ := by
  have := big_size
  unfold session.Plan.pads session.CLAIMS session.LANES Plan.pads planOf
  step*
omit C in
theorem elements_spec (c : Usize) (b : U32) (h : c.val ≤ 2 ^ 16) : session.elements c b ⦃ v => formOf v = ⟨256 * c.val, b.val, 0⟩ ⦄ := by
  have := big_size; have := degree_val
  unfold session.elements moulin_core.pack.Vector.integers
  step as ⟨i, hi⟩
  simp [formOf, hi, degree_val]
omit C in
theorem width_spec (t : Usize) (h : 0 < t.val) (h' : t.val ≤ 32) : session.width t ⦃ r => r.val = t.val.log2 + 1 ⦄ := by
  have : t.val.log2 < 6 := (Nat.log2_lt (by omega)).2 (by omega)
  unfold session.width; step*
omit C in
theorem ranked_spec (c s r : Usize) (hc : c.val ≤ 2 ^ 16) (hs : s.val ≤ 32) (h : r.val < s.val) :
    session.ranked c s r ⦃ x => x.val = (ranked c.val s.val r.val).length ⦄ := by
  have := big_size
  unfold session.ranked; rw [ranked_length h]; step*
omit C in
theorem len_one {v n b} (hv : formOf v = ⟨256 * n, b, 0⟩) (h : n ≤ 2 ^ 16) (hb : b ≤ 128) :
    moulin_core.pack.len (Array.make 1#usize [v]).to_slice ⦃ r => r.val = 32 * n * b ⦄ := by
  have := big_size; have m : n * b ≤ 2 ^ 16 * 128 := Nat.mul_le_mul h hb
  have e : 256 * n * b = 256 * (n * b) := by ring
  have e' : 32 * n * b = 32 * (n * b) := by ring
  refine spec_mono (MoulinUnaided.Wire.len_spec ?_ ?_) fun r hr => ?_ <;> simp [formsOf, hv, MoulinUnaided.Wire.len, Form.len, *] at * <;> omega
omit C in
theorem fine_form {n b} (w : Words64) (h : n ≤ 2 ^ 16) (hb : b ≤ 128) : Form.Fine ⟨256 * n, b, 0⟩ ∧ Form.len ⟨256 * n, b, 0⟩ = 32 * n * b ∧ 32 * n * b ≤ 2 ^ 28 := by
  have wd := wide_of w; unfold MoulinUnaided.Wire.Wide at wd
  have m : n * b ≤ 2 ^ 16 * 128 := Nat.mul_le_mul h hb
  have e : 256 * n * b = 256 * (n * b) := by ring
  have e' : 32 * n * b = 32 * (n * b) := by ring
  simp only [Form.Fine, Form.len, e, e', wd]; omega

variable (h : (planOf p).Fits) (s : Usize) (h2 : 2 ≤ s.val) (h32 : s.val ≤ 32)
include h h2 h32
theorem sum_forms_spec : session.sum_forms p s ⦃ a => a.val.map formOf =
    [⟨256 * (planOf p).last, (planOf p).sb, 0⟩, ⟨256 * ((planOf p).samples - (planOf p).last), (planOf p).sb + qb s.val, 0⟩] ⦄ := by
  have f := fits_small h; have := Plan.small (planOf p); have wd := widths h2 h32
  simp only [planOf] at f
  unfold session.sum_forms
  refine spec_bind (bits_spec p) fun b hb => spec_bind (elements_spec _ _ (by omega)) fun v hv => ?_
  step as ⟨i, hi⟩
  refine spec_bind (bits_spec p) fun b' hb' => ?_
  step as ⟨t, ht⟩
  refine spec_bind (width_spec t (by omega) (by omega)) fun x hx => ?_
  rw [ht, ← wd.1] at hx
  step as ⟨y, hy⟩
  refine spec_bind (elements_spec _ _ (by omega)) fun u hu => (spec_ok _).2 ?_
  simp [hv, hu, hb, hy, hb', hx, hi, planOf]
omit C in
theorem quotient_form_spec (r : Usize) (hr : r.val < s.val) :
    session.quotient_form p s r ⦃ v => formOf v = ⟨256 * (ranked (planOf p).last s.val r.val).length, qb s.val, 0⟩ ⦄ := by
  have f := fits_small h; have wd := widths h2 h32; have := ranked_le p.last.val s.val r.val
  simp only [planOf] at f
  unfold session.quotient_form
  refine spec_bind (ranked_spec _ _ _ (by omega) h32 hr) fun i hi => ?_
  step as ⟨t, ht⟩
  refine spec_bind (width_spec t (by omega) (by omega)) fun x hx => spec_mono (elements_spec _ _ (by omega)) fun v hv => ?_
  rw [hv, hi, hx, ht, wd.1]; rfl
omit C in
theorem carry_form_spec (r : Usize) (hr : r.val < s.val) :
    session.carry_form p s r ⦃ v => formOf v = ⟨256 * (ranked (planOf p).products.length s.val r.val).length, yb s.val, 0⟩ ⦄ := by
  have f := fits_small h; have := ranked_le (planOf p).products.length s.val r.val
  have e : p.products.len.val = (planOf p).products.length := by simp [planOf, twos]
  unfold session.carry_form
  refine spec_bind (ranked_spec _ _ _ (by omega) h32 hr) fun i hi => spec_bind (width_spec s (by omega) h32) fun x hx => ?_
  rw [e] at hi
  exact spec_mono (elements_spec _ _ (by omega)) fun v hv => by rw [hv, hi, hx]; rfl
omit C h in
theorem carry_bits_spec (P : GlazeSamples.Bits) : session.carry_bits s ⦃ r => r.val = cb s.val ⦄ := by
  have wd := widths h2 h32
  unfold session.carry_bits
  refine spec_bind (P s h2 h32) fun i hi => ?_
  step*
omit C in
theorem tops_spec (B : GlazeSamples.Bits) {β} {k : _ → Result β} {post} (next : ∀ v, formOf v = ⟨256 * (planOf p).products.length, cb s.val, 0⟩ → k v ⦃ post ⦄) :
    (do let i ← session.carry_bits s; let v ← session.elements p.products.len i; k v) ⦃ post ⦄ := by
  have f := fits_small h
  have e : p.products.len.val = (planOf p).products.length := by simp [planOf, twos]
  exact spec_bind (carry_bits_spec s h2 h32 B) fun i hi => spec_bind (elements_spec _ _ (by omega)) fun v hv => next v (by rw [hv, e, hi])
theorem lengths_spec (B : GlazeSamples.Bits) (r : Usize) (hr : r.val < s.val) : let P := planOf p
    session.sent_samples p ⦃ x => x.val = P.sentSamples ⦄ ∧ session.summed p s ⦃ x => x.val = P.summed s.val ⦄ ∧
    session.quotients p s r ⦃ x => x.val = P.quotients s.val r.val ⦄ ∧ session.sent_bits p s ⦃ x => x.val = P.sentBits s.val ⦄ ∧
    session.carries p s r ⦃ x => x.val = P.carries s.val r.val ⦄ := by
  have f := fits_small h; have sm := Plan.small (planOf p); have wd := widths h2 h32; have := big_size
  have a := ranked_le (planOf p).last s.val r.val; have b := ranked_le (planOf p).products.length s.val r.val
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold session.sent_samples
    refine spec_bind (bits_spec p) fun b hb => spec_bind (elements_spec _ _ (by have := f.1; simp only [planOf] at this; omega)) fun v hv => ?_
    simp only [lift, bind_tc_ok]
    exact len_one (hb ▸ hv) (by have := f.1; simp only [planOf] at this; omega) (by omega)
  · unfold session.summed
    refine spec_bind (sum_forms_spec p h s h2 h32) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    have m1 : (planOf p).last * (planOf p).sb ≤ 256 * 73 := Nat.mul_le_mul (by omega) (by omega)
    have m2 : ((planOf p).samples - (planOf p).last) * ((planOf p).sb + qb s.val) ≤ 256 * 78 := Nat.mul_le_mul (by omega) (by omega)
    refine spec_mono (MoulinUnaided.Wire.len_spec ?_ ?_) fun r hr => ?_ <;>
      simp only [formsOf, Array.val_to_slice, ha, MoulinUnaided.Wire.len, Form.len, Plan.summed, Nat.mul_assoc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at * <;> omega
  · unfold session.quotients
    refine spec_bind (quotient_form_spec p h s h2 h32 r hr) fun v hv => ?_
    simp only [lift, bind_tc_ok]; exact len_one hv (by omega) (by omega)
  · unfold session.sent_bits
    refine tops_spec p h s h2 h32 B fun v hv => ?_
    simp only [lift, bind_tc_ok]; exact len_one hv (by omega) (by omega)
  · unfold session.carries
    refine spec_bind (carry_form_spec p h s h2 h32 r hr) fun v hv => ?_
    simp only [lift, bind_tc_ok]; exact len_one hv (by omega) (by omega)

end Refine.GlazeLevers.Sums
