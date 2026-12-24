import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Rust.MoulinMajorityFull.Funs.PackedCheck
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def quad4 (f : ℕ → Moulin.Fp) (e : ℕ) : Check.Kp := ofCoords fun c => f (8 * e + c)

theorem at_quad {values : Slice field.Fp} {n : ℕ} {f : ℕ → Moulin.Fp} (hv : Check.Tab Check.IsP values.val n f) (i : Usize)
    (hi : 8 * i.val + 8 ≤ n) : field.Ext.at 8#usize 7#usize Moulin_majority_fullFieldScalar values i ⦃ r => Check.Is4 r (quad4 f i.val) ⦄ := by
  have hl := hv.len
  refine spec_mono (kp_at_spec values i (by omega) fun x hx => ?_) fun r ⟨hr, hc⟩ => ⟨hr, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (hv.get j hj).1
  · unfold kpOf quad4
    congr 1; funext c
    have := (hv.get (8 * i.val + c.val) (by omega)).2
    rw [← this, ← hc c]; rfl

theorem unmasked_spec {sums masks : Slice field.Fp} {n m : ℕ} {S M : ℕ → Moulin.Fp} (hs : Check.Tab Check.IsP sums.val n S)
    (hm : Check.Tab Check.IsP masks.val m M) (h4 : 8 * (n / 8) ≤ m) :
    packed.check.unmasked sums masks ⦃ h => Check.Tab Check.Is4 h.val (n / 8) fun e => quad4 S e + quad4 M e ⦄ := by
  have hl := hs.len
  unfold packed.check.unmasked
  simp only [secret.Secret.new, bind_tc_ok]
  step as ⟨q, eq⟩
  step as ⟨q2, eq2⟩
  have hq2 : q2.val = n / 8 := by rw [eq2]; simp [hl]
  unfold packed.check.unmasked_loop
  refine Check.span_loop _ (fun j (h : secret.Secret (alloc.vec.Vec field.Kp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from h).val j fun e => quad4 S e + quad4 M e) _ _ _ _ (by scalar_tac)
    (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.Is4) _) ?_ ?_
  · rintro e it it' h - hlt e1 hh
    have he : e.val < n / 8 := by rw [← hq2]; exact hlt
    simp only [packed.check.unmasked_loop.body, e1, bind_tc_ok]
    step with at_quad hs e (by omega) as ⟨a, ha⟩
    step with at_quad hm e (by omega) as ⟨b, hb⟩
    step as ⟨s, hs1, es⟩
    step with Audit.secret_push _ h s (by have := hh.len; scalar_tac) as ⟨h1, eh1⟩
    refine ⟨h1, rfl, ?_⟩
    rw [eh1]
    exact hh.push ⟨hs1, by rw [es, ha.2, hb.2]⟩
  · rintro it it' h e1 hh
    simp only [packed.check.unmasked_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hq2]; exact hh⟩
theorem tab_words {x : field.Kp} {v : Check.Kp} (h : Check.Is4 x v) (j : ℕ) :
    Check.Tab Check.IsP x.val 8 fun i => flatten (fun _ => v) (8 * j + i) := by
  refine ⟨by simp [x.property], fun i hi => ⟨h.1 ⟨i, by simpa [x.property] using hi⟩, ?_⟩⟩
  have hi4 : i < 8 := by simpa [x.property] using hi
  have e4 : (Fin.ofNat 8 (8 * j + i) : Fin 8) = ⟨i, hi4⟩ := by ext; simp; omega
  show fpOf x.val[i] = Check.coords v (Fin.ofNat 8 (8 * j + i))
  rw [← h.2, e4, coords_kpOf]
  rfl

theorem both_sent_spec {mu : field.Kp} {μ : Check.Kp} (hmu : Check.Is4 mu μ) {first : Slice field.Kp} {n : ℕ} {A : ℕ → Check.Kp}
    (hf : Check.Tab Check.Is4 first.val n A) {weight : U64} (hw : FpOk weight) {second : Slice field.Kp} {m : ℕ}
    {B : ℕ → Check.Kp} (hs : Check.Tab Check.Is4 second.val m B) {masks : Slice field.Fp} {m' : ℕ} {M : ℕ → Moulin.Fp}
    (hm : Check.Tab Check.IsP masks.val m' M) (hmm : 8 * m ≤ m') (hn : 8 * n < 2 ^ 32) :
    packed.check.both_sent mu first weight second masks ⦃ v => Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from v).val (8 * n)
      (flatten fun e => μ * A e + if e < m then fpOf weight • (B e - quad4 M e) else 0) ⦄ := by
  have hl := hf.len; have hsl := hs.len
  unfold packed.check.both_sent
  simp only [secret.Secret.new, bind_tc_ok]
  have hb : 8 * first.len.val ≤ Usize.max := by simp only [Slice.len_val, hl]; have := Audit.usize_big; omega
  step as ⟨q, eq⟩
  unfold packed.check.both_sent_loop
  refine Check.span_loop _ (fun j (v : secret.Secret (alloc.vec.Vec field.Fp)) =>
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from v).val (8 * j)
        (flatten fun e => μ * A e + if e < m then fpOf weight • (B e - quad4 M e) else 0)) _ _ _ _ (by scalar_tac)
    (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.IsP) _) ?_ ?_
  · rintro e it it' v - hlt e1 hv
    have he : e.val < n := by simpa [hl] using hlt
    simp only [packed.check.both_sent_loop.body, e1, bind_tc_ok]
    step with Check.tab_slice first e hf he as ⟨a, ha⟩
    step as ⟨p, hp, ep⟩
    have hX : ∃ s, (if e < second.len then (do
          let f1 ← Slice.index_usize second e
          let f2 ← field.Ext.at 8#usize 7#usize Moulin_majority_fullFieldScalar masks e
          let f3 ← field.Ext.Insts.CoreOpsArithSubExtExt.sub Moulin_majority_fullFieldScalar f1 f2
          let f4 ← field.Ext.scale Moulin_majority_fullFieldScalar f3 weight
          field.Ext.Insts.CoreOpsArithAddExtExt.add Moulin_majority_fullFieldScalar p f4) else ok p) = ok s ∧
        Check.Is4 s (μ * A e.val + if e.val < m then fpOf weight • (B e.val - quad4 M e.val) else 0) := by
      split_ifs with h1 h2 h2
      · have h2' : e.val < m := by simpa [hsl] using h1
        obtain ⟨b, eb, hb⟩ := spec_imp_exists (Check.tab_slice second e hs h2')
        obtain ⟨c, ec, hc⟩ := spec_imp_exists (at_quad hm e (by omega))
        obtain ⟨d, ed, hd, fd⟩ := spec_imp_exists (kp_sub_spec b c hb.1 hc.1)
        obtain ⟨g, eg, hg, fg⟩ := spec_imp_exists (kp_scale_spec d weight hd hw)
        obtain ⟨s, es, hs', fs⟩ := spec_imp_exists (kp_add_spec p g hp hg)
        refine ⟨s, by simp [eb, ec, ed, eg, es], hs', ?_⟩
        rw [fs, fg, fd, ep, hmu.2, ha.2, hb.2, hc.2]
      · exact absurd (by simpa [hsl] using h1) h2
      · exact absurd (by simpa [hsl] using h2) h1
      · exact ⟨p, rfl, hp, by rw [ep, hmu.2, ha.2, add_zero]⟩
    obtain ⟨s, es, hs'⟩ := hX
    rw [es, bind_tc_ok]
    simp only [lift, bind_tc_ok]
    have hvl : v.val.length = 8 * e.val := hv.len
    have hbig := Audit.usize_big
    step with Audit.secret_extend field.Fp.Insts.ZeroizeDefaultIsZeroes (fun _ => rfl) v (Array.to_slice s)
      (by simp only [Array.to_slice, hvl]; simp; omega) as ⟨v1, ev1⟩
    refine ⟨v1, rfl, ?_⟩
    have hts : (Array.to_slice s).val = s.val := by simp [Array.to_slice]
    rw [ev1, show 8 * (e.val + 1) = 8 * e.val + 8 by ring, hts]
    refine hv.append ((tab_words hs' e.val).congr fun i hi => ?_)
    unfold flatten
    rw [show (8 * e.val + i) / 8 = e.val by omega]
  · rintro it it' v e1 hv
    simp only [packed.check.both_sent_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hv⟩
theorem starts_spec (k1 : Usize) (h : 16 * k1.val + 32 ≤ Usize.max) :
    packed.check.starts k1 ⦃ a => a.val.map (·.val) = [32, 16 * k1.val + 16, 16 * k1.val + 32] ⦄ := by
  unfold packed.check.starts
  step*
  simp [*]

theorem pair_at_spec {values : Slice field.Fp} {n : ℕ} {f : ℕ → Moulin.Fp} (hv : Check.Tab Check.IsP values.val n f) (e : Usize)
    (he : 8 * e.val + 16 ≤ n) :
    packed.check.pair_at values e ⦃ p => Check.Tab Check.Is4 p.val 2 fun j => quad4 f (e.val + j) ⦄ := by
  unfold packed.check.pair_at
  step with at_quad hv e (by omega) as ⟨a, ha⟩
  step as ⟨i, ei⟩
  step with at_quad hv i (by omega) as ⟨b, hb⟩
  refine ⟨by simp, fun j hj => ?_⟩
  have hj2 : j < 2 := by simpa using hj
  interval_cases j
  · simpa using ha
  · simpa [ei] using hb

theorem check_slot_points_spec (k : Usize) (h1 : 1 ≤ k.val) (hk : k.val ≤ 256) :
    packed.check.slot_points k ⦃ v => Check.Tab Check.IsP v.val k.val fun s => (slotAt s : Moulin.Fp) ⦄ := by
  unfold packed.check.slot_points
  have z := fp_zero
  have hcap : (alloc.vec.Vec.with_capacity field.Fp k).val.length < Usize.max := by
    simp [alloc.vec.Vec.with_capacity]; scalar_tac
  step as ⟨v0, ev0⟩
  unfold packed.check.slot_points_loop
  refine Check.span_loop _ (fun j (v : alloc.vec.Vec field.Fp) => Check.Tab Check.IsP v.val j fun s => (slotAt s : Moulin.Fp))
    _ _ _ _ h1 ?_ ?_ ?_
  · rw [ev0]
    exact ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by
      have : i = 0 := by simpa [alloc.vec.Vec.with_capacity] using hi
      subst this; exact ⟨by simpa [alloc.vec.Vec.with_capacity] using z.1, by simp [alloc.vec.Vec.with_capacity, slotAt]; exact z.2⟩⟩
  · rintro s it it' v hs1 hlt e1 hv
    have hs1' : 1 ≤ s.val := by simpa using hs1
    simp only [packed.check.slot_points_loop.body, e1, bind_tc_ok, lift]
    have hc := Check.hcast_small s (by scalar_tac)
    step as ⟨i1, ei1⟩
    step with fpLaws.small i1 as ⟨f, hf, ef⟩
    step as ⟨v1, ev1⟩
    refine ⟨v1, rfl, ?_⟩
    rw [ev1]
    refine hv.push ⟨hf, ?_⟩
    show fpLaws.val f = _
    rw [ef, ei1, hc, slotAt, if_neg (by omega)]
    push_cast; ring
  · rintro it it' v e1 hv
    simp only [packed.check.slot_points_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
end Refine.MoulinMajorityFull.Packed
