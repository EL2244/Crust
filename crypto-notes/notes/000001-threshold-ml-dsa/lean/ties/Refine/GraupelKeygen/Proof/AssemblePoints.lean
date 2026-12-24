import Refine.GraupelKeygen.Proof.AssembleRows
import Refine.GraupelReshare.Proof.Values
import Refine.GraupelFhe.Proof.More
import Refine.GraupelFhe.Proof.Ring
/-! # src/late.rs: the points in the reply to round 24 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Assemble

omit X in theorem sizes_spec (s : late.Late) {C} (h : ComIs s.committee C) : late.Late.sizes s ⦃ r => r.1.val = C.T ∧ r.2.val = C.N ⦄ := by
  unfold late.Late.sizes
  step as ⟨t, ht⟩
  exact ⟨by rw [ht, ← h.1]; simp, by simp [Committee.N, ← h.2.2, owned]⟩
omit X in theorem place_lt {c ch} {N : ℕ} (h : ChannelIs c ch) (hp : ch.party) (hN : ch.parties = first N) : ch.place < N := by
  have := (h.keys hp).1
  rw [hN] at this
  simpa [Parties.places, first] using this
omit X in theorem coming_spec (s : late.Late) (C : Committee) (h : ComIs s.committee C) (hv : C.T ≤ C.N ∧ C.N ≤ 128) {me}
    (hp : s.channel.place.val = me) (hme : me < C.N) :
    late.Late.coming s ⦃ n => n.val = ((Finset.range C.T).filter (C.Travels · me)).card ⦄ := by
  have := @usize_big
  unfold late.Late.coming
  refine spec_bind (sizes_spec s h) fun ⟨t, n⟩ ⟨ht, hn⟩ => ?_
  dsimp only at ht hn
  unfold late.Late.coming_loop
  refine index_loop _ (fun k (c : Usize) => c.val = ((Finset.range k).filter (C.Travels · me)).card) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' c hi e hc
    simp only [late.Late.coming_loop.body, e, bind_tc_ok]
    refine spec_bind (travels_spec i _ t n C ht hn (by omega) (by omega) (by omega)) fun b hb => ?_
    have le : c.val ≤ i.val := hc ▸ (Finset.card_filter_le _ _).trans (by simp)
    rw [hp] at hb
    step as ⟨x, hx⟩
    have ex : x.val = if C.Travels i.val me then 1 else 0 := by
      rw [hx]; cases b <;> simp_all
    have : x.val ≤ 1 := by rw [ex]; split <;> omega
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hc, ex, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  · rintro it it' c e hc
    simp only [late.Late.coming_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht ▸ hc⟩

omit X in theorem add_point_spec {ring} (hr : IsRing ring) (sum : Slice U32) (y : Slice U8) (x : ℕ → ZQ) (h : Limbs 15420 sum.val x) :
    late.add_point (.Ok ()) ring sum y ⦃ r => if Fits (formsQ 15420) (bytes y.val) then
      r.1 = .Ok () ∧ Limbs 15420 r.2.val (x + readPoint (bytes y.val)) else r.1 = .Err .Form ⦄ := by
  unfold late.add_point
  simp only [branch_ok, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (Refine.GraupelReshare.read_any y n (by omega)) fun o ho => ?_
  rw [hn] at ho
  rcases o with p | e
  · obtain ⟨z, hz, ez⟩ := ho
    have fits : Fits (formsQ 15420) (bytes y.val) := ez ▸ fits_limbBytes z
    step as ⟨v, hv⟩
    refine spec_bind (GraupelFhe.Ring.add_limbs hr sum _ 15420 x z h (by rw [deref_val, hv]; exact hz)) fun a ha => (spec_ok _).2 ?_
    rw [if_pos fits]
    exact ⟨rfl, limbs_congr ha fun k hk => by
      rw [Refine.GraupelReshare.limbBytes_inj (ez.trans (limbBytes_readPoint fits).symm) k hk]; rfl⟩
  · refine (spec_ok _).2 ?_
    rw [if_neg fun c => ho.2 _ (limbBytes_readPoint c)]

omit X in theorem assemble_loop_spec (w : Wide) {ring} (hr : IsRing ring) (s : late.Late) (c : Usize) (y : Slice U8) (x : ℕ → ZQ)
    (hc : c.val ≤ 128) (hy : y.val.length = pointBytes * c.val) (h : Limbs 15420 s.points.val.val x) :
    late.Late.assemble_loop ⟨0#usize, c⟩ s ring (.Ok ()) y ⦃ r => let got := cut (List.replicate c.val pointBytes) (bytes y.val)
      ∃ z, r.1 = { s with points := z } ∧ if ∀ x ∈ got, Fits (formsQ 15420) x then
        r.2 = .Ok () ∧ Limbs 15420 z.val.val (x + (got.map readPoint).sum) else r.2 = .Err .Form ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  set got := cut (List.replicate c.val pointBytes) (bytes y.val) with eg
  have lg : got.length = c.val := by simp [eg]
  unfold late.Late.assemble_loop
  refine index_loop _ (fun k (p : late.Late × core.result.Result Unit Abort) => ∃ z, p.1 = { s with points := z } ∧
    ((∀ x ∈ got.take k, Fits (formsQ 15420) x) ∧ p.2 = .Ok () ∧ Limbs 15420 z.val.val (x + ((got.take k).map readPoint).sum) ∨
      (¬ ∀ x ∈ got, Fits (formsQ 15420) x) ∧ p.2 = .Err .Form)) _ _ _ _ (by simp) ⟨s.points, rfl, .inl ⟨by simp, rfl, by simpa using h⟩⟩ ?_ ?_
  · rintro k it it' ⟨_, d⟩ hk e ⟨z, rfl, hI⟩
    dsimp only at hI
    simp only [late.Late.assemble_loop.body, e, bind_tc_ok, Refine.Graupel.Residues.zz_mut, Std.lift, alloc.vec.Vec.deref_mut,
      Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨k1, hk1⟩
    step as ⟨i', hi'⟩
    step as ⟨b, hb⟩
    have := Nat.mul_le_mul_left 323820 (show k.val + 1 ≤ c.val by omega)
    simp only [pointBytes] at hy
    refine spec_bind (slice_range y (by rw [ha, hb, hi, hi', hk1]; omega) (by rw [hb, hi', hk1]; omega)) fun p hp => ?_
    have hk' : k.val < got.length := by omega
    have ep : bytes p.val = got[k.val] := by
      have := cut_getD (List.replicate c.val pointBytes) (bytes y.val) k.val
      rw [← eg, List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by simpa using hk)] at this
      rw [hp, this, ha, hb, hi, hi', hk1]
      simp [min_eq_left hk.le, Nat.mul_add, Nat.mul_comm]
    rcases hI with ⟨f, rfl, hz⟩ | ⟨f, rfl⟩
    · refine spec_bind (add_point_spec hr z.val.slice p _ hz) fun ⟨d', s2⟩ hd => (spec_ok _).2 ⟨_, rfl, _, rfl, ?_⟩
      rw [ep] at hd
      rw [List.take_succ_eq_append_getElem hk']
      split at hd
      · rename_i c
        refine .inl ⟨fun x hx => ?_, hd.1, by
          rw [List.map_append, List.sum_append, ← add_assoc, List.map_singleton, List.sum_singleton]; exact hd.2⟩
        rcases List.mem_append.1 hx with hx | hx
        exacts [f x hx, List.mem_singleton.1 hx ▸ c]
      · rename_i c
        exact .inr ⟨fun all => c (all _ (List.getElem_mem hk')), hd⟩
    · simp only [late.add_point, branch_err, residual_err, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, _, rfl, .inr ⟨f, rfl⟩⟩
  · rintro it it' ⟨_, d⟩ e ⟨z, rfl, hI⟩
    simp only [late.Late.assemble_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, z, rfl, ?_⟩
    rw [List.take_of_length_le lg.le] at hI
    rcases hI with ⟨f, h⟩ | ⟨f, h⟩
    · rwa [if_pos f]
    · rwa [if_neg f]
end Assemble
end Refine.GraupelKeygen
