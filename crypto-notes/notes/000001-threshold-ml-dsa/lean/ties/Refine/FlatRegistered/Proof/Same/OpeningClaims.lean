-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningAbs
import Refine.FlatRegistered.Proof.Same.OpeningPlain
/-! # Layouts and claims -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Rust (range_loop)
variable {n : ℕ} {p q : ℕ → L} {y : Flat203.Layout}

theorem log_rows_spec {ly : pins.Layout} (h : LayoutIs ly y) : ly.log_rows ⦃ r => r.val = y.rows ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold pins.Layout.log_rows Flat203.Layout.rows
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  omega
theorem log_columns_spec {ly : pins.Layout} (h : LayoutIs ly y) : ly.log_columns ⦃ r => r.val = y.columns ⦄ := by
  have hr := log_rows_spec h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold pins.Layout.log_columns Flat203.Layout.columns
  step as ⟨a, ha⟩
  step with hr as ⟨b, hb⟩
  have : y.rows ≤ y.slotBits + y.wordBits := by unfold Flat203.Layout.rows; omega
  step as ⟨d, hd⟩
  omega
theorem powers_of_x_spec : claims.powers_of_x ⦃ r => Pt IsL r.val 64 fun i => algebraMap K L (Fields.word (2 ^ i)) ⦄ := by
  unfold claims.powers_of_x claims.powers_of_x_loop
  refine push_pt0 _ _ _ _ rfl _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [claims.powers_of_x_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    refine ⟨a, w, rfl, hw, ?_⟩
    have : k.val = 2 ^ i.val := by
      rw [hk, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      rw [size64]; exact Nat.pow_lt_pow_right (by norm_num) hi
    rw [IsL, ha, toK, this]
  · intro it it' v e
    simp only [claims.powers_of_x_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem bits_table_spec {x : claims.Claim} {cl : Flat203.Claim L} (h : OpenClaimIs y x cl) :
    x.bits.table ⦃ r => Pt IsL r.val 64 cl.bits ⦄ := by
  obtain ⟨-, -, -, h⟩ := h
  unfold claims.BitWeights.table
  split <;> rename_i e <;> simp only [e] at h
  · obtain ⟨bp, h1, h2⟩ := h
    exact WP.spec_mono (eq_table_spec _ h1.deref (by norm_num)) fun r hr => hr.congr fun i hi => (h2 i hi).symm
  · exact WP.spec_mono powers_of_x_spec fun r hr => hr.congr fun i hi => (h i hi).symm
/-- The two points stand for the row and the column of the claim. -/
def SplitIs (y : Flat203.Layout) (x : alloc.vec.Vec e.E × alloc.vec.Vec e.E) (cl : Flat203.Claim L) : Prop :=
  Pt IsL x.1.val y.rows (y.rowOf cl) ∧ Pt IsL x.2.val y.columns (y.columnOf cl)
theorem split_claim_spec {ly : pins.Layout} (h : LayoutIs ly y) {x : claims.Claim} {cl : Flat203.Claim L}
    (hc : OpenClaimIs y x cl) : x.split ly ⦃ r => ∃ v, r = some v ∧ SplitIs y v cl ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨c1, c2, -, c4⟩ := hc
  have l1 := c1.1
  have l2 := c2.1
  have hf : x.bits.fits = ok true := by
    unfold claims.BitWeights.fits
    split <;> rename_i e <;> simp only [e] at c4
    · obtain ⟨bp, h1, -⟩ := c4
      have := h1.1
      simp only [ok.injEq, decide_eq_true_eq]; scalar_tac
    · rfl
  unfold claims.Claim.split
  rw [if_neg (by simp; scalar_tac), if_neg (by simp; scalar_tac), hf]
  simp only [bind_tc_ok, if_true]
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq s s1 (by scalar_tac) as ⟨v, hv⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq s2 s3 (by scalar_tac) as ⟨v1, hv1⟩
  refine ⟨_, rfl, ?_, ?_⟩
  · show Pt IsL v.val _ _
    have := (c1.take (a := y.rowSlotBits) (by omega)).append (c2.take (a := y.wordBits - y.columnWordBits) (by omega))
    rw [show y.rows = y.rowSlotBits + (y.wordBits - y.columnWordBits) by unfold Flat203.Layout.rows; omega, hv]
    refine Pt.congr (p := cat y.rowSlotBits cl.slot cl.word) ?_ fun _ _ => rfl
    simpa [hs, hs1, h3, hw, h2, h4, List.slice] using this
  · show Pt IsL v1.val _ _
    have := (c2.drop (y.wordBits - y.columnWordBits)).append (c1.drop y.rowSlotBits)
    rw [show y.wordBits - (y.wordBits - y.columnWordBits) = y.columnWordBits by omega] at this
    rw [show y.columns = y.columnWordBits + (y.slotBits - y.rowSlotBits) by
      unfold Flat203.Layout.columns Flat203.Layout.rows; omega, hv1]
    refine Pt.congr (p := cat y.columnWordBits (fun i => cl.word (y.wordBits - y.columnWordBits + i))
      fun i => cl.slot (y.rowSlotBits + i)) ?_ fun _ _ => rfl
    simpa [hs2, hs3, h3, hw, h2, h4] using this
theorem splits_spec {ly : pins.Layout} (h : LayoutIs ly y) (cl : Slice claims.Claim) {cs : ℕ → Flat203.Claim L}
    (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) : opening.splits ly cl ⦃ r =>
      ∃ v, r = .Ok v ∧ v.length = cl.length ∧ ∀ t (ht : t < v.val.length), SplitIs y v.val[t] (cs t) ⦄ := by
  unfold opening.splits opening.splits_loop
  refine range_loop _ cl.length (fun j (v : alloc.vec.Vec (alloc.vec.Vec e.E × alloc.vec.Vec e.E)) => Pt (SplitIs y) v.val j cs)
    _ _ _ (by simp) (by simp) Pt.nil ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.splits_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine WP.spec_bind (split_claim_spec h (hx ▸ hc i hi)) ?_
    rintro _ ⟨sp, rfl, hsp⟩
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    dsimp only
    step as ⟨w, hw⟩
    exact ⟨w, rfl, hw ▸ (hv.push hsp).congr fun j _ => by rw [Function.update_eq_self]⟩
  · intro it v e hv
    simp only [opening.splits_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, v, rfl, hv.1, fun t ht => hv.get ht⟩
theorem values_spec (cl : Slice claims.Claim) {cs : ℕ → Flat203.Claim L}
    (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) :
    opening.values cl ⦃ r => Pt IsL r.val cl.length fun t => (cs t).value ⦄ := by
  unfold opening.values opening.values_loop
  refine push_pt0 _ _ _ _ (by simp) _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.values_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    exact ⟨_, w, rfl, hw, hx ▸ (hc i hi).2.2.1⟩
  · intro it it' v e
    simp only [opening.values_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem weights_at_spec (cl : Slice claims.Claim) (sp : Slice (alloc.vec.Vec e.E × alloc.vec.Vec e.E)) (row column bit : Slice e.E)
    {cs : ℕ → Flat203.Claim L} {pr pc pb : ℕ → L} (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t))
    (hs : sp.length = cl.length ∧ ∀ t (ht : t < sp.val.length), SplitIs y sp.val[t] (cs t)) (hr : Pt IsL row.val y.rows pr)
    (hcol : Pt IsL column.val y.columns pc) (hb : Pt IsL bit.val 6 pb) : opening.weights_at cl sp row column bit ⦃ r =>
      Pt IsL r.val cl.length fun t => eqPt y.rows (y.rowOf (cs t)) pr * eqPt y.columns (y.columnOf (cs t)) pc *
        ext 6 (cs t).bits pb ⦄ := by
  unfold opening.weights_at opening.weights_at_loop
  refine push_pt0 _ _ _ _ (by simp) _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.weights_at_loop.body, e, bind_tc_ok]
    have hi' : i.val < sp.val.length := by have := hs.1; scalar_tac
    have hx : sp.index_usize i ⦃ z1 z2 => SplitIs y (z1, z2) (cs i.val) ⦄ :=
      WP.spec_mono (Slice.index_usize_spec sp i hi') fun z hz => hz ▸ hs.2 i hi'
    step with hx as ⟨z1, z2, s1⟩
    step with eq_eval_spec _ row s1.1.deref hr as ⟨a, ha⟩
    step with hx as ⟨z3, z4, s2⟩
    step with eq_eval_spec _ column s2.2.deref hcol as ⟨b, hb'⟩
    step as ⟨d, hd⟩
    step as ⟨x, hx'⟩
    step with bits_table_spec (hx' ▸ hc i hi) as ⟨tb, htb⟩
    step with mle_spec tb.deref bit htb.deref hb (by norm_num) (by norm_num) as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨w, hw⟩
    exact ⟨g, w, rfl, hw, by rw [IsL, hg, hd, ha, hb', hf]; rfl⟩
  · intro it it' v e
    simp only [opening.weights_at_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem half_claims_spec (b : link.BitClaim) (x : claims.Sample) {pl wp bp sl sw : ℕ → L} {v v' : L}
    (hb : Pt IsL b.slot.val y.slotBits pl ∧ Pt IsL b.word.val y.wordBits wp ∧ Pt IsL b.bit.val 6 bp ∧ IsL b.value v)
    (hx : SampleIs x y.slotBits y.wordBits sl sw v') : claims.half_claims b x ⦃ r =>
      r.length = 2 ∧ ∀ t (ht : t < r.val.length), OpenClaimIs y r.val[t]
        (if t = 0 then ⟨sl, sw, fun i => algebraMap K L (Fields.word (2 ^ i)), v'⟩ else ⟨pl, wp, eqv 6 bp, v⟩) ⦄ := by
  unfold claims.half_claims
  simp only [vec_clone_eq e.E.Insts.CoreCloneClone clone_eq, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have e : w.val = [⟨x.slot, x.word, .Word, x.value⟩, ⟨b.slot, b.word, .Eq b.bit, b.value⟩] := by simp [hw, hu]
  refine ⟨by simp [e], fun t ht => ?_⟩
  simp only [e] at ht ⊢
  obtain rfl | rfl : t = 0 ∨ t = 1 := by simp at ht; omega
  · exact ⟨hx.1, hx.2.1, hx.2.2, fun _ _ => rfl⟩
  · exact ⟨hb.1, hb.2.1, hb.2.2.2, bp, hb.2.2.1, fun _ _ => rfl⟩
theorem risen_spec (u : e.E) (x : Slice e.E) (h : Pt IsL x.val n p) :
    opening.rising u x ⦃ r => toL r = ∑ t ∈ range n, toL u ^ t * p t ⦄ := by
  unfold opening.rising opening.rising_loop
  have hl : x.len.val = n := by simpa using h.1
  refine range_loop _ n (fun j z => toL z = ∑ t ∈ range j, toL u ^ t * p (n - j + t)) _ _ _ hl
    (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' z hi e hz
    simp only [opening.rising_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step with slice_get h k' (by omega) as ⟨b, hb⟩
    step as ⟨d, hd⟩
    exact ⟨d, rfl, by rw [hd, ha, hb, hz, hk', hk, hl, horner_step _ _ hi]⟩
  · intro it z e hz
    simp only [opening.rising_loop.body, e, bind_tc_ok]
    exact ⟨z, rfl, by simpa using hz⟩
theorem falling_spec (u : e.E) (x : Slice e.E) (h : Pt IsL x.val n p) :
    opening.falling u x ⦃ r => toL r = ∑ t ∈ range n, toL u ^ (n - 1 - t) * p t ⦄ := by
  unfold opening.falling opening.falling_loop
  have hl : x.len.val = n := by simpa using h.1
  refine range_loop _ n (fun j z => toL z = ∑ t ∈ range j, toL u ^ (j - 1 - t) * p t) _ _ _ hl
    (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' z hi e hz
    simp only [opening.falling_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with slice_get h i hi as ⟨b, hb⟩
    step as ⟨d, hd⟩
    refine ⟨d, rfl, ?_⟩
    rw [hd, ha, hb, hz, sum_range_succ, sum_mul, show i.val + 1 - 1 - i.val = 0 by omega, pow_zero, one_mul]
    congr 1
    exact sum_congr rfl fun t ht => by
      rw [show i.val + 1 - 1 - t = i.val - 1 - t + 1 by have := mem_range.1 ht; omega, pow_succ]; ring
  · intro it z e hz
    simp only [opening.falling_loop.body, e, bind_tc_ok]
    exact ⟨z, rfl, hz⟩

end Refine.FlatRegistered.Code
