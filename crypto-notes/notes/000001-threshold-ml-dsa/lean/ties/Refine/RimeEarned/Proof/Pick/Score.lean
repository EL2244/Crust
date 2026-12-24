import Refine.RimeEarned.Proof.Pick.Base
/-! # Widths and scores of candidates -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
/-- The entries hold the widths w. -/
def IsWidths (ρ : Row) (v : List pick.Width) (w : ℕ → ℕ) : Prop := v.length = ρ.nP ∧ ∀ p < ρ.nP, IsWidth v[p]! (w p)
theorem width_of_spec (h : IsRow x ρ) (b : U64) (hb : 0 < b.val ∧ b.val < 2 ^ 16) :
    pick.Width.of x b ⦃ (IsWidth · (6 * ρ.T * 2 ^ 40 / b.val).sqrt) ⦄ := by
  have zT := h.sizes.T
  have eT := h.t
  unfold pick.Width.of
  simp only [lift, bind_tc_ok]
  have e0 := usize_cast_u64 x.t
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = 6 * ρ.T * 2 ^ 40 := by
    rw [e2, e1, e0, eT, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    omega
  step as ⟨i3, e3⟩
  rw [e2] at e3
  rw [← e3]
  exact width_spec i3 (by rw [e3]; exact Nat.div_pos (by omega) hb.1)
theorem widths_spec (h : IsRow x ρ) {u I} (hu : IsPlaces ρ u I) :
    pick.widths x u ⦃ r => IsWidths ρ r.val fun p => (6 * ρ.T * 2 ^ 40 / ρ.weight I p).sqrt ⦄ := by
  have zb := h.sizes.b
  have zW := h.sizes.W
  obtain ⟨nd, sc⟩ := places_scored h.sizes hu
  have zP := h.sizes.nP
  have ul := hu.length
  have Il := hu.2.2.1
  unfold pick.widths
  refine spec_bind (width_of_spec h x.ba (by rw [h.ba]; omega)) fun w hw => ?_
  refine spec_bind (row_places_spec h) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ w n rfl) fun out ho => ?_
  obtain ⟨o1, o2⟩ := ho
  refine spec_bind (width_of_spec h x.bw (by rw [h.bw]; omega)) fun wide hwide => ?_
  refine spec_bind (width_of_spec h x.bb (by rw [h.bb]; omega)) fun fine hfine => ?_
  rw [h.ba] at hw; rw [h.bw] at hwide; rw [h.bb] at hfine
  have ol : out.val.length = ρ.nP := hn ▸ o2
  have ow : ∀ p < ρ.nP, out.val[p]! = w := fun p hp =>
    List.eq_of_mem_replicate (n := n.val) (by rw [← o1]; exact get_mem (ol ▸ hp))
  clear o1 o2
  have first : pick.widths_loop0 ⟨0#usize, 256#usize⟩ out wide ⦃ r => r.val.length = ρ.nP ∧
      ∀ p < ρ.nP, r.val[p]! = if p < 256 then wide else w ⦄ := by
    unfold pick.widths_loop0
    refine spec_mono (fill_list (·.val) _ (fun _ y => y = wide) _ _ out (by simp) (by simp [ol]; omega) ?_ ?_) ?_
    · intro i it it' s _ hi e hl _ _
      have hi : i.val < 256 := hi
      simp only [pick.widths_loop0.body, e, bind_tc_ok]
      refine spec_bind (Signed.vec_write s i (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => (spec_ok _).2 ⟨_, wide, rfl, hb _, rfl⟩
    · intro it it' s e
      simp only [pick.widths_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rintro r ⟨r1, r2, r3⟩
      refine ⟨r1.trans ol, fun p hp => ?_⟩
      split_ifs with c
      · exact r2 p (by simp) c
      · rw [r3 p (.inr (by simpa using c)), ow p hp]
  refine spec_bind first fun out1 ⟨a1, a2⟩ => ?_
  unfold pick.widths_loop1
  refine index_loop _ (fun i (r : alloc.vec.Vec pick.Width) => r.val.length = ρ.nP ∧
    ∀ p < ρ.nP, r.val[p]! = if p ∈ I.take i then fine else if p < 256 then wide else w) _ _ _ _ (by simp) ⟨a1, by simpa using a2⟩ ?_ ?_
  · rintro i it it' s hi e ⟨s1, s2⟩
    have hi : i.val < ρ.nR := by simpa [ul] using hi
    simp only [pick.widths_loop1.body, e, bind_tc_ok]
    refine spec_bind (places_place_spec h.sizes hu i hi) fun p ⟨p1, p2, p3⟩ => ?_
    refine spec_bind (Signed.vec_write s p (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hb, s1], fun j hj => ?_⟩
    rw [hb, get_set _ _ _ _ (by omega), take_succ_get I _ (by omega), ← p1, s2 j hj]
    by_cases c : j = p.val <;> simp [c]
  · rintro it it' s e ⟨s1, s2⟩
    simp only [pick.widths_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, s1, fun p hp => ?_⟩
    show IsWidth _ (6 * ρ.T * 2 ^ 40 / if p < 256 then ρ.bW else if p ∈ I then ρ.bB else ρ.bA).sqrt
    rw [s2 p hp, vec_len_val, ul, ← Il, List.take_length]
    by_cases c : p ∈ I
    · have := sc p c
      rw [if_pos c, if_neg (by omega), if_pos c]; exact hfine
    · rw [if_neg c, if_neg c]
      split_ifs
      exacts [hwide, hw]
/-- The first loop of score takes the moves off the centred places. -/
theorem shifted_spec (v : Slice I32) {X N} (hv : IsCentred ρ v.val X) {s} (hs : IsNear ρ s N) (c : pick.Candidate) (y : alloc.vec.Vec I32)
    (hy : y.val = v.val) : pick.score_loop0 ⟨0#usize, pick.NEAR⟩ v s c y ⦃ c' r => c' = c ∧ r.val.length = ρ.nP ∧
      ∀ p < ρ.nP, (r.val[p]!).val = X p - 523776 * move X N c.n.val p ⦄ := by
  obtain ⟨n1, n2, n3⟩ := hs
  obtain ⟨v1, v2⟩ := hv
  have ec := cell_val
  have eh : (UScalar.hcast .I32 params.CELL).val = 523776 := by unfold params.CELL; rfl
  unfold pick.score_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I32) => r.val.length = ρ.nP ∧ ∀ p < ρ.nP, (r.val[p]!).val =
    X p - 523776 * if ∃ i < k, c.n.val.testBit i ∧ N[i]! = p then (if 0 < X p then 1 else -1) else 0) _ _ _ _ (by simp)
    ⟨hy ▸ v1, fun p hp => by rw [hy, (v2 p hp).1]; simp⟩ ?_ ?_
  · rintro a it it' r ha e ⟨r1, r2⟩
    have ha : a.val < 16 := near_val ▸ ha
    simp only [pick.score_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (bit_spec c.n a ha) fun i hi => ?_
    split_ifs with b
    · obtain ⟨m1, m2⟩ := n1 _ ha
      refine spec_bind (array_index s a ha) fun k ek => ?_
      rw [← ek] at m1
      refine spec_bind (slice_index v k (by omega)) fun t et => ?_
      obtain ⟨t1, t2⟩ := v2 _ (m1 ▸ m2)
      rw [← et] at t1
      have t2 := abs_le.1 t2
      refine spec_bind (Pₘ := fun d : I32 => d.val = 523776 * if 0 < X k.val then 1 else -1) ?_ fun d ed => ?_
      · split_ifs with c1 c2 c2
        · exact (spec_ok _).2 (by rw [eh]; rfl)
        · exact absurd (t1 ▸ c1) c2
        · exact absurd (show t > 0#i32 from t1 ▸ c2) c1
        · step as ⟨z, ez⟩
          rw [ez, eh]; rfl
      refine spec_bind (array_index s a ha) fun k' ek' => ?_
      rw [← ek] at ek'; subst ek'
      refine spec_bind (Signed.vec_write r k' (by omega)) fun ⟨o, back⟩ ⟨eo, hb⟩ => ?_
      have fresh : ¬ ∃ i < a.val, c.n.val.testBit i ∧ N[i]! = k'.val := by
        rintro ⟨i, hi, -, ei⟩
        rw [m1, getElem!_pos N i (by omega), getElem!_pos N a.val (by omega)] at ei
        have := (List.Nodup.getElem_inj_iff n3).1 ei
        omega
      have eo : o.val = X k'.val := by rw [eo, r2 _ (by omega), if_neg fresh]; simp
      step as ⟨z, ez⟩
      · split_ifs at ed <;> scalar_tac
      refine ⟨_, rfl, by simp [hb, r1], fun j hj => ?_⟩
      rw [hb, get_set _ _ _ _ (by omega)]
      by_cases q : j = k'.val
      · rw [if_pos q, q, if_pos ⟨a.val, by omega, hi.1 b, m1.symm⟩, ez, eo, ed]
      · rw [if_neg q, r2 j hj]
        congr 3
        refine propext ⟨fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, ?_, h2⟩⟩
        by_contra h3
        exact q (by rw [← h2.2, m1, show i = a.val by omega])
    · refine (spec_ok _).2 ⟨_, rfl, r1, fun j hj => ?_⟩
      rw [r2 j hj]
      congr 3
      refine propext ⟨fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, ?_, h2⟩⟩
      by_contra h3
      exact b (hi.2 (by rw [show a.val = i by omega]; exact h2.1))
  · rintro it it' r e ⟨r1, r2⟩
    simp only [pick.score_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, r1, fun p hp => (r2 p hp).trans (by rw [near_val, move]; congr)⟩
theorem sum_tri_le (w : ℕ → ℕ) (d : ℕ → ℤ) (n : ℕ) : ∑ p ∈ range n, tri (w p) (d p) ≤ n * 2 ^ 17 :=
  (sum_le_card_nsmul _ _ _ fun p _ => tri_le (w p) (d p)).trans (by simp)
/-- One row of the sum. -/
theorem row_sum_spec (hρ : ρ.Sizes) (ws : Slice pick.Width) {w} (hw : IsWidths ρ ws.val w) (y : alloc.vec.Vec I32) {Y : ℕ → ℤ} (hy : y.val.length = ρ.nP)
    (r : Usize) (hr : r.val < ρ.k) (t : SignedPoly)
    (ht : ∀ i < 256, (y.val[256 * r.val + i]!).val + (t.val[i]!).val = Y (256 * r.val + i) ∧ |Y (256 * r.val + i)| ≤ 2 ^ 30) (s : U32)
    (hs : s.val = ∑ p ∈ range (256 * r.val), tri (w p) (G / 2 - |Y p|)) : pick.score_loop1_loop0 ⟨0#usize, 256#usize⟩ ws y s r t
      ⦃ z => z.val = ∑ p ∈ range (256 * (r.val + 1)), tri (w p) (G / 2 - |Y p|) ⦄ := by
  have big := @usize_big
  have zP := hρ.nP
  unfold pick.score_loop1_loop0
  refine index_loop _ (fun k (z : U32) => z.val = ∑ p ∈ range (256 * r.val + k), tri (w p) (G / 2 - |Y p|)) _ _ _ _ (by simp) hs ?_ ?_
  · intro i it it' z hi e hz
    have hi : i.val < 256 := hi
    simp only [pick.score_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (slice_index ws i2 (by rw [hw.1]; omega)) fun u eu => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (vec_index y i4 (by omega)) fun a ea => ?_
    refine spec_bind (array_index t i hi) fun b eb => ?_
    obtain ⟨t1, t2⟩ := ht _ hi
    rw [show 256 * r.val + i.val = i4.val by omega, ← ea, ← eb] at t1
    rw [show 256 * r.val + i.val = i4.val by omega] at t2
    have t2 := abs_le.1 t2
    step as ⟨d, ed⟩
    refine spec_bind (tri_spec (eu ▸ hw.2 i2.val (by omega)) d) fun k ek => ?_
    have b1 := sum_tri_le w (fun p => G / 2 - |Y p|) (256 * r.val + i.val + 1)
    have e5 : z.val + k.val = ∑ p ∈ range (256 * r.val + i.val + 1), tri (w p) (G / 2 - |Y p|) := by
      rw [sum_range_succ, hz, ek, ed, t1, show i2.val = 256 * r.val + i.val by omega, show i4.val = 256 * r.val + i.val by omega]
    step as ⟨z', ez⟩
    exact ⟨_, rfl, ez.trans e5⟩
  · intro it it' z e hz
    simp only [pick.score_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
theorem score_spec (hρ : ρ.Sizes) (low : Slice SignedPoly) {T} (hl : Holds ρ.k low.val T ∧ Within (256 * ρ.k) 4096 T) (ws : Slice pick.Width) {w}
    (hw : IsWidths ρ ws.val w) (v : Slice I32) {X N} (hv : IsCentred ρ v.val X) {s} (hs : IsNear ρ s N) (c : pick.Candidate) {z} (hc : IsBall c.fit.c z) :
    pick.score low ws v s c
      ⦃ r => r.val = ∑ p ∈ range ρ.nP, tri (w p) (G / 2 - |X p + times z T p - G * move X N c.n.val p|) ⦄ := by
  have zP := hρ.nP
  unfold pick.score
  refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneI32 v fun _ _ => rfl) fun y ey => ?_
  refine spec_bind (shifted_spec v hv hs c y (by rw [ey]; rfl)) fun ⟨c', y'⟩ ⟨ec, y1, y2⟩ => ?_
  subst ec
  have tw := times_within hc.2.2 (n := ρ.k) hl.2
  unfold pick.score_loop1
  refine index_loop _ (fun k (a : U32) => a.val = ∑ p ∈ range (256 * k), tri (w p) (G / 2 - |X p + times z T p - G * move X N c'.n.val p|))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro r it it' a hr e ha
    have hr : r.val < ρ.k := by simpa [hl.1.1] using hr
    simp only [pick.score_loop1.body, e, bind_tc_ok]
    refine spec_bind (slice_index low r (by rw [hl.1.1]; exact hr)) fun t et => ?_
    subst et
    refine spec_bind (times_spec hc hl.1 (fun p hp => (hl.2 p hp).trans (by norm_num)) hr) fun sh hsh => ?_
    refine spec_bind (row_sum_spec hρ ws hw y' y1 r hr sh (fun i hi => ?_) a ha) fun a' ea => (spec_ok _).2 ⟨_, rfl, ea⟩
    have hp : 256 * r.val + i < ρ.nP := by omega
    have b1 := abs_le.1 (hv.2 _ hp).2
    have b2 := abs_le.1 (tw _ (zP.2.2 ▸ hp))
    have eG : (G : ℤ) = 523776 := rfl
    rw [y2 _ hp, hsh i hi, eG]
    refine ⟨by ring, ?_⟩
    rw [abs_le, move]
    push_cast at b2
    split_ifs <;> omega
  · intro it it' a e ha
    simp only [pick.score_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [zP.2.2]; simpa only [Slice.len_val, Slice.length, hl.1.1] using ha⟩
end Choice
end Refine.RimeEarned
