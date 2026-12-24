import Refine.RimeWider.Proof.Keygen.Fifth.Contribution
/-! # The tests of the openings, and their sums -/
noncomputable section
namespace Refine.RimeWider.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (word_set word_at get_set slice_index vec_index allRed_of word_lt unpackAt_lt)

/-- The image in an opening, from place a on. -/
theorem image_words (b : List U8) (s : Slice U8) (a : ℕ) (hs : s.val = (b.drop a).take 4416) (hb : a + 4416 ≤ b.length) :
    pack.take s 23#u32 params.K ⦃ y => y.val.length = 6 ∧ ∀ p < 1536, word y.val p = unpackAt (bytes b) a 23 p ⦄ := by
  rw [K_val]
  refine spec_mono (take_spec s _ _ (by simp) (by simp) (by rw [hs]; simp; omega)) fun y ⟨y1, _, y3⟩ => ⟨y1, fun p hp => ?_⟩
  rw [y3 p (by simpa using hp), hs, bytes_take, bytes_drop]
  show unpackAt _ 0 23 p = _
  rw [AllLive.Tie.unpackAt_take _ _ _ _ _ (by omega), AllLive.Tie.unpackAt_drop, add_zero]
theorem add_fraction_spec (grid : U32) (hg : grid.val ≤ 10) (b : Slice U8) (hb : 352 * grid.val ≤ b.val.length) (phi : Slice Poly)
    (hl : phi.val.length = 11) (hp : ∀ p < 2816, word phi.val p < 2 ^ grid.val) : keygen.add_fraction grid b phi ⦃ y =>
      y.val.length = 11 ∧ ∀ p < 2816, word y.val p = (word phi.val p + unpackAt (bytes b.val) 0 grid.val p) % 2 ^ grid.val ⦄ := by
  unfold keygen.add_fraction
  split
  · rename_i k
    have k : 1 ≤ grid.val := by have := bne_iff_ne.1 k; scalar_tac
    refine spec_bind eleven fun n hn => spec_bind (take_spec b grid n k (by omega) (by rw [hn]; omega)) fun v ⟨v1, _, v3⟩ => ?_
    refine spec_mono (padded_add_spec _ grid phi (by omega) (by rw [deref_val, v1, hn, hl])) fun y ⟨y1, _, y3⟩ =>
      ⟨by rw [y1, hl], fun p h => ?_⟩
    rw [y3 p (by omega), deref_val, v3 p (by omega)]
  · rename_i k
    have k : grid.val = 0 := by simp at k; scalar_tac
    refine (spec_ok _).2 ⟨hl, fun p h => ?_⟩
    have := hp p h
    rw [k] at this ⊢; omega

/-- The openings of all parties, each of its length. -/
def Opened (φ : Fns) (v : List (alloc.vec.Vec U8)) (w : Run) : Prop := owned v = w.d.ρ.parties.map (w.opening φ) ∧
  ∀ j ∈ w.d.ρ.parties, (w.opening φ j).length = 352 * w.d.ρ.grid + 4416 + 32 ∧
    (w.opening φ j).drop (352 * w.d.ρ.grid + 4416) = w.body φ 7 j
variable {φ : Fns} {x : keygen.Setup} {w : Run}
theorem Opened.length {v : List (alloc.vec.Vec U8)} (h : Opened φ v w) : v.length = w.d.ρ.N := by
  simpa [owned, Row.parties] using congrArg List.length h.1
theorem Opened.get {v : List (alloc.vec.Vec U8)} {j : ℕ} (h : Opened φ v w) (hj : j ∈ w.d.ρ.parties) :
    bytes (v[j - 1]!).val = w.opening φ j ∧ (v[j - 1]!).val.length = 352 * w.d.ρ.grid + 4416 + 32 := by
  have ⟨h1, h2⟩ := mem_parties.1 hj
  have e := (parties_get (f := fun b : alloc.vec.Vec U8 => bytes b.val) h.1 h1 h2).2
  exact ⟨e, by rw [← bytes_length, e, (h.2 j hj).1]⟩
theorem opening_parts {j : ℕ} (h5 : (w.body φ 5 j).length = 64 + 352 * w.d.ρ.grid + 4416) (h7 : (w.body φ 7 j).length = 32) :
    (w.opening φ j).length = 352 * w.d.ρ.grid + 4416 + 32 ∧ (w.opening φ j).drop (352 * w.d.ρ.grid + 4416) = w.body φ 7 j := by
  have l : (Rime.xorBytes ((w.body φ 5 j).drop 64) (w.pad φ j (w.body φ 7 j))).length = 352 * w.d.ρ.grid + 4416 := by
    rw [Rime.xorBytes, List.length_zipWith, List.length_drop, h5, Run.pad, H_length]; omega
  exact ⟨by rw [Run.opening, List.length_append, l, h7], List.drop_left' l⟩
theorem sums_spec (v : Values) (hc : IsKeys φ x w.d) (h : Opened φ v.val w)
    (hq : ∀ j ∈ w.d.ρ.parties, ∀ p < 1536, unpackAt (w.opening φ j) (352 * w.d.ρ.grid) 23 p < q) :
    let e := w.d.ρ.parties.map (w.opening φ)
    keygen.Setup.sums x v ⦃ phi t => phi.val.length = 11 ∧
      (∀ p < 2816, word phi.val p = (e.map (unpackAt · 0 w.d.ρ.grid p)).sum % 2 ^ w.d.ρ.grid) ∧
      t.val.length = 6 ∧ AllRed t.val 6 ∧ fqs 6 t.val = (e.map (unpackQ 6 · (352 * w.d.ρ.grid) 23)).sum ⦄ := by
  intro e
  have big := usize_big
  have T := tame hc.row.listed
  have ⟨_, _, _, _, _, eg⟩ := hc.row.sizes
  have hg : x.row.grid.val ≤ 10 := by have := T.grid; omega
  have lv := h.length
  have le : e.length = w.d.ρ.N := by simp [e, Row.parties]
  have p0 : 0 < 2 ^ w.d.ρ.grid := by positivity
  unfold keygen.Setup.sums
  refine spec_bind (fraction_len_spec hc.row) fun a ea => spec_bind eleven fun n hn => ?_
  refine spec_bind (zeros_spec n) fun phi ⟨f1, f2⟩ => spec_bind (zeros_spec params.K) fun t ⟨t1, t2⟩ => ?_
  rw [K_val] at t1 t2
  unfold keygen.Setup.sums_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Poly × alloc.vec.Vec Poly) => s.1.val.length = 11 ∧
    (∀ p < 2816, word s.1.val p = ((e.take k).map (unpackAt · 0 w.d.ρ.grid p)).sum % 2 ^ w.d.ρ.grid) ∧
      s.2.val.length = 6 ∧ AllRed s.2.val 6 ∧ fqs 6 s.2.val = ((e.take k).map (unpackQ 6 · (352 * w.d.ρ.grid) 23)).sum) _ _ _ _
    (by simp) ⟨by rw [f1, hn], fun p hp => by rw [f2 p (by omega)]; simp, t1, allRed_of t1.ge fun p hp => by rw [t2 p hp]; decide,
      funext fun p => by simp [fqs, t2 p.val p.isLt]⟩ ?_ ?_
  · rintro j it it' ⟨phi, t⟩ hj en ⟨l1, v1, l2, r2, v2⟩
    have hj : j.val < v.val.length := by simpa using hj
    dsimp only at l1 v1 l2 r2 v2
    have mem : j.val + 1 ∈ w.d.ρ.parties := mem_parties.2 ⟨by omega, by omega⟩
    have ⟨k1, k2⟩ := h.get mem
    rw [Nat.add_sub_cancel] at k1 k2
    have tk : e.take (j.val + 1) = e.take j.val ++ [w.opening φ (j.val + 1)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]; simp [e, Row.parties, Nat.add_comm]
    unfold keygen.Setup.sums_loop0.body
    simp only [en, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index v j hj) fun b eb => ?_
    refine spec_bind (add_fraction_spec _ hg _ (by rw [deref_val, eb]; omega) phi.slice l1 fun p hp => ?_) fun phi' ⟨l3, v3⟩ => ?_
    · show word phi.val p < _
      rw [v1 p hp, eg]; exact Nat.mod_lt _ p0
    refine spec_bind (slice_index v j hj) fun b' eb' => spec_bind IMAGE_spec fun i ei => ?_
    step as ⟨z, ez⟩
    refine spec_bind (AllLive.Tie.vec_range b' a z (by omega) (by rw [eb']; omega)) fun s es => ?_
    refine spec_bind (image_words b'.val s a.val (by rw [es]; congr 1; omega) (by rw [eb']; omega)) fun y ⟨y1, y2⟩ => ?_
    rw [eb', k1, ea] at y2
    have ry : AllRed y.val 6 := allRed_of y1.ge fun p hp => by rw [y2 p hp]; exact hq _ mem p hp
    unfold keygen.Setup.sums_loop0_loop0
    refine spec_bind (polys_loop (fun s : alloc.vec.Vec Poly => s.val) id _ (fun _ => True) (· + ·) y.val t ⟨l2, r2⟩ trivial ?_ ?_) ?_
    · intro l it it' u hl en _ lu ru
      simp only [keygen.Setup.sums_loop0_loop0.body, en, bind_tc_ok]
      step as ⟨c, back, ec, eback⟩
      refine spec_bind (vec_index y l (by omega)) fun d ed => ?_
      rw [← getElem!_pos u.val l.val (by omega)] at ec
      refine spec_bind (Refine.Mldsa.add_assign_spec c d (ec ▸ ru) (ed ▸ ry.2 _ hl)) fun g ⟨g1, g2⟩ => ?_
      exact (spec_ok _).2 ⟨_, g, rfl, by rw [eback, alloc.vec.Vec.set_val_eq], g1, by rw [g2, ec, ed]⟩
    · intro it it' u en
      simp only [keygen.Setup.sums_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 rfl
    rintro t' ⟨t'', et, l4, r4, v4⟩
    obtain rfl : t' = t'' := et
    refine (spec_ok _).2 ⟨_, rfl, l3, fun p hp => ?_, l4, r4, ?_⟩
    · show word phi'.val p = _
      rw [v3 p hp, deref_val, eb, k1, eg, tk, List.map_append, List.sum_append]
      show (word phi.val p + _) % _ = _
      rw [v1 p hp, Nat.mod_add_mod]; simp
    · show fqs 6 t'.val = _
      rw [v4, v2, tk, List.map_append, List.sum_append]
      funext p
      have := p.isLt
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, fqs, unpackQ, y2 p.val (by omega)]
  · rintro it it' ⟨phi, t⟩ en g
    simp only [keygen.Setup.sums_loop0.body, en, bind_tc_ok]
    simp only [Slice.len_val, Slice.length, lv, ← le, List.take_length] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

variable [rime_wider.Ext] (hX : Computes φ)
include hX
theorem unpad_spec (h : IsKeys φ x w.d) {view : Array U8 64#usize} (hv : bytes view.val = w.view φ 4) (j : U16) (p sd : Slice U8)
    (hp : bytes p.val = (w.body φ 5 j.val).drop 64) (l5 : (w.body φ 5 j.val).length = 64 + 352 * w.d.ρ.grid + 4416)
    (hs : bytes sd.val = w.body φ 7 j.val) (hl : sd.val.length = 32) :
    keygen.Setup.unpad x view j p sd ⦃ o => bytes o.val = w.opening φ j.val ⦄ := by
  have big := usize_big
  have hg : w.d.ρ.grid ≤ 10 := by have := (tame h.row.listed).grid; omega
  unfold keygen.Setup.unpad
  refine spec_bind (to_vec_spec p) fun v ev => ?_
  simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  have ev : bytes v.val = (w.body φ 5 j.val).drop 64 := by rw [ev]; exact hp
  have lv : v.val.length = 352 * w.d.ρ.grid + 4416 := by rw [← bytes_length, ev, List.length_drop, l5]; omega
  refine spec_bind (hX.contributionPad _ _ j sd _ (by rw [vec_len_val]; omega)) fun pad ea => ?_
  have ea : bytes pad.val = w.pad φ j.val (w.body φ 7 j.val) := by
    rw [ea, h.did, hv, hs, vec_len_val, lv]; rfl
  have la : pad.val.length = 352 * w.d.ρ.grid + 4416 := by rw [← bytes_length, ea, Run.pad, H_length]
  refine spec_bind (xor_spec v.slice _ (by rw [deref_val, la]; exact lv.le)) fun z ⟨lz, ez⟩ => ?_
  have lz : z.val.length = v.val.length := lz
  have ez : bytes z.val = Rime.xorBytes (bytes v.val) (w.pad φ j.val (w.body φ 7 j.val)) := by rw [ez, deref_val, ea]; rfl
  refine spec_mono (extend_spec _ sd (by show z.val.length + _ ≤ _; omega)) fun o eo => ?_
  have eo : o.val = z.val ++ sd.val := eo
  rw [eo, bytes_append, hs, ez, ev]; rfl
theorem unpad_all_spec (h : IsKeys φ x w.d) {view : Array U8 64#usize} (hv : bytes view.val = w.view φ 4) {cs} (ps v : Values)
    (hp : Posted φ cs ps.val w) (hc : Closed φ v.val w 7) : keygen.Setup.unpad_all x view ps v ⦃ o => Opened φ o.val w ⦄ := by
  have big := usize_big
  have ⟨_, _, eN, _⟩ := h.row.sizes
  have hN := (tame h.row.listed).sizes.2.2.1
  have vl := hc.length
  unfold keygen.Setup.unpad_all keygen.Setup.unpad_all_loop
  step as ⟨b, hb⟩
  refine span_loop steps16 _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => o.val.length = k - 1 ∧
    owned o.val = (List.range' 1 (k - 1)).map (w.opening φ)) _ _ _ _ ⟨by simp, by simp [owned]⟩ ?_ ?_
  · rintro j it it' o j1 j2 e ⟨g1, g2⟩
    have j1 : 1 ≤ j.val := j1
    have ⟨k1, k2⟩ := hc.get (mem_parties.2 ⟨j1, show j.val ≤ w.d.ρ.N by omega⟩)
    simp only [keygen.Setup.unpad_all_loop.body, e, bind_tc_ok, Std.lift]
    have w16 := wide16 j
    step as ⟨a, ha⟩
    have ⟨k3, k4⟩ := parties_get (f := fun b : alloc.vec.Vec U8 => bytes b.val) hp.2.1 j1 (show j.val ≤ w.d.ρ.N by omega)
    refine spec_bind (slice_index ps a (by omega)) fun p ep => spec_bind (slice_index v a (by omega)) fun s es => ?_
    rw [show a.val = j.val - 1 by omega] at es ep
    refine spec_bind (unpad_spec hX h hv j _ _ (by rw [deref_val, ep]; exact k4) (hp.2.2 _ (mem_parties.2 ⟨j1, by omega⟩))
      (by rw [deref_val, es, k1]) (by rw [deref_val, es, k2]; rfl)) fun y ey => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o y (by omega)) fun o' eo => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
    · rw [eo, List.length_append, g1]; simp; omega
    · obtain ⟨n, hn⟩ : ∃ n, j.val = n + 1 := ⟨j.val - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel] at g2
      rw [eo, hn, Nat.add_sub_cancel, List.range'_1_concat, List.map_append, ← g2, owned, List.map_append, List.map_singleton, ey,
        hn, Nat.add_comm 1 n]
      rfl
  · rintro it it' o e ⟨-, g2⟩
    simp only [keygen.Setup.unpad_all_loop.body, e, bind_tc_ok]
    rw [show max (1#u16).val b.val - 1 = w.d.ρ.N by rw [hb, eN]; simp] at g2
    exact (spec_ok _).2 ⟨_, rfl, g2, fun j hj => opening_parts (hp.2.2 j hj) (hc.2 j hj)⟩
theorem opens_spec (h : IsKeys φ x w.d) {view : Array U8 64#usize} (hv : bytes view.val = w.view φ 4) (j : U16)
    (cm : Array U8 64#usize) (k2 : bytes cm.val = (w.body φ 5 j.val).take 64) (b : Slice U8)
    (hb : bytes b.val = w.opening φ j.val) (hl : b.val.length = 352 * w.d.ρ.grid + 4416 + 32)
    (hd : (w.opening φ j.val).drop (352 * w.d.ρ.grid + 4416) = w.body φ 7 j.val) :
    keygen.Setup.opens x view j cm b ⦃ r => r = true ↔ w.Opens φ j.val ⦄ := by
  have big := usize_big
  have hg : w.d.ρ.grid ≤ 10 := by have := (tame h.row.listed).grid; omega
  unfold keygen.Setup.opens
  refine spec_bind (fraction_len_spec h.row) fun a ea => spec_bind IMAGE_spec fun i₀ ei₀ => ?_
  step as ⟨z₀, ez₀⟩
  step as ⟨sd, es, _⟩
  refine spec_bind (hX.contribution _ _ j sd) fun again eg => ?_
  rw [es, bytes_drop, hb, show z₀.val = 352 * w.d.ρ.grid + 4416 by omega, hd, h.did, hv] at eg
  simp only [whole_array, slice_eq, bind_tc_ok, Std.lift]
  have iff : again.val = cm.val ↔ φ.H "contribution" [w.d.did φ, w.view φ 4, le 2 j.val, w.body φ 7 j.val] =
      (w.body φ 5 j.val).take 64 := by
    rw [← bytes_inj, eg, k2]; rfl
  simp only [Array.val_to_slice, iff, decide_eq_true_eq]
  split
  case isFalse c => exact (spec_ok _).2 (by simp [Run.Opens, c])
  rename_i c
  refine spec_bind IMAGE_spec fun i ei => ?_
  step as ⟨z, ez⟩
  refine spec_bind (AllLive.Tie.slice_range b a z (by omega) (by omega)) fun s es => ?_
  refine spec_bind (image_words b.val s a.val (by rw [es]; congr 1; omega) (by omega)) fun y ⟨y1, y2⟩ => ?_
  rw [hb, ea] at y2
  refine spec_mono (below_q_spec _) fun r hr => ?_
  rw [hr, deref_val, y1]
  exact ⟨fun k => ⟨c, fun p hp => y2 p hp ▸ word_lt k hp⟩, fun k => allRed_of y1.ge fun p hp => by rw [y2 p hp]; exact k.2 p hp⟩
theorem false_opening_spec (hc : IsKeys φ x w.d) {view : Array U8 64#usize} (hv : bytes view.val = w.view φ 4)
    (cs : Slice (Array U8 64#usize)) {ps} (hp : Posted φ cs.val ps w) (v : Values) (h : Opened φ v.val w) :
    keygen.Setup.false_opening x view cs v ⦃ j => j.val = firstBad w.d.ρ.parties (w.Opens φ) ⦄ := by
  have ⟨_, _, eN, _⟩ := hc.row.sizes
  have hN := (tame hc.row.listed).sizes.2.2.1
  unfold keygen.Setup.false_opening keygen.Setup.false_opening_loop
  step as ⟨b, hb⟩
  refine first_loop _ _ w.d.ρ.N b (by omega) ?_ ?_
  · intro j it it' f h1 h2 e
    simp only [keygen.Setup.false_opening_loop.body, e, bind_tc_ok, Std.lift]
    have w16 := wide16 j
    step as ⟨a, ha⟩
    split
    case isFalse c => exact (spec_ok _).2 (by rw [if_neg (fun k => c (by have := k.1; scalar_tac))])
    rename_i c
    have ⟨k1, k2⟩ := h.get (mem_parties.2 ⟨h1, h2⟩)
    have ⟨k3, k4⟩ := parties_get hp.1 h1 h2
    refine spec_bind (slice_index cs a (by omega)) fun cm ec => spec_bind (slice_index v a (by rw [h.length]; omega)) fun o eo => ?_
    rw [show a.val = j.val - 1 by omega] at eo ec
    refine spec_bind (opens_spec hX hc hv j cm (by rw [ec]; exact k4) _ (by rw [deref_val, eo, k1]) (by rw [deref_val, eo, k2])
      (h.2 _ (mem_parties.2 ⟨h1, h2⟩)).2) fun r hr => ?_
    split <;> rename_i k <;> rw [hr] at k <;> simp [k, c]
  · intro it it' f e
    simp only [keygen.Setup.false_opening_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
/-- The openings, if each passes its test. -/
theorem opened_spec (hc : IsKeys φ x w.d) {view : Array U8 64#usize} (hv : bytes view.val = w.view φ 4)
    (cs : Slice (Array U8 64#usize)) (ps v : Values) (hp : Posted φ cs.val ps.val w) (h : Closed φ v.val w 7) :
    keygen.Setup.opened x view cs ps v ⦃ (Gives (fun o _ => Opened φ o.val w) · (blame w.d.ρ.parties (w.Opens φ))) ⦄ := by
  unfold keygen.Setup.opened
  refine spec_bind (unpad_all_spec hX hc hv ps v hp h) fun o ho => ?_
  refine spec_bind (false_opening_spec hX hc hv cs hp _ (by rw [deref_val]; exact ho)) fun j ej => ?_
  rw [blame_bad, ← ej]
  split_ifs with c1 c2 c2
  · exact (spec_ok _).2 ho
  · exact absurd (by rw [c1]; rfl) c2
  · exact absurd (UScalar.eq_of_val_eq c2) c1
  · exact (spec_ok _).2 rfl
end Refine.RimeWider.Late
