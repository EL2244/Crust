import Refine.Freshet.Proof.Base
/-! # setting.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open ControlFlow
open Refine.RangeKeys (vidx sidx sub_q mul_q q_val fq_get range_map_get prod_erase_succ push_loop vpush)

theorem elem_len : quorum_lock.field.BYTES.val = 26 := by simp [quorum_lock.field.BYTES]
theorem poly_len : setting.POLY_LEN.val = 736 := by simp [setting.POLY_LEN]
theorem spice_len : setting.SPICE_LEN.val = 16 := by simp [setting.SPICE_LEN]
theorem tag_len : setting.TAG_LEN.val = 10 := by simp [setting.TAG_LEN]
theorem locks_len : setting.LOCKS.val = 4 := by simp [setting.LOCKS]
theorem sig_len : nilas.suite.SIG_LEN.val = 3309 := by simp [nilas.suite.SIG_LEN]

@[step] theorem row_len_spec (h : SettingIs x s) : x.row_len ⦃ r => r.val = s.rowLen ⦄ := by
  have := h.ok.sizes; have := h.f; have := elem_len
  unfold setting.Setting.row_len Setting.rowLen
  step*
@[step] theorem share_len_spec (h : SettingIs x s) : x.share_len ⦃ r => r.val = s.shareLen ⦄ := by
  have := h.ok.sizes; have := h.groups; have := poly_len
  unfold setting.Setting.share_len Setting.shareLen
  step*
@[step] theorem first_len_spec (h : SettingIs x s) : x.first_len ⦃ r => r.val = s.firstLen ⦄ := by
  have := h.ok.sizes; have := h.n; have := spice_len; have := tag_len
  have : s.rowLen = 26 * (s.f + 1) := rfl
  unfold setting.Setting.first_len Setting.firstLen
  step*
@[step] theorem second_len_spec (h : SettingIs x s) : x.second_len ⦃ r => r.val = s.secondLen ⦄ := by
  have := h.ok.sizes; have := h.n; have := spice_len; have := tag_len
  have : s.rowLen = 26 * (s.f + 1) := rfl
  have : s.shareLen = 736 * s.groups := rfl
  unfold setting.Setting.second_len Setting.secondLen
  step*
@[step] theorem claim_len_spec (h : SettingIs x s) : x.claim_len ⦃ r => r.val = s.claimLen ⦄ := by
  have := h.ok.sizes
  have : s.rowLen = 26 * (s.f + 1) := rfl
  unfold setting.Setting.claim_len Setting.claimLen
  step*
@[step] theorem record_len_spec (h : SettingIs x s) : x.record_len ⦃ r => r.val = s.recordLen ⦄ := by
  have := h.ok.sizes; have := h.n; have := locks_len; have := elem_len
  have : s.shareLen = 736 * s.groups := rfl
  unfold setting.Setting.record_len Setting.recordLen
  step*
@[step] theorem list_len_spec (h : SettingIs x s) (c : Usize) (hc : c.val ≤ s.n) : x.list_len c ⦃ r => r.val = s.listLen c.val ⦄ := by
  have := h.ok.2; have := h.n; have := sig_len
  unfold setting.Setting.list_len Setting.listLen
  step*
@[step] theorem slot_spec (h : SettingIs x s) (u : Usize) (hu : u.val < s.slots) :
    x.slot u ⦃ r => r.val < q ∧ (r.val : Fq) = slot u.val ⦄ := by
  have := h.ok.sizes; have hQ := Refine.Mldsa.Q_val
  unfold setting.Setting.slot
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have hc : (UScalar.cast .U32 u).val = u.val := by scalar_tac
  step as ⟨r, hr⟩
  have e : r.val + (u.val + 1) = q := by rw [q_val]; omega
  refine ⟨by omega, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← Nat.cast_add, e, ZMod.natCast_self]
theorem inverse_at (h : SettingIs x s) {d : ℕ} (hd : d < s.n) :
    d < x.inverses.val.length ∧ x.inverses.val[d]!.val < q ∧ (x.inverses.val[d]!.val : Fq) = (d : Fq)⁻¹ := by
  have e := congrArg List.length h.inverses
  rw [Refine.RangeKeys.fq_length, List.length_map, List.length_range] at e
  exact ⟨by omega, h.red.get d, by rw [← fq_get, h.inverses, range_map_get _ hd]⟩
@[step] theorem inverse_gap_spec (h : SettingIs x s) (a b : U32) (ha : a.val ∈ s.parties) (hb : b.val ∈ s.parties) :
    x.inverse_gap a b ⦃ r => r.val < q ∧ (r.val : Fq) = (a.val - b.val : Fq)⁻¹ ⦄ := by
  rw [mem_parties] at ha hb
  unfold setting.Setting.inverse_gap
  split
  · step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok]
    have hc : (UScalar.cast .Usize i).val = a.val - b.val := by scalar_tac
    obtain ⟨h1, h2, h3⟩ := inverse_at h (d := a.val - b.val) (by omega)
    refine spec_mono (vidx _ _ (by omega)) fun r hr => ?_
    rw [hr, hc, h3, Nat.cast_sub (by scalar_tac)]
    exact ⟨h2, rfl⟩
  · step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok]
    have hc : (UScalar.cast .Usize i).val = b.val - a.val := by scalar_tac
    obtain ⟨h1, h2, h3⟩ := inverse_at h (d := b.val - a.val) (by omega)
    apply spec_bind (vidx _ _ (by omega))
    rintro y rfl
    rw [hc]
    refine spec_mono (sub_q _ _ (by decide) h2) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, h3, Nat.cast_sub (by scalar_tac), ← neg_sub (b.val : Fq), inv_neg]
    simp
theorem weight_spec (h : SettingIs x s) (P : Slice U32) (j : Usize) (a : U32) (hP : nats P.val ⊆ s.parties) (ha : a.val < q)
    (hj : j.val < P.val.length) : x.weight P j a ⦃ r => r.val < q ∧ (r.val : Fq) = (lagrange (fq P.val) a.val)[j.val]! ⦄ := by
  have hm : ∀ k < P.val.length, P.val[k]!.val ∈ s.parties := fun k hk =>
    hP (List.mem_map_of_mem (Refine.QuorumLock.get_mem hk))
  unfold setting.Setting.weight setting.Setting.weight_loop
  dsimp only
  refine index_loop _ (fun k (w : U32) => w.val < q ∧ (w.val : Fq) = ∏ m ∈ (Finset.range k).erase j.val,
      ((a.val : Fq) - (fq P.val)[m]!) * ((fq P.val)[j.val]! - (fq P.val)[m]!)⁻¹) _ 0#usize P.len 1#u32 (by simp)
    ⟨by decide, by simp⟩ ?_ ?_
  · rintro k it it' w h1 hn ⟨hw, ew⟩
    have hk : k.val < P.val.length := by simpa using h1
    have r1 : P.val[k.val]!.val < q := by
      have := (mem_parties.1 (hm _ hk)).2; have := h.ok.2; rw [q_val]; omega
    unfold setting.Setting.weight_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    · have hne : k.val ≠ j.val := by scalar_tac
      apply spec_bind (sidx _ _ hk); rintro _ rfl
      apply spec_bind (sub_q _ _ ha r1); rintro i1 ⟨a1, a2⟩
      apply spec_bind (mul_q _ _ hw a1); rintro i2 ⟨b1, b2⟩
      apply spec_bind (sidx _ _ hj); rintro _ rfl
      apply spec_bind (sidx _ _ hk); rintro _ rfl
      apply spec_bind (inverse_gap_spec h _ _ (hm _ hj) (hm _ hk)); rintro i5 ⟨c1, c2⟩
      apply spec_bind (mul_q _ _ b1 c1); rintro w1 ⟨d1, d2⟩
      refine (WP.spec_ok _).2 ⟨w1, rfl, d1, ?_⟩
      rw [prod_erase_succ, if_neg hne, ← ew, d2, b2, a2, c2, fq_get, fq_get, mul_assoc]
    · have he : k.val = j.val := by scalar_tac
      refine (WP.spec_ok _).2 ⟨w, rfl, hw, ?_⟩
      rw [prod_erase_succ, if_pos he, mul_one, ew]
  · rintro it it' w hn ⟨hw, ew⟩
    unfold setting.Setting.weight_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨w, rfl, hw, ?_⟩
    rw [ew, lagrange, range_map_get _ (by simpa using hj), Refine.RangeKeys.fq_length, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    rfl
@[step] theorem weights_spec (h : SettingIs x s) (P : Slice U32) (a : U32) (_hn : (nats P.val).Nodup) (hP : nats P.val ⊆ s.parties)
    (ha : a.val < q) : x.weights P a ⦃ r => Red r.val ∧ r.val.length = P.val.length ∧ fq r.val = lagrange (points (nats P.val)) a.val ⦄ := by
  unfold setting.Setting.weights setting.Setting.weights_loop
  dsimp only
  refine spec_mono (push_loop _ (fun j (w : U32) => w.val < q ∧ (w.val : Fq) = (lagrange (fq P.val) a.val)[j]!) P.len _ rfl ?_ ?_) ?_
  · intro j it it' v h1 hn hv
    have hj : j.val < P.val.length := by simpa using h1
    unfold setting.Setting.weights_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    apply spec_bind (weight_spec h P j a hP ha hj); intro w hw
    apply spec_bind (vpush _ _ (by have := P.property; omega)); intro y hy
    exact (WP.spec_ok _).2 ⟨w, y, hw, hy.1, rfl⟩
  · intro it it' v hn
    unfold setting.Setting.weights_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    have hl : r.val.length = P.val.length := by simpa using h1
    rw [← h1] at h2
    refine ⟨Refine.RangeKeys.red_of_get fun i hi => (h2 i hi).1, hl, ?_⟩
    rw [← Refine.RangeKeys.fq_eq_points]
    exact Refine.RangeKeys.list_ext! (by simp [hl]) fun i hi => by rw [fq_get, (h2 i (by simpa using hi)).2]
@[step] theorem setting_clone_spec (x : setting.Setting) : setting.Setting.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  unfold setting.Setting.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  obtain ⟨v, e, hv⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := x.inverses.slice) fun _ _ => rfl)
  have : alloc.vec.CloneVec.clone core.clone.CloneU32 x.inverses = ok x.inverses := by simp [alloc.vec.CloneVec.clone, e, ← hv]
  rw [this, ← ha, bind_tc_ok]
  exact (WP.spec_ok _).2 rfl
theorem inverses_spec (n : Usize) (v : alloc.vec.Vec U32) (h1 : 1 ≤ n.val) (h : n.val ≤ 128) (hv : v.val = [0#u32]) :
    setting.Setting.new_loop ⟨1#usize, n⟩ v ⦃ r => Red r.val ∧ fq r.val = (List.range n.val).map fun d : ℕ => (d : Fq)⁻¹ ⦄ := by
  unfold setting.Setting.new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Red r.val ∧ fq r.val = (List.range k).map fun d : ℕ => (d : Fq)⁻¹) _
    1#usize n v h1 ⟨by simp [hv, Red, q_val], by simp [hv]⟩ ?_ ?_
  · rintro d it it' r hd hn ⟨hr, er⟩
    have hl : r.val.length = d.val := by simpa using congrArg List.length er
    have hc : (UScalar.cast .U32 d).val = d.val := by scalar_tac
    unfold setting.Setting.new_loop.body
    dsimp only
    simp only [hn, lift, bind_tc_ok]
    apply spec_bind (Refine.RangeKeys.inverse_spec _ (by rw [hc, q_val]; omega)); rintro i ⟨a1, a2⟩
    apply spec_bind (vpush _ _ (by scalar_tac)); intro y hy
    refine (WP.spec_ok _).2 ⟨y, rfl, ?_, ?_⟩
    · rw [hy.1]; exact hr.append (by simpa [Red] using a1)
    · rw [hy.1, List.range_succ]; simp [er, a2, hc]
  · rintro it it' r hn hr
    unfold setting.Setting.new_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨r, rfl, hr⟩
theorem setting_new_spec (n : Usize) : setting.Setting.new n ⦃ r =>
    if (⟨n.val⟩ : Setting).Ok then ∃ x, r = .Ok x ∧ SettingIs x ⟨n.val⟩ else r = .Err .Members ⦄ := by
  unfold setting.Setting.new
  split
  · exact (WP.spec_ok _).2 (by rw [if_neg fun h => by have := h.1; scalar_tac])
  split
  · exact (WP.spec_ok _).2 (by rw [if_neg fun h => by have := h.2; scalar_tac])
  have ok : (⟨n.val⟩ : Setting).Ok := ⟨by scalar_tac, by scalar_tac⟩
  have := ok.sizes
  simp only [ok, if_true]
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  have ef : f.val = Setting.f ⟨n.val⟩ := by rw [hf, hi]; rfl
  apply spec_bind (Pₘ := fun y : Usize => y.val = Setting.slots ⟨n.val⟩)
  · unfold Setting.slots; rw [← ef]
    split_ifs <;> first | exact (WP.spec_ok _).2 rfl | scalar_tac
  intro slots hs
  apply spec_bind (Pₘ := fun y : Usize × I32 => y.1.val = Setting.span ⟨n.val⟩ ∧ y.2.val = Setting.last ⟨n.val⟩)
  · unfold Setting.span Setting.last; rw [← ef]
    split_ifs <;> first | exact (WP.spec_ok _).2 ⟨rfl, rfl⟩ | scalar_tac
  rintro ⟨span, last⟩ ⟨hp, hl⟩
  dsimp only at hp hl ⊢
  apply spec_bind (vpush _ _ (by rw [Refine.RangeKeys.new_val]; scalar_tac)); intro v hv
  apply spec_bind (inverses_spec n v (by scalar_tac) (by scalar_tac) hv.1); rintro w ⟨hw, ew⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have et : i1.val = Setting.t ⟨n.val⟩ := by rw [h1, ef]; rfl
  have ed : i3.val = Setting.degree ⟨n.val⟩ := by rw [h3, h2, ef, hs]; rfl
  have eg : i6.val = Setting.groups ⟨n.val⟩ := by rw [h6, h5, h4, hs]; rfl
  split
  · refine (WP.spec_ok _).2 ⟨_, rfl, ok, rfl, ef, et, hs, ed, eg, ?_, hp, by simp [ints, hl], hw, ew⟩
    unfold Setting.bits; rw [if_pos (by scalar_tac)]; rfl
  · refine (WP.spec_ok _).2 ⟨_, rfl, ok, rfl, ef, et, hs, ed, eg, ?_, hp, by simp [ints, hl], hw, ew⟩
    unfold Setting.bits; rw [if_neg (by scalar_tac)]; rfl
theorem settings : Settings := ⟨setting_new_spec, fun _ _ h => ⟨row_len_spec h, share_len_spec h, first_len_spec h,
  second_len_spec h, claim_len_spec h, record_len_spec h, list_len_spec h, slot_spec h, inverse_gap_spec h,
  fun P a hn hP ha => spec_mono (weights_spec h P a hn hP ha) fun _ hr => ⟨hr.1, hr.2.2⟩⟩⟩

end Refine.Freshet
