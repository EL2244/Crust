import Refine.Freshet.Statement.Prepare.Claims
import Refine.Freshet.Proof.Decode
import Refine.Freshet.Proof.Setting
/-! # The fold of a row, and the senders that lie on one polynomial -/
noncomputable section
namespace Refine.Freshet.Prepare.Vouch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut pack unpack lagrange points inner subVals)
open Refine.RangeKeys (sidx vidx srange vrange sto vto sfrom vfrom vpush vmut vfill vempty zmut zref znew less times uadd umul
  add_q sub_q fq_get fq_cut fq_drop fq_take fq_length nats_get cut_get rowsOf_row party_loop upto_succ upto_get mem_upto)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem view_eq : shape.VIEW = ok 36#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  have := locks_len
  unfold shape.VIEW
  step as ⟨r, hr⟩
  scalar_tac
theorem take_snoc {α : Type} [Inhabited α] (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]!] := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l k h]
theorem cast_size (a : U32) : (UScalar.cast .Usize a).val = a.val := by scalar_tac
theorem inner_cut (a b : Vals) {k n : ℕ} (h : k + n ≤ a.length) :
    inner (cut a k n) (b.drop k) = ∑ j ∈ Finset.range n, a[k + j]! * b[k + j]! := by
  rw [RangeKeys.Spec.inner, Refine.RangeKeys.cut_length, Nat.min_eq_left (by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cut_get _ _ _ _ (Finset.mem_range.1 hj)]
  simp [List.getElem!_eq_getElem?_getD]

theorem fold_spec (row w : Slice U32) (hr : Red row.val) (hw : Red w.val) (h36 : 36 ∣ row.val.length)
    (hl : row.val.length ≤ w.val.length) :
    party.fold row w ⦃ r => r.val < q ∧ (r.val : Fq) = inner (fq row.val) (fq w.val) ⦄ := by
  have hm := row.property
  unfold party.fold party.fold_loop
  simp only [view_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  have en : n.val = row.val.length / 36 := by simpa using hn
  refine index_loop _ (fun k (t : U32) => t.val < q ∧
    (t.val : Fq) = ∑ j ∈ Finset.range (36 * k), (fq row.val)[j]! * (fq w.val)[j]!) _ _ _ _ (by simp) ⟨by decide, by simp⟩ ?_ ?_
  · rintro v it it' t hv e ⟨t1, t2⟩
    obtain ⟨a, ea, ha⟩ := times 36#usize 36 v (by omega)
    obtain ⟨u, eu, hu⟩ := Refine.RangeKeys.more v (by omega)
    obtain ⟨b, eb, hb⟩ := times 36#usize 36 u (by omega)
    unfold party.fold_loop.body
    simp only [e, view_eq, ea, eu, eb, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (srange row a b 36 (by omega) (by omega)); rintro s ⟨s1, s2⟩
    apply spec_bind (sfrom w a (by omega)); rintro y ⟨y1, y2⟩
    apply spec_bind (Refine.RangeKeys.inner_spec s y (s1 ▸ hr.cut _ _) (y1 ▸ hw.drop _) (by omega) (by omega)); rintro z ⟨z1, z2⟩
    apply spec_bind (add_q t z t1 z1); rintro t' ⟨u1, u2⟩
    refine (spec_ok _).2 ⟨t', rfl, u1, ?_⟩
    rw [u2, t2, z2, s1, y1, fq_cut, fq_drop, inner_cut _ _ (by rw [fq_length]; omega), ha, Nat.mul_succ, Finset.sum_range_add]
  · rintro it it' t e ⟨t1, t2⟩
    unfold party.fold_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, t1, by rw [t2, RangeKeys.Spec.inner, fq_length, en, Nat.mul_div_cancel' h36]⟩

theorem folded_spec (sent : Slice (alloc.vec.Vec U32)) (S w : Slice U32) {len : ℕ} (hr : AllRed sent.val) (hw : Red w.val)
    (h36 : 36 ∣ len) (hl : len ≤ w.val.length)
    (hS : ∀ l ∈ nats S.val, 1 ≤ l ∧ l ≤ sent.val.length ∧ (rowsOf sent.val)[l - 1]!.length = len) (v : alloc.vec.Vec U32)
    (hv : v.val = []) : party.sift_loop0 ⟨0#usize, S.len⟩ sent S w ⟨v⟩ ⦃ r => Red r.val.val ∧
      fq r.val.val = (nats S.val).map fun l => inner (rowsOf sent.val)[l - 1]! (fq w.val) ⦄ := by
  have hm := S.property
  unfold party.sift_loop0
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => Red z.val.val ∧ z.val.val.length = k ∧
    fq z.val.val = ((nats S.val).take k).map fun l => inner (rowsOf sent.val)[l - 1]! (fq w.val)) _ _ _ _ (by simp)
    ⟨by simp [hv], by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro j it it' z hj e ⟨z1, z2, z3⟩
    have hj : j.val < S.val.length := by simpa using hj
    have hj' : j.val < (nats S.val).length := by simpa using hj
    obtain ⟨a1, a2, a3⟩ := hS _ (Refine.QuorumLock.get_mem hj')
    rw [nats_get] at a1 a2 a3
    obtain ⟨i, ei, hi⟩ := less (UScalar.cast .Usize S.val[j.val]!) (k := S.val[j.val]!.val - 1) (by rw [cast_size]; omega)
    unfold party.sift_loop0.body
    simp only [e, zmut, lift, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.sget S rfl hj, ei,
      Refine.RangeKeys.sget sent hi (by omega)]
    rw [rowsOf_row, fq_length] at a3
    apply spec_bind (fold_spec _ w (by rw [deref_val]; exact hr.row _) hw (by rw [deref_val, a3]; exact h36) (by rw [deref_val]; omega))
    rintro t ⟨t1, t2⟩
    rw [deref_val] at t2
    apply spec_bind (vpush _ _ (by omega)); rintro u ⟨u1, u2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩ <;> dsimp only <;> rw [u1]
    · exact z1.append (by simpa [Red] using t1)
    · rw [take_snoc _ hj', List.map_append, ← z3, List.map_singleton, nats_get, rowsOf_row, ← t2]
      simp
  · rintro it it' z e ⟨z1, -, z3⟩
    unfold party.sift_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, z1, by rw [z3, List.take_of_length_le (by simp)]⟩

theorem errors_spec {x : setting.Setting} (h : SettingIs x g.s) (S : Slice U32) (d : Usize) (z : alloc.vec.Vec U32) (y : ℕ → Fq)
    (hn : (nats S.val).Nodup) (hS : nats S.val ⊆ g.s.parties) (hd : d.val ≤ S.val.length) (h128 : S.val.length ≤ 128)
    (hz : Red z.val) (ez : fq z.val = (nats S.val).map y) :
    party.sift_loop1 ⟨0#usize, S.len⟩ x.n x.f x.t x.slots x.degree x.groups x.bits x.span x.nonce_second x.inverses S d ⟨z⟩
      (alloc.vec.Vec.new U32) ⦃ r => Red r.val ∧ fq r.val = (nats S.val).map fun l =>
        y l - inner (lagrange (points ((nats S.val).take d.val)) l) ((nats S.val).map y) ⦄ := by
  have big := usize_big
  have lz : z.val.length = S.val.length := by simpa using congrArg List.length ez
  unfold party.sift_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Red r.val ∧ r.val.length = k ∧ fq r.val = ((nats S.val).take k).map fun l =>
    y l - inner (lagrange (points ((nats S.val).take d.val)) l) ((nats S.val).map y)) _ _ _ _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2, r3⟩
    have hj : j.val < S.val.length := by simpa using hj
    have hj' : j.val < (nats S.val).length := by simpa using hj
    unfold party.sift_loop1.body
    simp only [e, zref, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.sget S rfl hj, Refine.RangeKeys.vget z rfl (lz ▸ hj)]
    apply spec_bind (sto S d hd); rintro s ⟨s1, s2⟩
    have es : nats s.val = (nats S.val).take d.val := by rw [s1, nats, nats, List.map_take]
    apply spec_bind (weights_spec h s _ (es ▸ hn.sublist (List.take_sublist _ _))
      (es ▸ List.Subset.trans (List.take_subset _ _) hS) (party_lt h (party_at hS hj)))
    rintro v ⟨v1, v2, v3⟩
    apply spec_bind (Refine.RangeKeys.inner_spec v.deref z.deref (by simpa using v1) (by simpa using hz) (by simp; omega)
      (by simp; omega))
    rintro a ⟨a1, a2⟩
    apply spec_bind (sub_q _ a (hz.get _) a1); rintro b ⟨b1, b2⟩
    apply spec_bind (vpush _ _ (by omega)); rintro u ⟨u1, u2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega, ?_⟩ <;> rw [u1]
    · exact r1.append (by simpa [Red] using b1)
    · rw [deref_val, deref_val, v3, es, ez] at a2
      rw [← fq_get, ez, a2, show ((nats S.val).map y)[j.val]! = y (nats S.val)[j.val]! by simp [hj], ← nats_get] at b2
      rw [take_snoc _ hj', List.map_append, ← r3, List.map_singleton, ← b2]
      simp
  · rintro it it' r e ⟨r1, -, r3⟩
    unfold party.sift_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, r1, by rw [r3, List.take_of_length_le (i := S.len.val) (by simp)]⟩

theorem kept_spec (S : Slice U32) (z p : alloc.vec.Vec U32) (y : ℕ → Fq) (hS : Red S.val) (hz : Red z.val) (hp : Red p.val)
    (ez : fq z.val = (nats S.val).map y) : party.sift_loop2 ⟨0#usize, S.len⟩ S z (alloc.vec.Vec.new U32) p ⦃ r =>
      nats r.val = (nats S.val).filter fun l : ℕ => (polyOf p.val).eval (l : Fq) = y l ⦄ := by
  have hm := S.property
  have lz : z.val.length = S.val.length := by simpa using congrArg List.length ez
  unfold party.sift_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length ≤ k ∧
    nats r.val = ((nats S.val).take k).filter fun l : ℕ => (polyOf p.val).eval (l : Fq) = y l) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2⟩
    have hj : j.val < S.val.length := by simpa using hj
    have hj' : j.val < (nats S.val).length := by simpa using hj
    unfold party.sift_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.sget S rfl hj, Refine.RangeKeys.vget z rfl (lz ▸ hj)]
    apply spec_bind (evaluate_spec p.deref _ (by simpa using hp) (hS.get _)); rintro a ⟨a1, a2⟩
    have c : a = z.val[j.val]! ↔ (polyOf p.val).eval ((nats S.val)[j.val]! : Fq) = y (nats S.val)[j.val]! := by
      rw [← show ((nats S.val).map y)[j.val]! = y (nats S.val)[j.val]! by simp [hj], ← ez, fq_get, nats_get, ← deref_val p, ← a2,
        Refine.RangeKeys.cast_inj a1 (hz.get _)]
      exact UScalar.eq_equiv _ _
    rw [take_snoc _ hj', List.filter_append, ← r2]
    split_ifs with b
    · apply spec_bind (vpush _ _ (by omega)); rintro u ⟨u1, u2⟩
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [u1, Refine.RangeKeys.one_yes (by exact decide_eq_true (c.1 b)), nats_get]
      simp [nats]
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [Refine.RangeKeys.one_no (by simpa using mt c.2 b), List.append_nil]
  · rintro it it' r e ⟨-, r2⟩
    unfold party.sift_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [r2, List.take_of_length_le (by simp)]⟩

theorem sift_spec (h : GroupIs grp g) (sent : Slice (alloc.vec.Vec U32)) (S w : Slice U32) {len : ℕ} (hr : AllRed sent.val)
    (hw : Red w.val) (h36 : 36 ∣ len) (hl : len ≤ w.val.length) (hn : (nats S.val).Nodup) (hP : nats S.val ⊆ g.s.parties)
    (hf : g.s.f + 1 ≤ S.val.length)
    (hS : ∀ l ∈ nats S.val, 1 ≤ l ∧ l ≤ sent.val.length ∧ (rowsOf sent.val)[l - 1]!.length = len) :
    party.sift grp sent S w ⦃ r => nats r.val = sift g (nats S.val) fun l => inner (rowsOf sent.val)[l - 1]! (fq w.val) ⦄ := by
  have big := usize_big
  have hs := h.setting.ok.sizes
  have h2 := h.setting.ok.2
  have ef := h.setting.f
  have few : S.val.length ≤ g.s.n := by simpa [Setting.parties, nats] using (hn.subperm hP).length_le
  obtain ⟨d, ed, hd⟩ := Refine.RangeKeys.more grp.setting.f (by omega)
  obtain ⟨c, ec, hc⟩ := less d hd
  unfold party.sift sift
  simp only [ed, znew, bind_tc_ok, ct.open_slice, ec]
  apply spec_bind (folded_spec sent S w hr hw h36 hl hS _ rfl); rintro ⟨z⟩ ⟨z1, z2⟩
  apply spec_bind (errors_spec h.setting S d z _ hn hP (by omega) (by omega) z1 z2); rintro r ⟨r1, r2⟩
  have lr : r.val.length = S.val.length := by simpa using congrArg List.length r2
  apply spec_bind (nearest_spec h.setting S r.deref c hn hP (by simpa using lr) (by simpa using r1) (by omega))
  rw [deref_val, r2, hc, hd, ef]
  rintro (_ | p) ⟨p1, p2⟩ <;> rw [← p1]
  · exact (spec_ok _).2 rfl
  · rw [hd, ef] at r2
    exact kept_spec S r p _ (fun a ha => party_lt h.setting (hP (List.mem_map.2 ⟨a, ha, rfl⟩))) r1 (p2 p rfl).1 r2
theorem sift_sublist (S : List ℕ) (y : ℕ → Fq) : (sift g S y).Sublist S := by
  unfold sift
  dsimp only
  split
  exacts [List.filter_sublist, List.nil_sublist _]
theorem sift_congr {S : List ℕ} {y z : ℕ → Fq} (h : ∀ l ∈ S, y l = z l) : sift g S y = sift g S z := by
  unfold sift
  have e : S.map y = S.map z := List.map_congr_left h
  dsimp only
  rw [e, List.map_congr_left fun l hl => by rw [h l hl]]
  split
  exacts [List.filter_congr fun l hl => by simp only [h l hl], rfl]

end Refine.Freshet.Prepare.Vouch
