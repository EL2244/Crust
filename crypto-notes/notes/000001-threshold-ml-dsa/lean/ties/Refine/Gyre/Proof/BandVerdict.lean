import Refine.Gyre.Proof.BandMasks
/-! # The verdict on the opened masks -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Band (Inside verdict)
variable {b : band.Band} {pz pr : ℕ → Prop} {d w1 psi o : Slice U32} {e : Slice I64} {D P O : ℕ → Fq}
  {W : ℕ → ZMod 16} {E : ℕ → ℤ}

/-- The opened mask at a place of the list `Z`, whose values start at `s`, and 0 elsewhere. -/
def maskOn (Z : List ℕ) (O : ℕ → Fq) (s w i : ℕ) : Fq := if i ∈ Z then (((O (s + Z.idxOf i)).val % w : ℕ) : Fq) else 0
theorem maskOn_step {l : List Usize} (hn : (l.map (·.val)).Nodup) {k : ℕ} (hk : k < l.length) (O : ℕ → Fq) (s w i : ℕ) :
    (if i ∈ (l.map (·.val)).take (k + 1) then maskOn (l.map (·.val)) O s w i else 0) = if i = (l[k]!).val
      then (((O (s + k)).val % w : ℕ) : Fq) else if i ∈ (l.map (·.val)).take k then maskOn (l.map (·.val)) O s w i else 0 := by
  have hk' : k < (l.map (·.val)).length := by simpa using hk
  have e : (l[k]!).val = (l.map (·.val))[k] := by rw [getElem!_pos l k hk, List.getElem_map]
  rw [List.take_succ_eq_append_getElem hk', e]
  by_cases c : i = (l.map (·.val))[k]
  · rw [if_pos c, if_pos (by simp [c]), maskOn, c, if_pos (List.getElem_mem hk'), hn.idxOf_getElem]
  · rw [if_neg c]; exact if_congr (by simp only [List.mem_append, List.mem_singleton, c, or_false]) rfl rfl
theorem put_vec {β : Type} {n : ℕ} {f : ℕ → Fq} {s : alloc.vec.Vec U32} (h : Has s.val n f) {i : Usize} (hi : i.val < n) {x : U32} {v : Fq}
    (hx : Is x v) (k : alloc.vec.Vec U32 → Result β) {P : β → Prop}
    (hk : ∀ s' : alloc.vec.Vec U32, Has s'.val n (Function.update f i.val v) → k s' ⦃ P ⦄) :
    (do let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s i
        k (back x)) ⦃ P ⦄ := by
  have := h.1
  step as ⟨w, back, _, eb⟩
  refine hk _ ?_
  rw [eb, alloc.vec.Vec.set_val_eq]
  exact h.set hx
theorem has_zeros (n : ℕ) : Has (List.replicate n 0#u32) n fun _ => 0 :=
  ⟨List.length_replicate, fun i hi => by rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; exact is_zero⟩
theorem band_accepts_spec (hz : Lists b.z.val 1280 pz) (hr : Lists b.r.val 1536 pr) (hd : Reads d.val 1536 D) (hw : Highs w1.val W)
    (he : Ints e.val E) (hp : Reads psi.val 2816 P) (ho : Has o.val (b.z.val.length + b.r.val.length) O) :
    let low k := verdict (D k) (W k) (E k) (P (1280 + k) - 16 * maskOn (b.r.val.map (·.val)) O b.z.val.length 8192 k).val
    band.Band.accepts b d w1 e psi o ⦃ r => r = true ↔
      (∀ i < 1280, Inside (P i - 8 * maskOn (b.z.val.map (·.val)) O 0 32768 i).val) ∧ (∀ k < 1536, low k ≠ none) ∧
      ((Finset.range 1536).filter fun k => low k = some true).card ≤ 55 ⦄ := by
  intro low
  unfold band.Band.accepts band.Band.accepts_loop0 band.Band.accepts_loop1 band.Band.accepts_loop2 band.Band.accepts_loop3
  have h1 := N1_val; have h2 := N2_val; have l1 := hz.length_le; have l2 := hr.length_le
  have m1 : band.MASK_BITS.val = 15 := by unfold band.MASK_BITS; rfl
  have m2 : band.MASK2_BITS.val = 13 := by unfold band.MASK2_BITS; rfl
  refine spec_bind (len_spec hz hr) fun n hn => ?_
  have en : Slice.len o = n := UScalar.eq_of_val_eq (by rw [hn]; exact ho.1)
  rw [en, if_neg (by simp)]
  step as ⟨i2, e2⟩
  step as ⟨k0, ek0⟩
  set Z := b.z.val.map (·.val) with hZ
  set Y := b.r.val.map (·.val) with hY
  have hk0 : Has k0.val 2816 fun _ => 0 := by
    rw [ek0, show i2.val = 2816 by omega]
    exact has_zeros 2816
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32) => Has s.val 2816 fun i =>
    if i ∈ Z.take k then maskOn Z O 0 32768 i else 0) (fun s => Has s.val 2816 (maskOn Z O 0 32768)) _ _ _ (by simp)
    (by simpa using hk0) ?_ ?_) fun k1 hk1 => ?_
  · intro k it it' s hk en h
    have hk : k.val < b.z.val.length := hk
    simp only [band.Band.accepts_loop0.body, en, bind_tc_ok]
    refine spec_bind (read_slice ho.reads rfl (by omega)) fun y hy => cut_spec hy (by omega) _ fun v hv =>
      spec_bind (read_place _ k hk) fun i hi => ?_
    have := hi ▸ hz.lt hk
    refine put_vec h (by omega) hv (fun s' => ok (cont (it', s'))) fun s' hs => (spec_ok _).2 ⟨_, rfl, hs.congr fun j _ => ?_⟩
    rw [maskOn_step hz.nodup hk, Function.update_apply, hi, m1, zero_add]; rfl
  · intro it it' s en h
    simp only [band.Band.accepts_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun i _ => ?_⟩
    rw [List.take_of_length_le (by simp [hZ])]
    unfold maskOn; split_ifs <;> rfl
  have hZ0 (i : ℕ) (hi : 1280 ≤ i) : maskOn Z O 0 32768 i = 0 := if_neg fun c => by
    rw [hZ, hz] at c; have := List.mem_range.1 (List.mem_of_mem_filter c); omega
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32) => Has s.val 2816 fun i => if i < 1280 then maskOn Z O 0 32768 i
    else if i - 1280 ∈ Y.take k then maskOn Y O b.z.val.length 8192 (i - 1280) else 0) (fun s => Has s.val 2816 fun i =>
    if i < 1280 then maskOn Z O 0 32768 i else maskOn Y O b.z.val.length 8192 (i - 1280)) _ _ _ (by simp)
    (hk1.congr fun i _ => by
      by_cases c : i < 1280
      · exact (if_pos c).symm
      · exact (hZ0 i (by omega)).trans ((if_neg c).trans (if_neg List.not_mem_nil)).symm) ?_ ?_) fun k2 hk2 => ?_
  · intro k it it' s hk en h
    have hk : k.val < b.r.val.length := hk
    simp only [band.Band.accepts_loop1.body, en, bind_tc_ok]
    refine spec_bind (Usize.add_spec (x := b.z.len) (y := k) (by scalar_tac)) fun j ej => ?_
    refine spec_bind (read_slice ho.reads (k := b.z.val.length + k.val) (by simpa using ej) (by omega)) fun y hy =>
      cut_spec hy (by omega) _ fun v hv => spec_bind (read_place _ k hk) fun i hi => ?_
    have := hi ▸ hr.lt hk
    refine spec_bind (Usize.add_spec (x := circuit.N1) (y := i) (by scalar_tac)) fun i5 e5 => ?_
    refine put_vec h (i := i5) (by omega) hv (fun s' => ok (cont (it', s'))) fun s' hs => (spec_ok _).2 ⟨_, rfl, hs.congr fun j _ => ?_⟩
    rw [maskOn_step hr.nodup hk, Function.update_apply, ← hi, m2]
    by_cases c : j < 1280
    · rw [if_neg (by omega), if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' s en h
    simp only [band.Band.accepts_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun i _ => if_congr Iff.rfl rfl ?_⟩
    rw [List.take_of_length_le (by simp [hY])]
    unfold maskOn; split_ifs <;> rfl
  refine spec_bind (all_loop _ (fun i => Inside (P i - 8 * maskOn Z O 0 32768 i).val) _ _ _ (by simp) ?_ ?_) fun ok1 hok => ?_
  · intro k it it' x _ hk en
    simp only [band.Band.accepts_loop2.body, en, bind_tc_ok, lift]
    split
    · refine spec_bind (read_slice hp rfl (by omega)) fun y hy => spec_bind (read_vec hk2.reads rfl (by omega)) fun u hu =>
        spec_bind (mul_is (is_lit 8#u32 8 rfl (by decide)) hu) fun v hv => spec_bind (sub_is hy hv) fun w hw' =>
        spec_bind (inside_spec _) fun r hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr', hw'.wide.1, if_pos (by omega)]
      simp [*]
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' x en
    simp [band.Band.accepts_loop2.body, en]
  refine spec_bind (index_loop _ (fun k (s : Bool × I32) => (s.1 = true ↔ ok1 = true ∧ ∀ j < k, low j ≠ none) ∧
    s.2.val = ((Finset.range k).filter fun j => low j = some true).card) (fun s : Bool × I32 => (s.1 = true ↔ ok1 = true ∧ ∀ j < 1536, low j ≠ none) ∧
    s.2.val = ((Finset.range 1536).filter fun j => low j = some true).card) _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨x, c⟩ hk en ⟨h3, h4⟩
    dsimp only at h3 h4
    simp only [band.Band.accepts_loop3.body, en, bind_tc_ok, lift]
    step as ⟨j, ej⟩
    refine spec_bind (read_slice hp (k := 1280 + k.val) (by omega) (by omega)) fun y hy => ?_
    step as ⟨j', ej'⟩
    refine spec_bind (read_vec hk2.reads (k := 1280 + k.val) (by omega) (by omega)) fun u hu =>
      spec_bind (mul_is (is_lit 16#u32 16 rfl (by decide)) hu) fun v hv => spec_bind (sub_is hy hv) fun w hw' => ?_
    obtain ⟨w1', w2'⟩ := hw'.wide
    refine read_verdict hd hw he (by omega) _ fun a b' c' hv' => spec_bind (hv' _ (abs_le.2 (by omega))) fun r hr' => ?_
    have hl : r = low k.val := by
      rw [hr', w1', if_neg (by omega), Nat.add_sub_cancel_left]; rfl
    have hc := (Finset.card_filter_le (Finset.range k.val) fun j => low j = some true).trans_eq (Finset.card_range _)
    have all (c1 : low k.val ≠ none) : (∀ j < k.val + 1, low j ≠ none) ↔ ∀ j < k.val, low j ≠ none :=
      ⟨fun h j hj => h j (by omega), fun h j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) (· ▸ c1)⟩
    clear hr'
    rcases r with _ | _ | _
    · refine (spec_ok _).2 ⟨_, rfl, ⟨by simp, fun h => (h.2 _ (by omega) hl.symm).elim⟩, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [← hl])]; exact h4
    · refine (spec_ok _).2 ⟨_, rfl, by rw [all (by simp [← hl])]; exact h3, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [← hl])]; exact h4
    · simp only [if_true]
      step as ⟨c1, ec⟩
      refine ⟨_, rfl, by rw [all (by simp [← hl])]; exact h3, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert, if_pos hl.symm, Finset.card_insert_of_notMem (by simp)]
      show c1.val = _
      push_cast; omega
  · rintro it it' ⟨x, c⟩ en h
    simp only [band.Band.accepts_loop3.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2 ▸ h⟩
  rintro ⟨x, c⟩ ⟨h3, h4⟩
  dsimp only at h3 h4
  show (if x = true then ok (decide (c ≤ 55#i32)) else ok false : Result Bool) ⦃ _ ⦄
  have h5 : ok1 = true ↔ ∀ i < 1280, Inside (P i - 8 * maskOn Z O 0 32768 i).val := by
    rw [hok, h1]; simp
  split
  · refine (spec_ok _).2 ?_
    have := h3.1 ‹_›
    rw [decide_eq_true_iff, ← h5]
    show c.val ≤ 55 ↔ _
    exact ⟨fun h => ⟨this.1, this.2, by omega⟩, fun h => by have := h.2.2; omega⟩
  · exact (spec_ok _).2 ⟨by simp, fun h => absurd (h3.2 ⟨h5.2 h.1, h.2.1⟩) ‹_›⟩
end Refine.Gyre
