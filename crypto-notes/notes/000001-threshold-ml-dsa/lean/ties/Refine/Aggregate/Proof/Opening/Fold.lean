import Refine.Aggregate.Proof.Opening.Code
open Refine.Aggregate.Field aggregate_verify.outer.opening

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)

theorem fold_pt {α E : Type} [Field E] (f : α → E) (l : List α) (i : ℕ) (h : i < l.length) :
    Math.Field.pt (l.map f) i = f l[i] := Field.two_pt_map f l i h

theorem fold_shl (n : Usize) (h : n.val ≤ 30) : (1#usize <<< n) ⦃ z => z.val = 2 ^ n.val ⦄ := by
  have hb : n.val < UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq
    simp only [UScalarTy.numBits]; omega
  refine spec_mono (UScalar.ShiftLeft_spec (1#usize) n _ hb rfl) fun z hz => ?_
  have : 2 ^ n.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h
  rw [hz.1, show (1#usize).val = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  have := System.Platform.numBits_eq
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [UScalar.size, UScalarTy.numBits]
  omega

theorem fold_deref {α : Type} (v : Vec α) : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

theorem fold_slice {α : Type} (l : List α) (n : ℕ) : List.slice 0 n l = l.take n := by simp [List.slice]

theorem fold_max : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem fold_vi {α : Type} (v : Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val] ⦄ := alloc.vec.Vec.index_usize_spec v i h

theorem fold_si {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val] ⦄ := Slice.index_usize_spec v i h

@[step] theorem halve_spec (row : Slice S2) (half : Usize) (keep take : S2) (h : 2 * half.val ≤ row.val.length) :
    halve row half keep take ⦃ r => l2 r.val = halveTo (l2 row.val) half.val (toE2 keep) (toE2 take) half.val ⦄ := by
  unfold halve halve_loop
  refine Field.range_loop _ half.val
    (fun j (r : Slice S2) => l2 r.val = halveTo (l2 row.val) half.val (toE2 keep) (toE2 take) j) _ _ _ rfl (by simp)
    (halveTo_zero _ _ _ _).symm ?_ ?_
  · intro i it it' r hi eq hr
    have hl : r.val.length = row.val.length := by simpa using congrArg List.length hr
    unfold halve_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨s, hs, hz⟩
    step as ⟨x, hx⟩
    step as ⟨s2, hs2, hz2⟩
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    step as ⟨s4, hs4, hz4⟩
    step as ⟨z, hz5⟩
    step as ⟨r', hr'⟩
    refine ⟨r', rfl, ?_⟩
    rw [halveTo_succ, ← hr, fold_pt _ _ _ (by omega), fold_pt _ _ _ (by omega), hr', Slice.set_val_eq, l2,
      List.map_set, hz5, hz4, hz2, hz, hx, hy, zero_add]
    simp only [hj]
  · intro it r eq hr
    unfold halve_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

@[step] theorem Fold_of_spec (f : Fold) (x : U64) (row : Vec S2) (h : f.r.val.length = f.beta.val.length)
    (hk : f.r.val.length ≤ 30) :
    Fold.of f x row ⦃ z => toE2 z = foldOf (l2 f.r.val) (l2 f.beta.val) (algebraMap K E2 (toK x)) (l2 row.val) ⦄ := by
  unfold Fold.of Fold.of_loop
  refine spec_bind (fold_shl _ (by simpa using hk)) fun n hn => ?_
  have hn : n.val = 2 ^ f.r.val.length := by simpa using hn
  refine spec_bind (alloc.vec.Vec.resize_spec _ row n _ (S2_clone_eq _)) fun row1 h1 => ?_
  have hk' : (l2 f.r.val).length = f.r.val.length := by simp
  have h0 : l2 row1.val = padded (l2 row.val) (2 ^ f.r.val.length) := by
    rw [h1, hn]; simp [List.resize, padded, List.map_take]
  refine spec_bind (Field.range_loop _ f.r.val.length
    (fun j (x' : Vec S2 × Usize) => l2 x'.1.val =
      foldTo (l2 f.r.val) (l2 f.beta.val) (algebraMap K E2 (toK x)) (l2 row.val) j ∧
      x'.2.val = 2 ^ (f.r.val.length - j))
    (fun v : Vec S2 => l2 v.val =
      foldTo (l2 f.r.val) (l2 f.beta.val) (algebraMap K E2 (toK x)) (l2 row.val) f.r.val.length)
    _ _ (by simp) (by simp) ⟨by rw [h0, ← hk']; rfl, ?_⟩ ?_ ?_) fun v hv => ?_
  · have := congrArg List.length h0
    simpa using this
  · rintro i it it' ⟨v, half⟩ hi eq ⟨hv, hh⟩
    dsimp only at hv hh
    have hl : v.val.length = 2 ^ f.r.val.length := by simpa using congrArg List.length hv
    unfold Fold.of_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi f.r i (by omega)) fun r hr => ?_
    refine spec_bind (fold_vi f.beta i (by omega)) fun β hβ => ?_
    refine spec_bind (Usize.div_spec half (y := 2#usize) (by decide)) fun half1 hh1 => ?_
    have hh1 : half1.val = half.val / 2 := hh1
    have e1 : half1.val = 2 ^ (f.r.val.length - (i.val + 1)) := by rw [hh1, hh, half_step hi]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨s1, e2⟩
    step as ⟨s2, e3⟩
    step as ⟨s3, e4⟩
    have hle : 2 * half1.val ≤ v.slice.val.length := by
      have : 2 ^ (f.r.val.length - (i.val + 1) + 1) ≤ 2 ^ f.r.val.length :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      change _ ≤ v.val.length
      rw [hl, e1]; omega
    refine spec_bind (halve_spec v.slice half1 s1 s3 hle) fun s4 e5 => (spec_ok _).2 ⟨_, rfl, ?_, e1⟩
    change l2 s4.val = _
    rw [e5, foldTo, ← hv, hk', fold_pt toE2 f.r.val _ hi, fold_pt toE2 f.beta.val _ (by omega), e1, e4, e3, e2,
      hr, hβ, toE2_ONE]
    rfl
  · rintro it ⟨v, half⟩ eq ⟨hv, _⟩
    unfold Fold.of_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
  · have hl : v.val.length = 2 ^ f.r.val.length := by simpa using congrArg List.length hv
    have hpos : 0 < v.val.length := by rw [hl]; positivity
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_mono (fold_vi v 0#usize hpos) fun z hz => ?_
    rw [foldOf, hk', ← hv, fold_pt toE2 v.val 0 hpos, hz]
    rfl

@[step] theorem first_weight_spec (f : Fold) :
    Fold.first_weight f ⦃ z => toE2 z = firstWeightTo (l2 f.r.val) f.r.val.length ⦄ := by
  unfold Fold.first_weight Fold.first_weight_loop
  refine Field.range_loop _ f.r.val.length
    (fun j (s : S2) => toE2 s = firstWeightTo (l2 f.r.val) j) _ _ _ (by simp) (by simp)
    (by simp [firstWeightTo_zero]) ?_ ?_
  · intro i it it' s hi eq hs
    unfold Fold.first_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [firstWeightTo_succ, fold_pt _ _ _ hi, hz, hy, hs, hx, toE2_ONE]
  · intro it s eq hs
    unfold Fold.first_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩

@[step] theorem first_term_spec (f : Fold) (table o : Slice S2) (a rest : Slice U64)
    (h : f.r.val.length = f.beta.val.length) (hk : f.r.val.length ≤ 30) (ht : table.val.length ≤ 2 ^ 30)
    (ho : o.val.length ≤ 2 ^ 30) (ha : 4 ≤ a.val.length) :
    first_term f table o a rest ⦃ z => toE2 z =
      firstTerm (l2 f.r.val) (l2 f.beta.val) (l2 table.val) (l2 o.val) (lk a.val) (elems (wds rest.val)) ⦄ := by
  unfold first_term
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun row1 hr1 => ?_
  have hr1 : row1.val = [subfield.S2.ZERO] := by simpa [alloc.vec.Vec.with_capacity] using hr1
  refine spec_bind (push_elements_spec row1 rest (by rw [hr1]; have := rest.property; have := fold_max; simp only [List.length_singleton]; omega)) fun row2 hr2 => ?_
  refine spec_bind (encoded_spec table a ht ((lowBits_le _).2.trans ha)) fun s1 e1 => ?_
  refine spec_bind (over_spec o a ho ((lowBits_le _).2.trans ha) (by omega)) fun s2 e2 => ?_
  step as ⟨s3, e3⟩
  refine spec_bind (fold_si a 0#usize (by show 0 < _; omega)) fun x hx => ?_
  refine spec_bind (Fold_of_spec f x row2 h hk) fun s4 e4 => ?_
  step as ⟨s5, e5⟩
  rw [e5, e4, e3, e2, e1, hr2, hr1, firstTerm, fold_pt toK a.val 0 (by omega), hx]
  simp only [l2, List.map_cons, List.map_nil, toE2_ZERO, List.cons_append, List.nil_append]
  rfl

@[step] theorem sample_weight_spec (g : S2) (s p : Slice S2) (h : p.val.length ≤ s.val.length) :
    sample_weight g s p ⦃ z => toE2 z = sampleWeight (toE2 g) (l2 s.val) (l2 p.val) ⦄ := by
  unfold sample_weight sample_weight_loop
  have hp : (l2 p.val).length = p.val.length := by simp
  refine Field.range_loop _ p.val.length
    (fun j (w : S2) => toE2 w = weightTo (toE2 g) (l2 s.val) (l2 p.val) j) _ _ _ (by simp) (by simp)
    (by simp [weightTo_zero]) ?_ ?_
  · intro i it it' w hi eq hw
    unfold sample_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [weightTo_succ, fold_pt _ _ _ hi, fold_pt _ s.val _ (by omega), hz, hu, he, hb, hw, ha, hc, hd, toE2_ONE]
  · intro it w eq hw
    unfold sample_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw.trans (by rw [← hp]; rfl)⟩

@[step] theorem query_weight_spec (g : S2) (x : Slice U64) (p : Slice S2) (h : p.val.length ≤ x.val.length) :
    query_weight g x p ⦃ z => toE2 z = queryWeight (toE2 g) (lk x.val) (l2 p.val) ⦄ := by
  unfold query_weight query_weight_loop
  have hp : (l2 p.val).length = p.val.length := by simp
  refine Field.range_loop _ p.val.length
    (fun j (w : S2) => toE2 w = weightTo (toE2 g) ((lk x.val).map (algebraMap K E2)) (l2 p.val) j) _ _ _ (by simp) (by simp)
    (by simp [weightTo_zero]) ?_ ?_
  · intro i it it' w hi eq hw
    unfold query_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine spec_bind (fold_si x i (by omega)) fun d hd => ?_
    step as ⟨e, he⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [weightTo_succ_map, fold_pt toE2 p.val _ hi, fold_pt toK x.val _ (by omega), ← hw, ← ha, ← hd]
    rw [hz, hu, he, hb, hc, ← ha, toE2_ONE]
  · intro it w eq hw
    unfold query_weight_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw.trans (by rw [← hp]; rfl)⟩

@[step] theorem Batched_weight_spec (b : Batched) (p : Slice S2) (hn : b.n.val ≤ p.val.length)
    (hs : ∀ e ∈ b.samples.val, b.n.val ≤ e.2.val.length) (hq : ∀ e ∈ b.queries.val, b.n.val ≤ e.2.val.length) :
    Batched.weight b p ⦃ z => toE2 z = (absBatch b).weight (l2 p.val) ⦄ := by
  unfold Batched.weight Batched.weight_loop0 Batched.weight_loop1
  step as ⟨p1, hp1, hp2⟩
  have e1 : l2 p1.val = (l2 p.val).take b.n.val := by rw [hp1, fold_slice]; exact List.map_take ..
  have hp2 : p1.val.length = b.n.val := hp2
  refine spec_bind (Field.range_loop _ b.samples.val.length
    (fun j (w : S2) => toE2 w =
      ((b.samples.val.take j).map fun e => sampleWeight (toE2 e.1) (l2 e.2.val) (l2 p1.val)).sum)
    (fun w : S2 => toE2 w = (b.samples.val.map fun e => sampleWeight (toE2 e.1) (l2 e.2.val) (l2 p1.val)).sum)
    _ _ (by simp) (by simp) (by simp) ?_ ?_) fun w0 hw0 => ?_
  · intro i it it' w hi eq hw
    unfold Batched.weight_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi b.samples i hi) fun ⟨g, s⟩ hg => ?_
    refine spec_bind (fold_vi b.samples i hi) fun ⟨g', s'⟩ hg' => ?_
    have hm := hs _ (hg' ▸ List.getElem_mem hi : (g', s') ∈ b.samples.val)
    refine spec_bind (sample_weight_spec g _ p1 (by rw [fold_deref, hp2]; exact hm)) fun z hz => ?_
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.trans hg'.symm)
    rw [sum_take_succ _ _ hi, ← hg, hu, hw, hz, fold_deref]
  · intro it w eq hw
    unfold Batched.weight_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, by rwa [List.take_length] at hw⟩
  refine Field.range_loop _ b.queries.val.length
    (fun j (w : S2) => toE2 w = toE2 w0 +
      ((b.queries.val.take j).map fun e => queryWeight (toE2 e.1) (lk e.2.val) (l2 p1.val)).sum)
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' w hi eq hw
    unfold Batched.weight_loop1.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi b.queries i hi) fun ⟨g, s⟩ hg => ?_
    refine spec_bind (fold_vi b.queries i hi) fun ⟨g', s'⟩ hg' => ?_
    have hm := hq _ (hg' ▸ List.getElem_mem hi : (g', s') ∈ b.queries.val)
    refine spec_bind (query_weight_spec g _ p1 (by rw [fold_deref, hp2]; exact hm)) fun z hz => ?_
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.trans hg'.symm)
    rw [sum_take_succ _ _ hi, ← hg, hu, hw, hz, fold_deref, add_assoc]
  · intro it w eq hw
    unfold Batched.weight_loop1.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, ?_⟩
    rw [hw, hw0, List.take_length, e1]
    simp only [Batch.weight, absBatch, absSamples, absQueries, List.map_map, Function.comp_def]

@[step] theorem Opened_close_spec (o : Opened) (w : S2) {mu n : ℕ} {G : ℕ → E2} {st : St E2 5}
    (h : OpenedRel mu n o G st) (hn : n ≤ mu) (hmu : mu ≤ 30) :
    Opened.close o w ⦃ r => r = .Ok () ↔ Passes (toE2 w) n G st ⦄ := by
  unfold Opened.close Opened.close_loop
  obtain ⟨hb, hsum⟩ := h.out
  have hlen := h.len
  refine spec_bind (Field.range_loop _ o.batched.val.length
    (fun j (u : S2) => toE2 u = toE2 w + ((o.batched.val.take j).map fun b => (absBatch b).weight st.ro).sum)
    (fun u : S2 => toE2 u = toE2 w + ((o.batched.val.map absBatch).map fun b => b.weight st.ro).sum)
    _ _ (by simp) (by simp) (by simp) ?_ ?_) fun u hu => ?_
  · intro i it it' u hi eq hu
    unfold Opened.close_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi o.batched i (hi)) fun b hg => ?_
    obtain ⟨b1, b2, b3⟩ := hb _ (List.mem_map_of_mem (hg ▸ List.getElem_mem hi : b ∈ o.batched.val))
    refine spec_bind (Batched_weight_spec b _ (by rw [fold_deref, hlen]; exact b1)
      (fun e he => by simpa [absBatch] using b2 _ (List.mem_map_of_mem he))
      (fun e he => by simpa [absBatch] using b3 _ (List.mem_map_of_mem he))) fun z hz => ?_
    step as ⟨v, hv⟩
    refine ⟨v, rfl, ?_⟩
    rw [sum_take_succ _ _ hi, ← hg, hv, hu, hz, fold_deref, h.point, add_assoc]
  · intro it u eq hu
    unfold Opened.close_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, by rw [hu, List.take_length, List.map_map]; rfl⟩
  have hn' := h.n
  refine spec_bind (alloc.vec.Vec.index_RangeTo_spec o.point ⟨o.n⟩ (by show o.n.val ≤ o.point.val.length; omega)) fun s ⟨e1, e2⟩ => ?_
  have e2 : s.length = n := by rw [e2, ← hn']
  have e1 : l2 s.val = st.ro.take n := by rw [e1, fold_slice, ← h.point, ← hn']; exact List.map_take ..
  refine spec_bind (two_eq_table_spec s (by omega)) fun v e3 => ?_
  step as ⟨d, e4⟩
  step as ⟨f, e5⟩
  step as ⟨c, e9⟩
  have hro : st.ro.length = mu := by rw [← h.point]; simpa using hlen
  have key : toE2 f = found (toE2 w) (o.batched.val.map absBatch) st.ro (l2 o.table.val) n := by
    rw [e5, hu, e4, fold_deref, fold_deref, e3, found, List.length_take, min_eq_left (by omega), e2, ← e1]
    rfl
  rw [found_eq h.out (fun _ => toE2 w) hro.ge (by omega)] at key
  have hp : c = true ↔ Passes (toE2 w) n G st := by rw [e9, key, h.claim, ← h.table]; rfl
  unfold base.check
  cases c <;> simp at hp ⊢ <;> exact hp

end Refine.Aggregate.Opening
