import Refine.Frazil.Proof.Garble.Open.Sums
/-! # The walk through the tables of one garbler -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}

theorem row_fits (p : Profile) {t x : ℕ} (ht : t < 5) (h1 : 1 ≤ x) (hx : x < primeAt p t) :
    33 * (((primes p).take t).sum - t + (x - 1)) + 33 ≤ firstBytes p := by
  unfold primeAt firstBytes at *
  rcases primes_mem p with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at hx ⊢ <;> interval_cases t <;> simp at hx ⊢ <;> omega
theorem xor_take {a : Bytes} (b : Bytes) {n : ℕ} (h : a.length ≤ n) : xorBytes a (b.take n) = xorBytes a b := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp [xorBytes]

theorem add_row_spec (h : InTwo p) (hw : IsWalk w p) (table : Slice U8) (t x : Usize) (sum : Slice U64) (ht : t.val < 5)
    (hx : x.val < primeAt p t.val) (hb : tableBytes p ≤ table.val.length) (hl : sum.val.length = lastCount p)
    (hs : ∀ a ∈ nats sum.val, a < lastPrime p) : garble.add_row w table t x sum ⦃ good y => y.val.length = lastCount p ∧
      (∀ a ∈ nats y.val, a < lastPrime p) ∧ (good = true ↔ (rowAt p (bytes table.val) t.val x.val).isSome) ∧
      ∀ u ∈ rowAt p (bytes table.val) t.val x.val,
        nats y.val = vecMod (lastPrime p) (lastCount p) fun i => nth _ (nats sum.val) i + nth _ u i ⦄ := by
  have f := primeAt_facts p ht
  have hm := hw.last.1
  unfold garble.add_row rowAt
  split <;> rename_i c
  · have c : x.val = 0 := by rw [c]; rfl
    refine (spec_ok _).2 ⟨hl, hs, by simp [c], fun u hu => ?_⟩
    obtain rfl : List.replicate (lastCount p) 0 = u := by simpa [c] using hu
    rw [← residues_nth hs, nats_length, hl]
    refine residues_congr fun i hi => ?_
    rw [← hl, ← nats_length, residues_nth hs]
    simp [nth, ← hl, hl ▸ hi]
  have c : x.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
  have fit := row_fits p ht (by omega) hx
  rw [tableBytes] at hb
  rw [if_neg c]
  revert hm
  generalize e : w.last = l
  obtain ⟨m, n⟩ := l
  intro hm
  simp only [uncurry_apply_pair]
  step with walk_row_spec hw t x ht.le (by omega) (by omega) as ⟨i, hi⟩
  have := packed_val
  step as ⟨s, es, ls⟩
  have : small.PACKED.val ≤ s.val.length := by rw [es, List.length_drop]; omega
  step as ⟨s1, es1, ls1⟩
  refine spec_mono (add_packed_spec hm s1 sum (by simpa using ls1) hs) ?_
  rintro ⟨g, y⟩ hy
  rw [cut_bytes es es1, hl, hi, packed_val] at hy
  exact hy

theorem walk_to_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g : Usize) (table : Slice U8) (v : U64)
    (labels : Slice (alloc.vec.Vec U64)) {y} (ht : tableBytes p ≤ table.val.length) (h5 : 5 ≤ labels.val.length)
    (hl : ∀ x ∈ labels.val, ∀ a ∈ x.val, a.val < 2 ^ 32)
    (e : walkTo p (nameOf n) g.val (bytes table.val) v.val (labels.val.map (nats ·.val)) = some y) :
    garble.walk_to w n g table v labels ⦃ r => r.map (bytes ·.val) = y ⦄ := by
  have := usize_big
  have hb := h.bytes
  obtain ⟨l1, l2, l3, l4⟩ := h.ends
  simp only [walkTo, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨u, hu, rfl⟩ := e
  obtain ⟨-, hu⟩ := mapM_range hu
  let row (t : ℕ) := rowAt p (bytes table.val) t (v.val % primeAt p t)
  obtain ⟨hm, hc⟩ := hw.last
  obtain ⟨a, b, ⟨m, c⟩, ar, ro, ce⟩ := w
  dsimp only at hm hc
  unfold garble.walk_to garble.walk_to_loop
  simp only [uncurry_apply_pair]
  step with zeros_spec core.clone.CloneU64 0#u64 c rfl as ⟨s0, es⟩
  step with zeros_spec core.clone.CloneU64 0#u64 c rfl as ⟨c0, ec⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Bool) => s.1.val.length = lastCount p ∧
      (∀ a ∈ nats s.1.val, a < lastPrime p) ∧ s.2.1.val.length = lastCount p ∧ (s.2.2 = true ↔ ∀ t < k, (row t).isSome) ∧
      ∀ R : ℕ → List ℕ, (∀ t < k, row t = some (R t)) → nats s.1.val =
        vecMod (lastPrime p) (lastCount p) fun i => ∑ t ∈ Finset.range k, (nth _ (R t) i - nth _ u[t]! i))
    (fun s => (∀ a ∈ nats s.1.val, a < lastPrime p) ∧ (s.2 = true ↔ ∀ t < 5, (row t).isSome) ∧
      ∀ R : ℕ → List ℕ, (∀ t < 5, row t = some (R t)) → nats s.1.val =
        vecMod (lastPrime p) (lastCount p) fun i => ∑ t ∈ Finset.range 5, (nth _ (R t) i - nth _ u[t]! i)) _ _ _ (by simp)
    ⟨by simp [es, hc], by simp [es, nats_zeros]; omega, by simp [ec, hc], by simp, fun R _ => by simp [es, hc, nats_zeros, vecMod]⟩ ?_ ?_) ?_
  · rintro t it it' ⟨s, k, d⟩ ht' e ⟨h1, h2, h3, h4, h6⟩
    dsimp only at h1 h2 h3 h4 h6
    have ht' : t.val < 5 := ht'
    have f := primeAt_facts p ht'
    simp only [garble.walk_to_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.deref_mut]
    refine spec_bind (prime_entry hw t ht') ?_
    rintro ⟨q, _, _⟩ ⟨hq, -⟩
    have q1 : q.m.val = primeAt p t.val := hq.2.2.1
    simp only [uncurry_apply_pair]
    step as ⟨x, ex⟩
    rw [q1] at ex
    have lt : x.val < primeAt p t.val := ex ▸ Nat.mod_lt _ (by omega)
    step as ⟨x', ex'⟩
    have ex' : x'.val = x.val := ex' ▸ to_usize x (by omega)
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    step with add_row_spec h hw table t x' s.slice ht' (ex' ▸ lt) ht h1 h2 as ⟨d', s1, k1, k2, k3, k4⟩
    step as ⟨lb, elb⟩
    have cov : firstCover p (nameOf n) g.val t.val x'.val (nats lb.deref.val) = some u[t.val]! := by
      rw [← hu _ ht', ex', ex, deref_val, elb]
      simp [show t.val < labels.val.length by omega]
    have hb' : ∀ a ∈ lb.deref.val, a.val < 2 ^ 32 := deref_val lb ▸ hl lb (elb ▸ List.getElem_mem _)
    refine spec_bind (first_spec h hw n g t x' lb.deref k.slice ht' hb' h3 cov) fun k' ek => ?_
    obtain ⟨f1, f2⟩ := firstCover_facts h cov
    have lk : k'.val.length = lastCount p := by rw [← f1, ← ek, nats_length]
    step with subV_spec hm s1 (alloc.vec.Vec.deref ⟨k'⟩) (by simp [k1, lk]) k2 (by simpa [ek] using f2) as ⟨s2, e2⟩
    rw [ex', ex] at k3 k4
    simp only [deref_val, vec_mk_val, k1, ek] at e2
    refine ⟨_, rfl, by simpa using congrArg List.length e2, e2 ▸ residues_lt (by omega) _, lk, ?_, fun R hR => ?_⟩
    · simp only [Bool.and_eq_true, h4, k3, Nat.forall_lt_succ_right, row]
    · show nats s2.val = _
      rw [e2, k4 _ (hR _ (by omega)), slice_val, h6 R fun t ht => hR t (by omega)]
      refine residues_congr fun i hi => ?_
      rw [nth_residues (by omega) _ hi, nth_residues (by omega) _ hi, Finset.sum_range_succ]; ring
  · rintro it it' ⟨s, k, d⟩ e ⟨-, h2, -, h4, h6⟩
    simp only [garble.walk_to_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, h4, h6⟩
  rintro ⟨s, good⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
  step with end_spec h hw v as ⟨d, hd⟩
  have lt := endOf_lt h v.val
  step with last_spec hw n g d s.deref (by simpa using word_lt h1 (by omega)) as ⟨out, ho⟩
  have rows := hw.rows
  have lr : ro.val.length = lastPrime p := by simpa using congrArg List.length rows
  step as ⟨o, eo⟩
  have eo : o.map (·.val) = (laterRows p).idxOf? (endOf p v.val) := by
    have := congrArg (·[d.val]?) rows
    simpa [eo, hd, lt, lr] using this
  have last : (match o with
      | none => ok out
      | some row => do
        let (s1, back) ← lift (Array.to_slice_mut out)
        let i ← garble.Walk.row ⟨a, b, (m, c), ar, ro, ce⟩ 5#usize 1#usize
        let i1 ← 32#usize * row
        let i2 ← i + i1
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) table { start := i2 }
        let s3 ← garble.xor s1 s2
        ok (back s3)) ⦃ r => bytes r.val = ((laterRows p).idxOf? (endOf p v.val)).elim (bytes out.val) fun row =>
          xorBytes (bytes out.val) (chunk 32 ((bytes table.val).drop (firstBytes p)) row) ⦄ := by
    rw [← eo]
    cases o with
    | none => simp
    | some r =>
      have : r.val < lastPrime p - cells p := by
        rw [← laterRows_length h]
        exact (List.idxOf?_eq_some_iff.1 eo.symm).1
      rw [tableBytes] at ht
      simp only [Array.to_slice_mut, lift, bind_tc_ok, uncurry_apply_pair]
      step with walk_row_spec hw 5#usize 1#usize le_rfl le_rfl (by decide) as ⟨i, hi⟩
      have hi : i.val = firstBytes p := by rw [hi, firstBytes, ← before_all]; rfl
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨s2, e3, l3⟩
      step with xorG_spec out.to_slice s2 (by rw [e3, List.length_drop]; simp; omega) as ⟨s3, e4, l4⟩
      have l4 : s3.val.length = (32#usize).val := by simpa using l4
      simp only [Array.from_slice, Option.map_some, Option.elim_some]
      rw [dif_pos l4, chunk, xor_take _ (by simp), List.drop_drop, ← hi, ← e1, ← e2, ← bytes_drop, ← e3]
      simpa using e4
  refine spec_bind last fun r hr => ?_
  cases c : (List.range 5).mapM row with
  | none =>
    have : ¬ good = true := fun d => by
      have := (mapM_isSome (f := row) (l := List.range 5)).2 fun a ha => h2.1 d a (List.mem_range.1 ha)
      simp [c] at this
    rw [if_neg this]
    simp only [row] at c
    simp only [spec_ok, Option.map_none, c, Option.bind_none]
  | some R =>
    obtain ⟨-, hR⟩ := mapM_range c
    have : good = true := h2.2 fun t ht => by simp [hR t ht]
    rw [if_pos this]
    simp only [row] at c
    simp only [spec_ok, Option.map_some, c, Option.bind_some, hr, ho, deref_val, h3 _ hR, hd]

end Refine.Frazil.Proof
