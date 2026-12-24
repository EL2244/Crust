import Refine.Frazil.Proof.Garble.Kit
/-! # The tables of a garbler -/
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
variable [X : Ext] {p : Profile} {w : garble.Walk} {r : Modulus} {m : ℕ}

theorem reduceV_spec (h : IsSmallModulus r m) (x : Slice U32) (out : Slice U64) (hl : out.val.length ≤ x.val.length) :
    garble.reduce r x out ⦃ z => nats z.val = vecMod m out.val.length (nth m (nats x.val)) ⦄ := by
  unfold garble.reduce garble.reduce_loop
  have hm : NeZero m := ⟨by have := h.1; omega⟩
  refine spec_mono (Gaps.slice_loop _ (fun j v => v.val = (nth m (nats x.val) j).val) out ?_ ?_) fun z hz => nats_of hz.1 hz.2
  · intro i it it' y hi e hy _
    simp only [garble.reduce_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with reduceM_spec h as ⟨c, hc⟩
    step as ⟨s, hs⟩
    refine ⟨c, ?_, by rw [hs]⟩
    rw [hc, hb, nth, nats_get _ (by omega), ZMod.val_natCast, ha]; simp
  · intro it it' y e
    simp [garble.reduce_loop.body, e]
theorem add_times_spec (h : IsSmallModulus r m) (row delta : Slice U64) (a : U64) (hl : row.val.length ≤ delta.val.length) (ha : a.val < m)
    (hx : ∀ a ∈ nats row.val, a < m) (hy : ∀ a ∈ nats delta.val, a < m) : garble.add_times r row a delta ⦃ z =>
      nats z.val = vecMod m row.val.length fun i => nth m (nats row.val) i + (a.val : ZMod m) * nth m (nats delta.val) i ⦄ := by
  unfold garble.add_times garble.add_times_loop
  refine spec_mono (Gaps.slice_loop _ (fun j v => v.val = (nth m (nats row.val) j + (a.val : ZMod m) * nth m (nats delta.val) j).val) row ?_ ?_)
    fun z hz => nats_of hz.1 hz.2
  · intro i it it' y hi e hyl hyi
    simp only [garble.add_times_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have hm := h.2.1
    have b1 : b = row.val[i.val] := by rw [hb, ← getElem!_pos y.val _ (by omega), hyi, getElem!_pos row.val _ hi]
    have b2 : b.val < m := b1 ▸ hx _ (List.mem_map_of_mem (List.getElem_mem hi))
    have c2 : c.val < m := hc ▸ hy _ (List.mem_map_of_mem (List.getElem_mem _))
    have ac : a.val * c.val < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
    have d1 : d.val = a.val * c.val := by
      rw [hd, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, Refine.Mldsa.size64]; exact Nat.mod_eq_of_lt (by omega)
    step with addM_spec h as ⟨f, hf⟩
    step as ⟨s, hs⟩
    refine ⟨f, ?_, by rw [hs]⟩
    rw [hf, d1, nth, nth, nats_get _ hi, nats_get _ (by omega), b1, hc]; simp
  · intro it it' y e
    simp [garble.add_times_loop.body, e]

/-- Row x of the table for prime number t, from the covers u. -/
def firstRow (p : Profile) (t : ℕ) (u : List (List ℕ)) (Δ' : List ℕ) (x : ℕ) : Bytes :=
  packed (lastPrime p) (vecMod (lastPrime p) (lastCount p) fun i => nth _ u[x]! i - nth _ u[0]! i +
    (shareOf p t x : ZMod (lastPrime p)) * nth _ Δ' i)
theorem first_rows_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g t : Usize) (ht : t.val < 5) {K Δ : List ℕ}
    {u : List (List ℕ)} (by' delta zero label row : Slice U64) (out : alloc.vec.Vec U8)
    (hu : ∀ x < primeAt p t.val, firstCover p (nameOf n) g.val t.val x (primeLabel p K Δ t.val x) = some u[x]!)
    (hb : nats by'.val = vecMod _ (countFor (primeAt p t.val)) (nth (primeAt p t.val) Δ)) (hd : delta.val.length = lastCount p)
    (hd' : ∀ a ∈ nats delta.val, a < lastPrime p) (hz : nats zero.val = u[0]!) (hl : nats label.val = primeLabel p K Δ t.val 0)
    (hr : row.val.length = lastCount p) (ho : out.val.length < 2 ^ 62) :
    garble.first_rows (w, n) (g, t) (by', delta, zero) label row out ⦃ _ _ y =>
      bytes y.val = bytes out.val ++ (List.range' 1 (primeAt p t.val - 1)).flatMap (firstRow p t.val u (nats delta.val)) ⦄ := by
  obtain ⟨-, p1, p2, -⟩ := primeAt_facts p ht
  obtain ⟨wh, pr, ⟨la, co⟩, ar, ro, ce⟩ := w
  have hb' := big W
  have l1 : IsSmallModulus la (lastPrime p) := hw.last.1
  have l2 : lastPrime p ≤ 151 := by rcases h.last with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have l0 : 0 < lastPrime p := by have := l1.1; omega
  have z0 := firstCover_facts h (hu 0 (by omega))
  unfold garble.first_rows
  simp only [alloc.vec.Vec.index_slice_index]
  step with prime_entry hw t ht as ⟨π, c, ι, hπ, _, _⟩
  step as ⟨e, he⟩
  have he : e.val = primeAt p t.val := by rw [he, cast_size _ (by have := hπ.2.2.1; omega), hπ.2.2.1]
  unfold garble.first_rows_loop
  refine index_loop _ (fun k (s : Slice U64 × Slice U64 × alloc.vec.Vec U8) => 1 ≤ k ∧ nats s.1.val = primeLabel p K Δ t.val (k - 1) ∧
    s.2.1.val.length = lastCount p ∧ bytes s.2.2.val = bytes out.val ++ (List.range' 1 (k - 1)).flatMap (firstRow p t.val u (nats delta.val)))
    _ _ _ _ (by simp; omega) ⟨le_rfl, hl, hr, by simp⟩ ?_ ?_
  · rintro x it it' ⟨a, b, o⟩ hx nx ⟨k1, ha, hb1, ho1⟩
    dsimp only at ha hb1 ho1
    simp only [garble.first_rows_loop.body, nx, bind_tc_ok]
    have la : a.val.length = countFor (primeAt p t.val) := by rw [← nats_length, ha]; simp [primeLabel]
    have lb : by'.val.length = countFor (primeAt p t.val) := by rw [← nats_length, hb]; simp
    step with addV_spec hπ a by' (by omega) (ha ▸ residues_lt (by omega) _) (hb ▸ residues_lt (by omega) _) as ⟨a', ha'⟩
    have e1 : nats a'.val = primeLabel p K Δ t.val x.val := by
      rw [ha', la, primeLabel]
      refine residues_congr fun i hi => ?_
      rw [ha, hb, primeLabel, nth_residues (by omega) _ hi, nth_residues (by omega) _ hi, Nat.cast_sub k1]
      push_cast; ring
    have hx' : x.val < primeAt p t.val := he ▸ hx
    have ux := firstCover_facts h (hu _ hx')
    step with first_spec h hw n g t x a' b ht (word_res e1 (by omega) (by omega)) hb1 (e1 ▸ hu _ hx') as ⟨b1, hb2⟩
    step as ⟨x', hx''⟩
    have ex : x'.val = x.val := by rw [hx'']; exact usize_cast_u64 x
    step with share_spec h hw t x' ht (ex ▸ hx') as ⟨s, hs⟩
    have lb1 : b1.val.length = lastCount p := by rw [← nats_length, hb2, ux.1]
    step with add_times_spec l1 b1 delta s (by omega) (hs ▸ shareOf_lt h _ _) (hb2 ▸ ux.2) hd' as ⟨b2, hb3⟩
    have lb2 : b2.val.length = lastCount p := by rw [← nats_length, hb3]; simp [lb1]
    have lz : zero.val.length = lastCount p := by rw [← nats_length, hz, z0.1]
    step with subV_spec l1 b2 zero (by omega) (hb3 ▸ residues_lt l0 _) (hz ▸ z0.2) as ⟨b3, hb4⟩
    step with packM_spec l1 b3 (word_res hb4 l0 (by omega)) as ⟨k, hk⟩
    step as ⟨s', hs'⟩
    have lo : o.val.length = out.val.length + 33 * (x.val - 1) := by
      rw [bytes_len ho1, List.length_append, bytes_length, flatMap_len (n := 33) fun _ _ => by simp [firstRow]]; simp
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, by simpa using e1, by rw [← nats_length, hb4]; simp [lb2], ?_⟩
    dsimp only
    rw [ho', bytes_append, ho1, hs', to_slice_val, hk, show x.val + 1 - 1 = x.val - 1 + 1 by omega, List.range'_concat, List.flatMap_append,
      List.append_assoc, show 1 + 1 * (x.val - 1) = x.val by omega]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, firstRow]
    congr 3
    rw [hb4, lb2]
    refine residues_congr fun i hi => ?_
    rw [hb3, lb1, nth_residues l0 _ hi, hb2, hz, hs, ex]; ring
  · rintro it it' ⟨a, b, o⟩ nx ⟨-, -, -, ho1⟩
    simp only [garble.first_rows_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ ho1⟩

theorem first_table_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g t : Usize) (ht : t.val < 5) (own step : Slice U32)
    (delta sum : Slice U64) (out : alloc.vec.Vec U8) {T} (h1 : 52 ≤ own.val.length) (h2 : 52 ≤ step.val.length)
    (hd : delta.val.length = lastCount p) (hd' : ∀ a ∈ nats delta.val, a < lastPrime p) (hs : sum.val.length = lastCount p)
    (hs' : ∀ a ∈ nats sum.val, a < lastPrime p) (ho : out.val.length < 2 ^ 62)
    (e : firstTable p (nameOf n) g.val (nats own.val) (nats step.val) (nats delta.val) t.val = some T) :
    garble.first_table (w, n) (g, t) (own, step) delta sum out ⦃ s y => bytes y.val = bytes out.val ++ T.2 ∧
      nats s.val = vecMod (lastPrime p) (lastCount p) fun i => nth _ (nats sum.val) i - nth _ T.1 i ⦄ := by
  obtain ⟨-, p1, p2, p3, -⟩ := primeAt_facts p ht
  simp only [firstTable, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨u, hu, rfl⟩ := e
  have hu := (mapM_range hu).2
  have z0 := firstCover_facts h (hu 0 (by omega))
  obtain ⟨wh, pr, ⟨la, co⟩, ar, ro, ce⟩ := w
  unfold garble.first_table
  simp only [alloc.vec.Vec.index_slice_index]
  step with prime_entry hw t ht as ⟨π, c, ι, hπ, hc, _⟩
  have lc : co.val = lastCount p := hw.last.2
  have l1 : IsSmallModulus la (lastPrime p) := hw.last.1
  step with zeros_spec as ⟨v0, e0⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with zeros_spec as ⟨v1, e1⟩
  step with zeros_spec as ⟨v2, e2⟩
  step with zeros_spec as ⟨v3, e3⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut,
    deref_mk, lift, bind_tc_ok]
  step with reduceV_spec hπ own v0.slice (by simp [e0, hc]; omega) as ⟨a, ha⟩
  step with reduceV_spec hπ step v1.slice (by simp [e1, hc]; omega) as ⟨b, hb⟩
  simp only [deref_mk]
  simp only [slice_val, e0, e1, List.length_replicate, hc] at ha hb
  have ea : nats a.val = primeLabel p (nats own.val) (nats step.val) t.val 0 := by rw [ha, primeLabel]; exact residues_congr fun i _ => by simp
  step with first_spec h hw n g t 0#usize a v2.slice ht (word_res ha (by omega) (by omega)) (by simp [e2, lc])
    (ea ▸ hu 0 (by omega)) as ⟨z, hz⟩
  step with subV_spec l1 sum z (by rw [← nats_length z.val, hz, z0.1, hs]) hs' (hz ▸ z0.2) as ⟨s, hs1⟩
  step with first_rows_spec W h hw n g t ht b delta z a v3.slice out hu hb hd hd' hz ea (by simp [e3, lc]) ho as ⟨_, _, y, hy⟩
  exact ⟨hy, by rw [hs1, hs, hz]⟩

theorem first_tables_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g : Usize) (own step : Slice U32)
    (delta sum : Slice U64) (out : alloc.vec.Vec U8) {T} (h1 : 52 ≤ own.val.length) (h2 : 52 ≤ step.val.length)
    (hd : delta.val.length = lastCount p) (hd' : ∀ a ∈ nats delta.val, a < lastPrime p)
    (hs : nats sum.val = List.replicate (lastCount p) 0) (ho : out.val.length < 2 ^ 61)
    (e : (List.range 5).mapM (firstTable p (nameOf n) g.val (nats own.val) (nats step.val) (nats delta.val)) = some T) :
    garble.first_tables (w, n) g (own, step) delta sum out ⦃ s y => bytes y.val = bytes out.val ++ T.flatMap (·.2) ∧
      y.val.length ≤ out.val.length + 2 ^ 14 ∧
      nats s.val = vecMod (lastPrime p) (lastCount p) fun i => -∑ t ∈ Finset.range 5, nth _ T[t]!.1 i ⦄ := by
  obtain ⟨l5, e⟩ := mapM_range e
  have l0 : 0 < lastPrime p := by have := hw.last.1.1; omega
  unfold garble.first_tables garble.first_tables_loop
  refine index_loop _ (fun k (s : Slice U64 × alloc.vec.Vec U8) => bytes s.2.val = bytes out.val ++ (T.take k).flatMap (·.2) ∧
    s.2.val.length ≤ out.val.length + 2000 * k ∧
    nats s.1.val = vecMod (lastPrime p) (lastCount p) fun i => -∑ t ∈ Finset.range k, nth _ T[t]!.1 i) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp [hs, vecMod]⟩ ?_ ?_
  · rintro t it it' ⟨s, o⟩ ht nx ⟨a1, a2, a3⟩
    have ht : t.val < 5 := ht
    dsimp only at a1 a2 a3
    simp only [garble.first_tables_loop.body, nx, bind_tc_ok]
    step with first_table_spec W h hw n g t ht own step delta s o h1 h2 hd hd' (by rw [← nats_length, a3]; simp)
      (a3 ▸ residues_lt l0 _) (by omega) (e _ ht) as ⟨s', o', b1, b2⟩
    have len : T[t.val]!.2.length ≤ 2000 := by
      have e := e _ ht
      obtain ⟨-, -, p2, -⟩ := primeAt_facts p ht
      simp only [firstTable, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨u, -, e⟩ := e
      rw [← e, flatMap_len (n := 33) fun _ _ => by simp]; simp; omega
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [b1, a1, List.take_add_one, List.flatMap_append, List.append_assoc, getElem!_pos T _ (by omega), List.getElem?_eq_getElem (by omega)]
      simp
    · rw [bytes_len b1, List.length_append, bytes_length]; omega
    · rw [b2]
      refine residues_congr fun i hi => ?_
      rw [a3, nth_residues l0 _ hi, Finset.sum_range_succ]; ring
  · rintro it it' ⟨s, o⟩ nx ⟨a1, a2, a3⟩
    simp only [garble.first_tables_loop.body, nx, bind_tc_ok]
    have : (5#usize).val = 5 := rfl
    rw [this] at a1 a2 a3
    exact (spec_ok _).2 ⟨_, rfl, by rw [a1, List.take_of_length_le (by omega)], by dsimp only at a2 ⊢; omega, a3⟩

theorem last_table_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g : Usize) (delta sum : Slice U64)
    (keys : Slice (Array U8 32#usize)) (out : alloc.vec.Vec U8) (β : ℕ → ZMod (lastPrime p)) (hd : delta.val.length = lastCount p)
    (hd' : ∀ a ∈ nats delta.val, a < lastPrime p) (hs : nats sum.val = vecMod _ (lastCount p) fun i => -β i)
    (hk : keys.val.length = cells p) (ho : out.val.length < 2 ^ 62) {cover : ℕ → Bytes}
    (hc : cover = fun d => lastCover p (nameOf n) g.val d (vecMod (lastPrime p) (lastCount p) fun i =>
      (d : ZMod (lastPrime p)) * nth _ (nats delta.val) i - β i)) :
    garble.last_table (w, n) g delta sum keys out ⦃ _ k y =>
      bytes y.val = bytes out.val ++ (laterRows p).flatMap (fun d => xorBytes (cover d) (cover (firstOf p (arcOf p d)))) ∧
      asKeys k.val = (List.range (cells p)).map fun i => cover (firstOf p i) ⦄ := by
  obtain ⟨wh, pr, ⟨la', co⟩, ar, ro, ce⟩ := w
  have hb' := big W
  have l1 : IsSmallModulus la' (lastPrime p) := hw.last.1
  have l2 : lastPrime p ≤ 151 := by rcases h.last with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have l0 : 0 < lastPrime p := by have := l1.1; omega
  have har : nats ar.val = _ := hw.arcs
  have hro : ro.val.map (·.map (·.val)) = _ := hw.rows
  have la : ar.val.length = lastPrime p := by rw [← nats_length, har]; simp
  have lr : ro.val.length = lastPrime p := by simpa using congrArg List.length hro
  have first_le : ∀ d < lastPrime p, firstOf p (arcOf p d) ≤ d := fun d hd => by
    by_contra c
    have := List.not_of_lt_findIdx (p := fun x => decide (arcOf p x = arcOf p d)) (xs := List.range (lastPrime p)) (i := d) (by unfold firstOf at c; omega)
    simp at this
  unfold garble.last_table garble.last_table_loop
  refine index_loop _ (fun k (s : Slice U64 × Slice (Array U8 32#usize) × alloc.vec.Vec U8) =>
    (nats s.1.val = vecMod (lastPrime p) (lastCount p) fun i => (k : ZMod (lastPrime p)) * nth _ (nats delta.val) i - β i) ∧
    s.2.1.val.length = cells p ∧ (∀ i < cells p, firstOf p i < k → bytes (s.2.1.val[i]!).val = cover (firstOf p i)) ∧
    s.2.2.val.length ≤ out.val.length + 32 * k ∧ bytes s.2.2.val = bytes out.val ++
      ((List.range k).filter fun d => firstOf p (arcOf p d) ≠ d).flatMap (fun d => xorBytes (cover d) (cover (firstOf p (arcOf p d)))))
    _ _ _ _ (by simp) ⟨by simp [hs], hk, by simp, by simp, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, ks, o⟩ hd1 nx ⟨a1, a2, a3, a4, a5⟩
    have hd1 : d.val < lastPrime p := by simpa [la] using hd1
    dsimp only at a1 a2 a3 a4 a5
    simp only [garble.last_table_loop.body, nx, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with last_spec hw n g d s (word_res a1 l0 (by omega)) as ⟨c, hc1⟩
    have hc1 : bytes c.val = cover d.val := by rw [hc1, a1, hc]
    step as ⟨r, hr⟩
    step as ⟨i, hi⟩
    have ei : i.val = arcOf p d.val := by
      have := nats_get ar.val (i := d.val) (by omega)
      rw [hi, ← this, har]; simp [hd1]
    have il := arcOf_lt h d.val
    have er : r.isNone = decide (firstOf p (arcOf p d.val) = d.val) := by
      have := congrArg (·[d.val]?) hro
      simp only [List.getElem?_map, List.getElem?_eq_getElem (lr ▸ hd1 : d.val < ro.val.length), List.getElem?_range hd1,
        Option.map_some, Option.some.injEq, ← hr] at this
      have m : d.val ∈ laterRows p ↔ firstOf p (arcOf p d.val) ≠ d.val := by simp [laterRows, hd1]
      cases r with
      | none =>
        have : d.val ∉ laterRows p := List.idxOf?_eq_none_iff.1 this.symm
        simpa [m] using this
      | some x =>
        have : d.val ∈ laterRows p := by by_contra c; rw [List.idxOf?_eq_none_iff.2 c] at this; simp at this
        simpa [m] using this
    step as ⟨a, back, ha, hback⟩
    have ha' : ks.val[arcOf p d.val]! = a := by rw [ha, ← ei, getElem!_pos ks.val _ (by omega)]
    have step1 : garble.last_row r.isNone c a o ⦃ _ a' o' => bytes a'.val = cover (firstOf p (arcOf p d.val)) ∧
        o'.val.length ≤ o.val.length + 32 ∧ bytes o'.val = bytes o.val ++
          if firstOf p (arcOf p d.val) ≠ d.val then xorBytes (cover d.val) (cover (firstOf p (arcOf p d.val))) else [] ⦄ := by
      unfold garble.last_row
      rw [er]
      by_cases c0 : firstOf p (arcOf p d.val) = d.val
      · simp [c0, hc1]
      · have k1 := a3 _ il (lt_of_le_of_ne (first_le _ hd1) c0)
        rw [ha'] at k1
        simp only [c0, decide_false, Bool.false_eq_true, if_false]
        step as ⟨s1, bk, hs1, hbk⟩
        step as ⟨s2, hs2⟩
        step as ⟨s3, hs3, hs3'⟩
        step as ⟨s4, hs4⟩
        have l3 : s3.val.length = 32 := by rw [hs3', hs1]; simp
        have e4 : s4.val = s3.val := by rw [hs4, hbk, to_slice_val]; simp [Array.from_slice, l3]
        step as ⟨o', ho'⟩
        refine ⟨k1, by rw [ho', List.length_append, e4, l3], ?_⟩
        rw [ho', bytes_append, e4, hs3, hs1, hs2, to_slice_val, hc1, k1, if_pos c0]
    step with step1 as ⟨c', a', o', b1, b2, b3⟩
    step with wipe_bytes
    have ls : s.val.length = lastCount p := by rw [← nats_length, a1]; simp
    step with addV_spec l1 s delta (by omega) (a1 ▸ residues_lt l0 _) hd' as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_, by simp [hback, a2], fun j hj hj' => ?_, by dsimp only; omega, ?_⟩ <;> dsimp only
    · rw [hs', ls]
      refine residues_congr fun j hj => ?_
      rw [a1, nth_residues l0 _ hj]; push_cast; ring
    · rw [hback, Slice.set_val_eq, set_get _ (by omega)]
      split
      · subst j; rw [b1, ei]
      · rename_i c0
        refine a3 j hj (lt_of_le_of_ne (by omega) fun c1 => c0 ?_)
        rw [ei, ← c1, (firstOf_lt h hj).2]
    · rw [b3, a5, List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
      by_cases c0 : firstOf p (arcOf p d.val) = d.val <;> simp [c0]
  · rintro it it' ⟨s, ks, o⟩ nx ⟨-, a2, a3, -, a5⟩
    simp only [garble.last_table_loop.body, nx, bind_tc_ok]
    simp only [vec_len_val, la] at a3 a5
    refine (spec_ok _).2 ⟨_, rfl, a5, List.ext_getElem (by simpa using a2) fun j h1 h2 => ?_⟩
    have hj : j < cells p := by simpa using h2
    have := a3 j hj (firstOf_lt h hj).1
    dsimp only at this a2
    rw [getElem!_pos _ _ (by omega)] at this
    simpa using this

theorem tables_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g : Usize) (own step : Slice U32)
    (st : mldsa.keccak.Stream) (out : alloc.vec.Vec U8) {seed T} (h1 : 52 ≤ own.val.length) (h2 : 52 ≤ step.val.length)
    (hs : Gives st seed 0) (ho : out.val.length < 2 ^ 61) (e : tables p (nameOf n) g.val (nats own.val) (nats step.val) seed = some T) :
    garble.tables w n g (own, step) st out ⦃ k _ y => bytes y.val = bytes out.val ++ T.1 ∧ asKeys k.val.val = T.2 ⦄ := by
  simp only [tables, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨⟨Δ', j⟩, hΔ, rfl⟩, T', hT, rfl⟩ := e
  obtain ⟨wh, pr, ⟨la, co⟩, ar, ro, ce⟩ := w
  have l1 : IsSmallModulus la (lastPrime p) := hw.last.1
  have lc : co.val = lastCount p := hw.last.2
  have lg : ce.val = cells p := hw.cells
  have fΔ := manyBelowM_facts (by have := l1.1; omega) hΔ
  unfold garble.tables
  dsimp only
  step with zeros_spec as ⟨v0, e0⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with zeros_spec as ⟨v1, e1⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut,
    deref_mk, lift, bind_tc_ok]
  step with drawM_spec l1 st v0.slice hs (by simpa [e0, lc] using hΔ) as ⟨st', d, hd, _⟩
  simp only [deref_mk]
  have ld : d.val.length = lastCount p := by rw [← nats_length, hd, fΔ.1]
  step with first_tables_spec W h hw n g own step d v1.slice out h1 h2 ld (hd ▸ fΔ.2) (by simp [e1, lc, nats_zeros]) ho (hd ▸ hT) as ⟨s, o, a1, a2, a3⟩
  refine spec_bind (zeros_spec _ _ _ (array_clone _)) fun v2 e2 => ?_
  step with last_table_spec W h hw n g d s v2.slice o _ ld (hd ▸ fΔ.2) a3 (by simp [e2, lg]) (by omega) rfl as ⟨_, k, y, b1, b2⟩
  exact ⟨by rw [b1, a1, hd, List.append_assoc], by rw [← hd]; exact b2⟩

end Refine.Frazil.Proof
