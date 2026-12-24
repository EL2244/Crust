import Refine.Frazil.Proof.Sources.Finish
import Refine.Frazil.Proof.Sources.Primes
import Refine.SeedEngine.Proof.Pieces
/-! # The pass over the seeds -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

theorem zeros {ty} {z : UScalar ty} (hz : z.val = 0) (n i : ℕ) : ((List.replicate n z)[i]!).val = 0 := by
  by_cases h : i < n
  · simp [h, hz]
  · simp [h]
/-- The runs of all values. -/
def runsFor (a b : List Want) : List (ℕ × ℕ) := a.map (fun w => (w.block.val, 2)) ++ b.map fun w => (w.block.val, 3)
/-- Runs that end under block 2^56 and give the bytes of the runs l. -/
structure Joins (v l : List (ℕ × ℕ)) : Prop where
  ends : ∀ r ∈ v, r.1 + r.2 < 2 ^ 56
  few : v.length ≤ l.length
  blocks : blocksIn v = blocksIn l
  same : ∀ t, runBytes t v = runBytes t l
theorem Joins.push {v l} (h : Joins v l) {f c : ℕ} (hf : f + c < 2 ^ 56) : Joins (v ++ [(f, c)]) (l ++ [(f, c)]) := by
  refine ⟨fun r hr => ?_, by simpa using h.few, by simpa [blocksIn] using h.blocks, fun t => ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact h.ends r hr
    · rw [List.mem_singleton.1 hr]; exact hf
  · have := h.same t
    simp only [runBytes, List.flatMap_append] at this ⊢
    rw [this]
theorem Joins.grow {v l} {a b c : ℕ} (h : Joins (v ++ [(a, b)]) l) (hf : a + b + c < 2 ^ 56) :
    Joins (v ++ [(a, b + c)]) (l ++ [(a + b, c)]) := by
  refine ⟨fun r hr => ?_, ?_, ?_, fun t => ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact h.ends r (List.mem_append_left _ hr)
    · rw [List.mem_singleton.1 hr]; dsimp only; omega
  · have := h.few
    simp only [List.length_append, List.length_singleton] at this ⊢; omega
  · have := h.blocks
    simp only [blocksIn, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢; omega
  · have := h.same t
    simp only [runBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this ⊢
    rw [← this, Nat.mul_add 16 b c, read_add, Nat.mul_add 16 a b, List.append_assoc]
theorem join_spec (W : Words64) (v : alloc.vec.Vec (Usize × Usize)) {l} (h : Joins (runsOf v.val) l) (hl : l.length < 2 ^ 41) (f c : Usize)
    (hf : f.val + c.val < 2 ^ 56) : sources.join v f c ⦃ r => Joins (runsOf r.val) (l ++ [(f.val, c.val)]) ⦄ := by
  have := usize_max W
  have lv : v.val.length ≤ l.length := by simpa [runsOf] using h.few
  have push : alloc.vec.Vec.push v (f, c) ⦃ r => Joins (runsOf r.val) (l ++ [(f.val, c.val)]) ⦄ := by
    step as ⟨r, hr⟩
    rw [hr]; simpa [runsOf] using h.push hf
  unfold sources.join
  dsimp only
  split
  · have pos : 0 < v.val.length := by scalar_tac
    obtain ⟨u, ⟨a, b⟩, e⟩ : ∃ u x, v.val = u ++ [x] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos pos)).symm⟩
    have lu : v.val.length = u.length + 1 := by simp [e]
    have h' : Joins (runsOf u ++ [(a.val, b.val)]) l := by simpa [e, runsOf] using h
    have ab : a.val + b.val < 2 ^ 56 := h'.ends (a.val, b.val) (by simp)
    obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.sub_spec (x := v.len) (y := 1#usize) (by scalar_tac))
    have hi : i.val = u.length := by scalar_tac
    have li : i.val < v.val.length := by omega
    have at' : v.val[i.val]! = (a, b) := by simp [e, hi]
    simp only [ei, Roots.vget v i li, Roots.vmut v i li, at', bind_tc_ok, uncurry_apply_pair]
    step as ⟨s, hs⟩
    split
    · have fs : f.val = a.val + b.val := by scalar_tac
      step as ⟨n, hn⟩
      have : (v.set i (a, n)).val = u ++ [(a, n)] := by rw [alloc.vec.Vec.set_val_eq, e, hi]; simp
      rw [this, fs]
      simpa [runsOf, hn] using h'.grow (c := c.val) (by omega)
    · exact push
  · exact push
theorem runs_spec (W : Words64) (a b : Slice Want) (ha : Placed a.val) (hb : Placed b.val) :
    sources.runs a b ⦃ r => Joins (runsOf r.val) (runsFor a.val b.val) ⦄ := by
  have := usize_max W
  have la := ha.1
  have lb := hb.1
  unfold sources.runs sources.runs_loop0 sources.runs_loop1
  dsimp only
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec (Usize × Usize)) => Joins (runsOf v.val) (runsFor (a.val.take j) []))
    (fun v => Joins (runsOf v.val) (runsFor a.val [])) _ _ _ (by simp) ⟨by simp [runsOf], by simp [runsOf], by simp [runsOf, runsFor], by simp [runsOf, runsFor]⟩
    ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e q
    have hi : i.val < a.val.length := by simpa using hi
    simp only [sources.runs_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    have := ha.2 w (hw ▸ List.getElem_mem _)
    refine spec_bind (join_spec W v q (by simp [runsFor]; omega) w.block 2#usize (by scalar_tac)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hw]; simpa [runsFor] using hv'
  · intro it it' v e q
    simp only [sources.runs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩
  refine index_loop _ (fun j (u : alloc.vec.Vec (Usize × Usize)) => Joins (runsOf u.val) (runsFor a.val (b.val.take j))) _ _ _ _ (by simp)
    (by simpa using hv) ?_ ?_
  · intro i it it' v hi e q
    have hi : i.val < b.val.length := by simpa using hi
    simp only [sources.runs_loop1.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    have := hb.2 w (hw ▸ List.getElem_mem _)
    refine spec_bind (join_spec W v q (by simp [runsFor]; omega) w.block 3#usize (by scalar_tac)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hw]; simpa [runsFor] using hv'
  · intro it it' v e q
    simp only [sources.runs_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩
theorem blocks_for (a b : List Want) : blocksIn (runsFor a b) = 2 * a.length + 3 * b.length := by
  simp [blocksIn, runsFor, Function.comp_def, Nat.mul_comm]
theorem short_for {a b : List Want} (ha : Placed a) (hb : Placed b) {v} (h : Joins v (runsFor a b)) : Short v :=
  ⟨h.ends, by have := ha.1; have := hb.1; rw [h.blocks, blocks_for]; omega⟩
theorem runs_length (t : Tape) (n : ℕ) (l : List Want) : (runBytes t (l.map fun w => (w.block.val, n))).length = 16 * n * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [runBytes, List.map_cons, List.flatMap_cons, List.length_append, read_length, List.length_cons] at ih ⊢; rw [ih]; ring
theorem runs_part (t : Tape) (n : ℕ) (l : List Want) (rest : Common.Bytes) {i o : ℕ} (hi : i < l.length) (ho : o + 8 ≤ 16 * n) :
    ((runBytes t (l.map fun w => (w.block.val, n)) ++ rest).drop (16 * n * i + o)).take 8 = read t (16 * (l[i]!).block.val + o) 8 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    simp only [runBytes, List.map_cons, List.flatMap_cons, List.append_assoc] at ih ⊢
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.drop_append_of_le_length (by rw [read_length]; omega),
        List.take_append_of_le_length (by simp; omega), read_slice _ _ _ _ _ ho]; rfl
    | succ i =>
      rw [show 16 * n * (i + 1) + o = (read t (16 * x.block.val) (16 * n)).length + (16 * n * i + o) by rw [read_length]; ring,
        List.drop_length_add_append, ih (by simpa using hi)]; rfl
/-- The chunks of eight bytes that fill gives. -/
theorem chunks_for (t : Tape) (a b : List Want) (s : Slice U8) (hs : bytes s.val = runBytes t (runsFor a b)) :
    ∃ (c : Slice (Array U8 8#usize)) (r : Slice U8), core.slice.Slice.as_chunks 8#usize s = ok (c, r) ∧ c.val.length = 4 * a.length + 6 * b.length ∧
      (∀ j < 4 * a.length, bytes (c.val[j]!).val = read t (16 * (a[j / 4]!).block.val + 8 * (j % 4)) 8) ∧
      ∀ i < b.length, ∀ u < 6, bytes (c.val[4 * a.length + (6 * i + u)]!).val = read t (16 * (b[i]!).block.val + 8 * u) 8 := by
  obtain ⟨c, r, e, hc⟩ := as_chunks_spec 8#usize (by simp) s
  have sp : runBytes t (runsFor a b) = runBytes t (a.map fun w => (w.block.val, 2)) ++ runBytes t (b.map fun w => (w.block.val, 3)) := by
    simp [runBytes, runsFor]
  have ls : s.val.length = 32 * a.length + 48 * b.length := by
    rw [← bytes_length, hs, sp, List.length_append, runs_length, runs_length]
  have lc : c.val.length = 4 * a.length + 6 * b.length := by
    have := congrArg List.length hc
    simp only [List.length_map, List.length_range, ls, UScalar.ofNatCore_val_eq] at this; omega
  have at' : ∀ j < c.val.length, bytes (c.val[j]!).val = ((runBytes t (runsFor a b)).drop (8 * j)).take 8 := fun j hj => by
    have := congrArg (·[j]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, ls, UScalar.ofNatCore_val_eq] at this
    rw [List.getElem?_range (by omega), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos c.val j hj, this, bytes_take, bytes_drop, hs]
  refine ⟨c, r, e, lc, fun j hj => ?_, fun i hi u hu => ?_⟩
  · rw [at' j (by omega), sp, show 8 * j = 16 * 2 * (j / 4) + 8 * (j % 4) by omega, runs_part _ _ _ _ (by omega) (by omega)]
  · rw [at' (4 * a.length + (6 * i + u)) (by omega), sp, show 8 * (4 * a.length + (6 * i + u)) =
      (runBytes t (a.map fun w => (w.block.val, 2))).length + (16 * 3 * i + 8 * u) by rw [runs_length]; omega, List.drop_length_add_append]
    simpa using runs_part t 3 b [] hi (o := 8 * u) (by omega)

theorem rows_new_spec (W : Words64) {σ : Source} (hk : Seeded σ.keys) (w : Slice Want) (hw : w.val.length < 2 ^ 40) :
    sources.Rows.new σ.keys w ⦃ x => Fixed σ.keys w.val x ∧ Summed σ w.val 0 x ⦄ := by
  have := usize_max W
  have m8 := (degree_of hk.valid).1.bounds
  have s16 : σ.keys.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  unfold sources.Rows.new sources.Rows.new_loop
  dsimp only
  step as ⟨row, hrow⟩
  step with small_spec σ.keys.terms hk.valid as ⟨e, he⟩
  have em := he.2.1
  step as ⟨hv, hh⟩
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec sources.OverE) => v.val.length = j ∧ ∀ s (h : s < v.val.length), WeighsE σ.keys s v.val[s])
    (fun v => v.val.length = σ.keys.terms.slots.val ∧ ∀ s (h : s < v.val.length), WeighsE σ.keys s v.val[s]) _ _ _ (by simp)
    ⟨by simp, by simp⟩ ?_ ?_) fun small hsm => ?_
  · rintro s it it' v hs ee ⟨l, q⟩
    simp only [sources.Rows.new_loop.body, ee, bind_tc_ok]
    refine spec_bind (overE_spec hk s hs) fun o ho => ?_
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], fun t ht => ?_⟩
    simp only [hv', List.getElem_append]
    split
    · exact q t ‹_›
    · have : t = s.val := by simp [hv'] at ht; omega
      subst this; simpa using ho
  · rintro it it' v ee h
    simp only [sources.Rows.new_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  have h2 : hv.val = (degreeOf σ.keys.terms + 3) / 4 := by rw [hh, em]; rfl
  step as ⟨weights, hwt⟩
  step as ⟨i2, e2⟩
  have : i2.val * row.val ≤ 32 * row.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i3, e3⟩
  step as ⟨zs, hz⟩
  step as ⟨sums, hsums⟩
  refine spec_bind (groups_spec w (.inr ⟨W, hw⟩)) fun g ⟨g1, g2⟩ => (spec_ok _).2 ⟨⟨g1, g2, hsm, by simp [hwt, hsm.1], h2, by simpa using hrow,
    by simp [hsums, hz, e3, e2]⟩, fun r _ j _ => ?_⟩
  simp only [cell, hsums, hz]
  rw [zeros rfl]; simp

theorem totals_zero (σ : Source) (b : List Want) {t : List U128} (h : t = List.replicate (12 * b.length) 0#u128) : Totals σ b 0 1 t := by
  subst h
  refine ⟨List.length_replicate, fun y hy => by rw [List.eq_of_mem_replicate hy]; decide, fun i _ c _ => ?_⟩
  rw [zeros rfl, zeros rfl, Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Finset.sum_empty]
  exact ⟨Nat.cast_zero, Nat.cast_zero⟩

variable [X : Ext]
theorem gather_spec {σ : Source} (R : Real X σ.aes) (hk : Seeded σ.keys) (rid : Array U8 64#usize) (hn : σ.title = digest "frazil/pieces" (bytes rid.val))
    (a b : Slice Want) (ha : Placed a.val) (hb : Placed b.val) (hs : ∀ w ∈ a.val, w.slot.val < σ.keys.terms.slots.val) (x : sources.Rows)
    (hx : Fixed σ.keys a.val x) (h0 : Summed σ a.val 0 x) (t : Slice U128) (ht : Totals σ b.val 0 1 t.val) (without : U64) :
    sources.gather σ.keys rid (a, b) x t without ⦃ y u => Fixed σ.keys a.val y ∧ Summed σ a.val σ.keys.sets.val.length y ∧
      ∃ n, Totals σ b.val σ.keys.sets.val.length n u.val ⦄ := by
  have W := R.words
  have := usize_max W
  have hbits : System.Platform.numBits = 64 := W
  have la := ha.1
  have lb := hb.1
  obtain ⟨count, each⟩ := sets_facts hk
  unfold sources.gather sources.gather_loop
  simp only [uncurry_apply_pair]
  step with name_spec rid as ⟨nm, hnm⟩
  refine spec_bind (pieces_new_on W hk.seeds.1 hk.seeds.2 nm) fun p hp => ?_
  rw [hnm, ← hn] at hp
  refine spec_bind (overP_spec hk) fun o ho => ?_
  step as ⟨n6, e6⟩
  step as ⟨v, hv⟩
  step as ⟨words, hwords⟩
  refine spec_bind (runs_spec W a b ha hb) fun runs hruns => ?_
  refine spec_bind (pieces_fix_spec W hp runs.deref (by rw [deref_val]; exact short_for ha hb hruns)) fun p1 ⟨hp1, hf⟩ => ?_
  rw [deref_val] at hf
  refine spec_bind (pieces_sets_spec hp1) fun s1 hs1 => ?_
  have span : sources.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
    unfold sources.SPAN sources.MOST
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; simp only [UScalarTy.numBits, hbits]; omega), Nat.one_mul]
  have ht' : Totals σ b.val 0 (0 % 2 ^ 14 + 1) t.val := by rw [Nat.zero_mod]; exact ht
  refine index_loop _ (fun j (s : sources.Rows × Slice U128 × seed_engine.pieces.Pieces × zeroize.Zeroizing (alloc.vec.Vec U64)) =>
    Fixed σ.keys a.val s.1 ∧ Summed σ a.val j s.1 ∧ Totals σ b.val j (j % 2 ^ 14 + 1) s.2.1.val ∧ Opens s.2.2.1 σ.keys σ.title ∧
      Fixes s.2.2.1 (runsOf runs.val) ∧ s.2.2.2.val.val.length = 6 * b.val.length) _ _ _ _ (by simp)
    ⟨hx, h0, ht', hp1, hf, by simp [hwords, hv, e6]⟩ ?_ ?_
  · rintro i it it' ⟨y, u, q, z⟩ hi e ⟨hy, sy, hu, hq, fq, lz⟩
    have hi : i.val < σ.keys.sets.val.length := by simpa [hs1] using hi
    dsimp only at hy sy hu hq fq lz
    simp only [sources.gather_loop.body, e, bind_tc_ok]
    refine spec_bind (pieces_sets_spec hq) fun s hs' => ?_
    refine spec_bind (Slice.index_usize_spec s i (by rw [Slice.length, hs']; exact hi)) fun U hU => ?_
    have hU : U = σ.keys.sets.val[i.val]! := by rw [hU, ← getElem!_pos, hs']
    have eU : U.val = σ.set i.val := by rw [hU, Source.set, Gr.nats_at]
    refine spec_bind (show rule.SIGNED_FORM ⦃ _ => True ⦄ by unfold rule.SIGNED_FORM; step*) fun _ _ => ?_
    simp only [rule.holds, bind_tc_ok, if_true]
    refine spec_bind (form_spec σ i U hk hi eU) fun V eV => ?_
    have lV : V.val < 2 ^ σ.keys.terms.n.val := eV ▸ signed_lt hk hi
    refine spec_bind (pieces_fill_spec W R.cipher hq i hi fq) fun q1 ⟨hq1, fq1, filled⟩ => ?_
    refine spec_bind filled fun bs hbs => ?_
    obtain ⟨all, rest, ec, lc, c1, c2⟩ := chunks_for _ _ _ bs (hbs.trans (hruns.same _))
    rw [ec]
    simp only [bind_tc_ok, uncurry_apply_pair, lend, lendZ]
    refine spec_bind (add_spec W hk a la hs y hy U V lV all (by omega) without) fun y1 ⟨hy1, sy1⟩ => ?_
    step as ⟨i1, e1⟩
    have e1 : i1.val = 4 * a.val.length := by simpa using e1
    step as ⟨s2, hs2, ls2⟩
    have ls2 : s2.val.length = all.val.length - i1.val := ls2
    refine spec_bind (strings_spec R hk hq1 i hi b hb s2 z.val.slice lz (by change z.val.val.length ≤ _; omega) fun j hj c hc => by
      rw [hs2, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD, e1]; exact c2 j hj c hc)
      fun s4 ⟨l4, h4⟩ => ?_
    refine spec_bind (ho V lV) fun wt' hwt => ?_
    step as ⟨v2, hv2⟩
    have mod : i.val % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
    refine spec_bind (add_p_spec W b hb (by omega) U eU wt' (eV ▸ hwt) v2.deref (by rw [deref_val, hv2]; exact l4)
      (by rw [deref_val, hv2]; exact h4) u hu without) fun u1 hu1 => ?_
    step as ⟨i3, e3⟩
    refine spec_bind span fun sp esp => ?_
    have sum1 : Summed σ a.val (i.val + 1) y1 := fun r hr j hj => by
      rw [sy1 r hr j hj, sy r hr j hj, Finset.sum_range_succ, eU, eV, chunk, c1 j hj]; rfl
    step as ⟨c, hc⟩
    split
    · refine spec_bind (fold_spec u1 hu1) fun u2 hu2 => (spec_ok _).2 ⟨_, rfl, hy1, sum1, ?_, hq1, fq1, l4⟩
      have : (i.val + 1) % 2 ^ 14 = 0 := by simp_all
      rwa [this]
    · refine (spec_ok _).2 ⟨_, rfl, hy1, sum1, ?_, hq1, fq1, l4⟩
      have : (i.val + 1) % 2 ^ 14 ≠ 0 := by simp_all
      rwa [show (i.val + 1) % 2 ^ 14 = i.val % 2 ^ 14 + 1 by omega]
  · rintro it it' ⟨y, u, q, z⟩ e ⟨hy, sy, hu, -⟩
    simp only [sources.gather_loop.body, e, bind_tc_ok]
    rw [Slice.len_val, Slice.length, hs1] at sy hu
    exact (spec_ok _).2 ⟨_, rfl, hy, sy, _, hu⟩

theorem expand_under_spec {aes} (R : Real X aes) {k} (hk : Seeded k) (rid : Array U8 64#usize) (a b : Slice Want) (ha : Placed a.val) (hb : Placed b.val)
    (hs : ∀ w ∈ a.val, w.slot.val < k.terms.slots.val) (without : U64) :
    sources.expand_under k rid a b without ⦃ (ofBatch aes k (bytes rid.val)).Gave a.val b.val ⦄ := by
  have W := R.words
  have := usize_max W
  have la := ha.1
  have lb := hb.1
  let σ := ofBatch aes k (bytes rid.val)
  unfold sources.expand_under
  refine spec_bind (rows_new_spec W (σ := σ) hk a la) fun x ⟨hx, h0⟩ => ?_
  dsimp only
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  step as ⟨tz, htz⟩
  simp only [bind_tc_ok, uncurry_apply_pair, lend, lendZ]
  have zero : tz.val.val = List.replicate (12 * b.val.length) 0#u128 := by rw [htz, hv, hn]; rfl
  refine spec_bind (gather_spec (σ := σ) R hk rid rfl a b ha hb hs x hx h0 tz.val.slice (totals_zero σ b.val zero) without) ?_
  rintro ⟨y, u⟩ ⟨hy, sy, m, hu⟩
  simp only [uncurry_apply_pair]
  step with small_spec k.terms hk.valid as ⟨e, he⟩
  step as ⟨o, ho⟩
  step with powers_spec e he as ⟨z, hz⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun p1 h1 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun p2 h2 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun p3 h3 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun p4 h4 => ?_
  refine spec_bind (points_spec W (σ := σ) hk a la hs y hy sy e he z hz p1 p2 (by simp [h1]) (by simp [h2])) ?_
  rintro ⟨k1, k2⟩ ⟨r1, r2⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (sixes_spec W (σ := σ) b hb ⟨⟨u⟩⟩ hu p3 p4 (by simp [h3]) (by simp [h4])) ?_
  rintro ⟨k3, k4⟩ ⟨r3, r4⟩
  exact (spec_ok _).2 ⟨r1, r2, r3, r4⟩
theorem expand_spec {aes} (R : Real X aes) {k} (hk : Seeded k) (rid : Array U8 64#usize) (a b : Slice Want) (ha : Placed a.val) (hb : Placed b.val)
    (hs : ∀ w ∈ a.val, w.slot.val < k.terms.slots.val) : sources.expand k rid a b ⦃ (ofBatch aes k (bytes rid.val)).Gave a.val b.val ⦄ :=
  expand_under_spec R hk rid a b ha hb hs _

end Refine.Frazil.Sources
