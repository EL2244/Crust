import Refine.FrazilRobust.Proof.Rebuild.Verdicts
/-! # Nonces, from memory or through runs of lanes -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.ahead (Ahead)
variable {m : ℕ}

theorem nonce_told_spec (W : Words64) (N : Nonces) (n : Usize) (hm : Degree n.val) (b : Slice U8) : rebuild.nonce_told n b ⦃ r =>
    if b.val.length = 30752 then ∃ x, r = .Ok x ∧ nats x.val.val = nonceTold n.val (bytes b.val) else r = .Err .Malformed ⦄ := by
  have := huge W
  have : n.val ≤ 8 := by rcases hm with e | e | e <;> omega
  unfold rebuild.nonce_told rebuild.nonce_told_loop
  refine spec_bind (list_loop _ (·.val) (fun i => List.replicate (n.val * if i < 5 then 1280 else 1536) 0#u64) (fun _ => True) _ _ rfl ?_ ?_) fun v ⟨hv, _⟩ => ?_
  · intro i it it' x hi e lx
    simp only [rebuild.nonce_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have e1 : (UScalar.cast_fromBool .Usize (decide (i > 4#usize))).val = if i.val < 5 then 0 else 1 := by
      by_cases c : i.val < 5
      · rw [decide_eq_false (by scalar_tac), if_pos c]; simp
      · rw [decide_eq_true (by scalar_tac), if_neg c]; simp
    refine spec_bind (places_spec _ (by rw [e1]; split <;> omega)) fun c hc => ?_
    have hc : c.val = if i.val < 5 then 1280 else 1536 := by rw [hc, e1]; split <;> rfl
    have : n.val * c.val ≤ 8 * 1536 := Nat.mul_le_mul (by omega) (by rw [hc]; split <;> omega)
    step as ⟨l, hl⟩
    refine spec_bind (zeros_spec _ _ rfl l) fun z hz => ?_
    step as ⟨x', hx⟩
    exact ⟨_, _, rfl, hx, by rw [hz, hl, hc]⟩
  · intro it it' x e
    simp [rebuild.nonce_told_loop.body, e]
  have lv : v.val.length = 11 := by simpa using congrArg List.length hv
  refine spec_mono ((N W).2 n b v.deref hm fun x hx => ?_) fun r hr => by simp only [deref_val, lv, and_true, hv] at hr; exact hr
  obtain ⟨-, lt, e⟩ := List.mem_zipIdx hx
  have := congrArg (·[x.2]?) hv
  simp only [deref_val, zero_add, Nat.sub_zero] at lt e
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, show (11#usize : Usize).val = 11 from rfl, List.getElem?_range (lv ▸ lt), Option.map_some,
    Option.some.injEq] at this
  rw [e, this, List.length_replicate]
theorem held_get (A : Ahead) (y : Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option ahead.Nonce)) A.nonces.deref y =
    ok A.nonces.val[y.val]? := by simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get]
theorem described_in_spec (W : Words64) (A : Ahead) (l : Slice Usize) (hA : Recalls m (some A)) (hl : l.val.length ≤ 128) :
    Ahead.described A l ⦃ r => bytes r.val = describedIn A (nats l.val) ⦄ := by
  have := huge W
  unfold Ahead.described Ahead.described_loop
  refine spec_mono (cat_loop (fun (o : alloc.vec.Vec U8) => bytes o.val) _ (fun i => (heldNonce A (nats l.val)[i]!).elim [] (bytes ·.described.val))
    (fun i o => o.val.length ≤ 30752 * i) _ _ (by simp) ?_ ?_) fun r ⟨e, _⟩ => ?_
  · rintro i it it' o hi e - lo
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Ahead.described_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, Ahead.put_described, held_get, heldNonce, nats_at hi]
    rcases e : A.nonces.val[l.val[i.val].val]? with _ | _ | n
    · simp; omega
    · simp; omega
    · have : n.described.val.length ≤ 30752 := by rcases (hA A rfl).2 n (List.mem_of_getElem? e) with c | c <;> simp [c]
      dsimp only
      step with extend_spec o n.described.deref (by simp; omega) as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho], by simp [ho]; omega⟩
  · intro it it' o e
    simp [Ahead.described_loop.body, e]
  · rw [e, describedIn, List.flatMap_def, List.flatMap_def, ← map_range (nats l.val) _ _ fun i hi => by rw [← getElem!_pos _ i hi]]
    simp
theorem knows_spec (A : Option Ahead) (s : items.Source) (y : Usize) (t : Slice U8) :
    rebuild.knows A s.rid y t ⦃ r => r = (recalled A s y.val (bytes t.val)).isSome ⦄ := by
  unfold rebuild.knows recalled
  rcases A with _ | A
  · simp
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq, Option.filter_some, Ahead.describes, held_get]
  split
  · simp only [Option.bind_some, heldNonce]
    rcases A.nonces.val[y.val]? with _ | _ | n
    · simp
    · simp
    · simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index, slice_eq, bytes_inj]
      split <;> simpa
  · simp
theorem recalled_spec {A : Option Ahead} {s y t x} (hA : Recalls m A) (ht : t.length = 30752) (h : recalled A s y.val t = some x) :
    rebuild.recalled A y ⦃ r => ∃ z, r = .Ok z ∧ nats z.val.val = x ∧ x.length = m * 2816 ⦄ := by
  simp only [recalled, Option.bind_eq_some_iff, Option.filter_eq_some_iff, heldNonce, Option.join_eq_some_iff] at h
  obtain ⟨n, ⟨a, ⟨rfl, -⟩, e⟩, h⟩ := h
  split at h <;> cases h
  have l := congrArg List.length ‹bytes _ = _›
  rw [bytes_length, ht] at l
  simp only [rebuild.recalled, Ahead.nonce, held_get, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => ?_
  step as ⟨z, hz⟩
  refine ⟨_, rfl, by rw [hz, ← deref_val n.x.val, hv]; rfl, ?_⟩
  rcases (hA a rfl).2 n (List.mem_of_getElem? e) with c | c
  · simp [c] at l
  · simpa using c.2
theorem subtract_spec (x y : Slice U64) (h : y.val.length = x.val.length) : rebuild.subtract x y ⦃ r => nats r.val = lessWide (nats x.val) (nats y.val) ⦄ := by
  unfold rebuild.subtract rebuild.subtract_loop
  refine spec_mono (SeedEngine.Proof.Gr.each_loop _ (fun j (v : U64) => v.val = ((x.val[j]!).val + 2 ^ 64 - (y.val[j]!).val) % 2 ^ 64) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ?_
  · rintro i it it' z hi e lz same
    have hi : i.val < x.val.length := by simpa using hi
    simp only [rebuild.subtract_loop.body, e, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget z i (by omega), SeedEngine.Proof.Roots.sget y i (by omega),
      lift, same]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    have := (y.val[i.val]!).hBounds
    simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, UScalarTy.numBits] at *; omega
  · intro it it' z e
    simp [rebuild.subtract_loop.body, e]
  · refine List.ext_getElem (by simp [lessWide, l, h]) fun j h1 _ => ?_
    have hj : j < x.val.length := by simpa [l] using h1
    have := p j (by simpa using hj)
    rw [getElem!_pos r.val j (by omega), getElem!_pos x.val j hj, getElem!_pos y.val j (by omega)] at this
    simpa [lessWide, nats] using this
theorem formed_spec (W : Words64) (N : Nonces) (n : Usize) (hm : Degree n.val) (t : Slice U8) (ht : t.val.length = 30752) (d : Slice Data) (a : Usize)
    (ha : a.val + 11 ≤ d.val.length) (hd : ∀ i < 11, (wideIn d.val[a.val + i]!).length = n.val * if i < 5 then 1280 else 1536) :
    rebuild.formed n t d a ⦃ r d' => (∃ x, r = .Ok x ∧ nats x.val.val = nonceFrom n.val (bytes t.val) (((d.val.drop a.val).take 11).map wideIn)) ∧
      d'.val.length = d.val.length ∧ ∀ j, a.val + 11 ≤ j → d'.val[j]! = d.val[j]! ⦄ := by
  have := d.property
  have : 2 ≤ n.val := by rcases hm with e | e | e <;> omega
  unfold rebuild.formed rebuild.formed_loop
  refine spec_bind (index_loop _ (fun i (y : Slice Data × alloc.vec.Vec (alloc.vec.Vec U64)) => y.2.val.map (·.val) = (List.range i).map (fun e => wideIn d.val[a.val + e]!) ∧
    y.1.val.length = d.val.length ∧ ∀ j, a.val + i ≤ j → y.1.val[j]! = d.val[j]!) (fun y => y.2.val.map (·.val) = (List.range 11).map (fun e => wideIn d.val[a.val + e]!) ∧
    y.1.val.length = d.val.length ∧ ∀ j, a.val + 11 ≤ j → y.1.val[j]! = d.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨y, ρ⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 11 := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [rebuild.formed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    have same := h3 j.val hj.ge
    have len := hd _ hi
    rw [getElem!_pos y.val _ (by omega), show d.val[j.val]! = d.val[a.val + i.val]! by rw [hj]] at same
    rw [smut y j (by omega), bind_tc_ok]
    simp only [uncurry_apply_pair, same]
    have lr : ρ.val.length = i.val := by simpa using congrArg List.length h1
    rcases ed : d.val[a.val + i.val]! with _ | x | x | x | x | x | x | x | x | x <;> rw [ed] at len <;> try (simp only [wideIn, List.length_nil] at len; split at len <;> omega)
    simp only [rebuild.take_run, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
    step as ⟨ρ', hρ⟩
    refine ⟨_, rfl, by simp [hρ, h1, List.range_succ, -List.getElem!_eq_getElem?_getD, ed, wideIn], by simpa using h2, fun u hu => ?_⟩
    rw [Slice.set_val_eq, SeedEngine.Proof.Roots.set_other _ (by omega), h3 u (by omega)]
  · rintro it it' ⟨y, ρ⟩ e h
    simp only [rebuild.formed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  rintro ⟨y, ρ⟩ ⟨h1, h⟩
  have lr : ρ.val.length = 11 := by simpa using congrArg List.length h1
  refine spec_bind ((N W).2 n t ρ.deref hm fun x hx => ?_) fun r hr => spec_bind (clear_vec _ (fun v => spec_mono (clear_vec _ (fun _ => by
    simp [zeroize.Zeroize.Blanket.zeroize]) v) fun _ _ => trivial) ρ) fun _ _ => (spec_ok _).2 ⟨?_, h⟩
  · obtain ⟨-, lt, e⟩ := List.mem_zipIdx hx
    have := congrArg (·[x.2]?) h1
    simp only [deref_val, zero_add, Nat.sub_zero] at lt e
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_range (lr ▸ lt), Option.map_some, Option.some.injEq] at this
    rw [e, this, hd _ (lr ▸ lt)]
  · rw [deref_val, if_pos ⟨ht, lr⟩, h1] at hr
    rwa [nonceFrom, show ((d.val.drop a.val).take 11).map wideIn = (List.range 11).map fun e => wideIn d.val[a.val + e]! from
      List.ext_getElem (by simp; omega) fun i h _ => by simp at h; simp [show a.val + i < d.val.length by omega]]
theorem part_spec' (W : Words64) (N : Nonces) (n : Usize) (hm : Degree n.val) (t : Slice U8) (ht : t.val.length = 30752) {A} (hA : Recalls n.val A) (s y)
    (d : Slice Data) (a : Usize) {x} (hx : x = recalled A s y.val (bytes t.val)) (hd : x = none → a.val + 11 ≤ d.val.length ∧
      ∀ i < 11, (wideIn d.val[a.val + i]!).length = n.val * if i < 5 then 1280 else 1536) :
    rebuild.part (n, t) (A, y, x.isSome) d a ⦃ r d' => (∃ z, r = .Ok z ∧ nats z.val.val = lessWide (x.getD (nonceFrom n.val (bytes t.val)
      (((d.val.drop a.val).take 11).map wideIn))) (nonceTold n.val (bytes t.val)) ∧ z.val.val.length = n.val * 2816) ∧ d'.val.length = d.val.length ∧
      ∀ j, a.val + (if x = none then 11 else 0) ≤ j → d'.val[j]! = d.val[j]! ⦄ := by
  obtain ⟨_, e1, h1⟩ := spec_imp_exists (nonce_told_spec W N n hm t)
  rw [if_pos ht] at h1
  obtain ⟨u, rfl, hu⟩ := h1
  have lu : u.val.val.length = n.val * 2816 := by simpa [nonceTold, nonceFrom, Batch.planes_length] using congrArg List.length hu
  simp only [rebuild.part, e1, bind_tc_ok, branch_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  rcases x with _ | x
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine spec_bind (formed_spec W N n hm t ht d a (hd rfl).1 (hd rfl).2) fun ⟨r, d'⟩ ⟨⟨z, e, hz⟩, h⟩ => ?_
    subst e
    have lz : z.val.val.length = n.val * 2816 := by simpa [nonceFrom, Batch.planes_length] using congrArg List.length hz
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact spec_bind (subtract_spec _ _ (by rw [deref_val, lu]; exact lz.symm)) fun r hr => (spec_ok _).2
      ⟨⟨_, rfl, by rw [← hu, Option.getD_none, ← hz, ← deref_val u.val]; exact hr, by simpa [lessWide, lu, show z.val.slice.val.length = _ from lz] using congrArg List.length hr⟩, h⟩
  · simp only [Option.isSome_some, if_true]
    refine spec_bind (recalled_spec hA (by simpa) hx.symm) ?_
    rintro _ ⟨z, rfl, hz, lz⟩
    rw [← hz, nats_length] at lz
    simp only [branch_ok, bind_tc_ok]
    exact spec_bind (subtract_spec _ _ (by rw [deref_val, lu]; exact lz.symm)) fun r hr => (spec_ok _).2
      ⟨⟨_, rfl, by rw [← hu, Option.getD_some, ← hz, ← deref_val u.val]; exact hr, by simpa [lessWide, lu, show z.val.slice.val.length = _ from lz] using congrArg List.length hr⟩,
        rfl, fun _ _ => rfl⟩
theorem text_spec (W : Words64) (b : Slice U8) (i : Usize) {γ : Type} {f : Slice U8 → Result γ} {Q} (hi : 30752 * (i.val + 1) ≤ b.val.length)
    (h : ∀ t : Slice U8, bytes t.val = textAt (bytes b.val) i.val → t.val.length = 30752 → f t ⦃ Q ⦄) : (do
      let i2 ← batch.DESCRIBED
      let i3 ← i2 * i
      let i4 ← i + 1#usize
      let i5 ← batch.DESCRIBED
      let i6 ← i5 * i4
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨i3, i6⟩
      f s) ⦃ Q ⦄ := by
  have := b.property
  step with described_spec as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step with described_spec as ⟨c', hc'⟩
  step as ⟨g, hg⟩
  rw [hc] at hd
  rw [hc', he] at hg
  refine spec_bind (part_spec b d g (by omega) (by omega)) fun t ht => h t ?_ (by rw [ht, List.length_take, List.length_drop]; omega)
  rw [ht, bytes_take, bytes_drop, textAt, hd, show g.val - 30752 * i.val = 30752 by omega]

variable [X : Ext] {k : Keys}
theorem nonces_spec (W : Words64) (G : Programs) (N : Nonces) {sh} (H : Holds sh k) (s) (l : Slice Usize) (b : Slice U8) (A) (hs : IsSource sh.group s)
    (hl : l.val.length ≤ 128) (hy : ∀ y ∈ l.val, y.val < s.order.attempts.val) (hA : Recalls (degreeOf k.terms) A) :
    Runs (fun r y => r.val.map (nats ·.val.val) = y ∧ r.val.length = l.val.length ∧ ∀ z ∈ r.val, z.val.val.length = degreeOf k.terms * 2816)
      (rebuild.nonces (sh, k) s (l, b) A) (nonceParts sh k s (nats l.val) (bytes b.val) A) := by
  have := huge W
  have z := source_sizes H.share.group.row hs
  simp only [runs_iff, rebuild.nonces, nonceParts, frazil.key.Share.impl.group, bind_tc_ok]
  refine .call (fun ⟨L, P⟩ e => ?_) fun a e => by simp [e]
  have sh' := (G W _ k.terms s H.share.group.row hs).2.2.1 L P e
  simp only [e, branch_ok, bind_tc_ok, uncurry_apply_pair, lift]
  refine .step (SeedEngine.Proof.small_spec _ H.keys.1.seeded.valid) fun E ⟨hm, he, _⟩ => .step described_spec fun c hc =>
    .step (Usize.mul_spec (x := c) (y := l.len) (by scalar_tac)) fun n hn => ?_
  rw [← he] at hm hA ⊢
  refine .test (fun lb => ?_) fun lb => by rw [if_pos (by simp at lb; scalar_tac)]; simp
  simp only [bytes_length, nats_length] at lb
  rw [if_neg (by scalar_tac)]
  generalize hk : (nats l.val).mapIdx (fun i y => recalled A s y (textAt (bytes b.val) i)) = known
  have lk : known.length = l.val.length := by simp [← hk]
  have ek (i) (h : i < l.val.length) : known[i] = recalled A s l.val[i].val (textAt (bytes b.val) i) := by simp [← hk, nats]
  have room (i) (h : i < l.val.length) : 30752 * (i + 1) ≤ b.val.length := by omega
  unfold rebuild.nonces_loop0
  refine .step (index_loop _ (fun i (y : alloc.vec.Vec (Wire × Usize × Usize) × alloc.vec.Vec Bool) => y.2.val = (known.take i).map (·.isSome) ∧
    y.1.val.length = 11 * (known.take i).count none ∧ y.1.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) =
      ((((nats l.val).zip known).take i).filter (·.2 = none)).flatMap fun x => drawnFor s L x.1) (fun y => y.1 = s ∧ y.2.2.val = known.map (·.isSome) ∧
      y.2.1.val.length = 11 * known.count none ∧ y.2.1.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) =
      (((nats l.val).zip known).filter (·.2 = none)).flatMap fun x => drawnFor s L x.1) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨r, v⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < l.val.length := by simpa using hi
    have := List.count_le_length (a := none) (l := known.take i.val)
    dsimp only at h1 h2 h3
    have lv : v.val.length = i.val := by simp [h1]; omega
    simp only [rebuild.nonces_loop0.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, List.take_succ_eq_append_getElem (lk ▸ hi),
      List.take_succ_eq_append_getElem (l := (nats l.val).zip known) (i := i.val) (by simp; omega), List.getElem_zip, List.count_append, List.filter_append, List.map_append,
      List.flatMap_append, ← h1, ← h3, List.length_take] at this ⊢
    refine text_spec W b i (room _ hi) fun t ht _ => spec_bind (knows_spec A s _ t) fun u hu => ?_
    rw [ht, ← ek _ hi] at hu
    step as ⟨v', hv⟩
    rw [vat v' i (by simp [hv, lv]), bind_tc_ok, show v'.val[i.val]'(by simp [hv, lv]) = u by simp [hv, lv], hu]
    cases ex : known[i.val]'(lk ▸ hi)
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      refine spec_bind (reads_spec W sh' _ z.1 (hy _ (List.getElem_mem hi)) z.2.2.2.1) fun w hw => ?_
      have lt : slotOf s l.val[i.val].val < L.nonces.val.length := sh'.slots.1 ▸ slot_lt z.1 (hy _ (List.getElem_mem hi))
      have lw : w.val.length = 11 := by
        simpa [drawnFor, List.range_succ, (sh'.nonces _ lt 0 (by simp)).1, (sh'.nonces _ lt 1 (by simp)).1] using congrArg List.length hw
      refine spec_bind (extend_spec' _ (fun _ => rfl) r w.deref (by simp; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, by simp [hv, hu, ex], ?_, ?_⟩
      · simp [hr, h2, lw]; omega
      · simp [hr, hw, nats]
    · exact (spec_ok _).2 ⟨_, rfl, by simp [hv, hu, ex], by simp [h2], by simp⟩
  · rintro it it' ⟨r, v⟩ e h
    simp only [rebuild.nonces_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [lk]), List.take_of_length_le (by simp [lk])] at h
    exact ⟨_, rfl, rfl, h⟩
  rintro ⟨s', r, v⟩ ⟨e', hv, lr, hr⟩
  dsimp only at e' hv lr hr
  subst s'
  refine runs_tracks _ P r hr ((spec_ok _).2 rfl) fun d ld => .demand fun c => .pure ?_
  rw [← hr, List.length_map, lr] at ld
  unfold rebuild.nonces_loop1
  let F (i : ℕ) (x : Option (List ℕ)) := lessWide (x.getD (nonceFrom E.m.val (textAt (bytes b.val) i)
    (((d.val.drop (11 * (known.take i).count none)).take 11).map wideIn))) (nonceTold E.m.val (textAt (bytes b.val) i))
  refine spec_bind (index_loop _ (fun i (y : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U64)) × alloc.vec.Vec Data × Usize × Option Abort) =>
    y.2.2.2 = none ∧ y.2.2.1.val = 11 * (known.take i).count none ∧ y.2.1.val.length = d.val.length ∧ (∀ j, y.2.2.1.val ≤ j → y.2.1.val[j]! = d.val[j]!) ∧
    y.1.val.map (nats ·.val.val) = (known.take i).mapIdx F ∧ ∀ z ∈ y.1.val, z.val.val.length = E.m.val * 2816)
    (fun y => y.2 = none ∧ y.1.val.map (nats ·.val.val) = known.mapIdx F ∧ ∀ z ∈ y.1.val, z.val.val.length = E.m.val * 2816) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨o, y, a, _⟩ hi en ⟨rfl, h1, h2, h3, h4, h5⟩
    have hi : i.val < l.val.length := by simpa using hi
    have hv' : i.val < v.val.length := by simp [hv, lk, hi]
    have lo : o.val.length = i.val := by simpa [lk, hi.le] using congrArg List.length h4
    have up := (List.take_sublist (i.val + 1) known).count_le none
    have := List.count_le_length (a := none) (l := known)
    dsimp only at h1 h2 h3 h4
    simp only [rebuild.nonces_loop1.body, en, bind_tc_ok, uncurry_apply_pair, sat l i hi, core.option.Option.is_none, Option.isNone_none, if_true, vix,
      vat v i hv', lift, alloc.vec.Vec.deref_mut, List.take_succ_eq_append_getElem (lk ▸ hi), List.count_append, List.mapIdx_append, ← h4,
      show v.val[i.val] = (known[i.val]'(lk ▸ hi)).isSome by simp [hv]] at up ⊢
    refine text_spec W b i (room _ hi) fun t ht lt => spec_bind (part_spec' W N E.m hm t lt hA s _ y.slice a (by rw [ht, ek _ hi]) fun ex => ?_) ?_
    · rw [ex, List.count_singleton_self] at up
      refine ⟨show _ ≤ y.val.length by omega, fun u hu => ?_⟩
      have lt : a.val + u < d.val.length := by omega
      rw [show y.slice.val[a.val + u]! = _ from h3 _ (by omega), getElem!_pos d.val _ lt, c (_, a.val + u) (List.mem_zipIdx_iff_getElem?.2 (by simp [lt])),
        show (a.val + u) % 11 = u by omega]
    rintro ⟨_, y'⟩ ⟨⟨x, rfl, hx, lx⟩, ly, hy'⟩
    simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]
    have e1 : (UScalar.cast_fromBool .Usize (decide ¬ (known[i.val]'(lk ▸ hi)).isSome = true)).val = [known[i.val]'(lk ▸ hi)].count none := by
      cases known[i.val]'(lk ▸ hi) <;> simp
    step as ⟨o', ho⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    rw [e1] at hp
    refine ⟨_, rfl, rfl, by dsimp only; omega, ly.trans h2, fun j hj => (hy' j ?_).trans (h3 j (by dsimp only at hj; omega)), ?_,
      fun u hu => (List.mem_append.1 (ho ▸ hu)).elim (h5 u) fun c => List.mem_singleton.1 c ▸ lx⟩
    · cases ex : known[i.val]'(lk ▸ hi) <;> simp [ex] at hp hj ⊢ <;> omega
    · have same : (y.slice.val.drop a.val).take 11 = (d.val.drop a.val).take 11 := congrArg _ (List.ext_getElem (by simp; exact congrArg (· - _) h2) fun j p q => by
        have := h3 (a.val + j) (by omega)
        simp only [List.length_drop] at p q
        rw [getElem!_pos y.val _ (show _ < y.slice.val.length by omega), getElem!_pos d.val _ (by omega)] at this
        rw [List.getElem_drop, List.getElem_drop]; exact this)
      rw [same] at hx
      simp [ho, hx, ht, h1, lk, hi.le, F]
  · rintro it it' ⟨o, y, a, _⟩ en ⟨rfl, -, -, -, h⟩
    simp only [rebuild.nonces_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [lk])] at h⟩
  · rintro ⟨o, _⟩ ⟨rfl, h⟩
    exact (spec_ok _).2 ⟨h.1, by simpa [lk] using congrArg List.length h.1, h.2⟩
theorem reruns (G : Programs) (N : Nonces) : Reruns := fun _ S _ _ H =>
  have hm := (spec_imp_exists (SeedEngine.Proof.small_spec _ H.keys.1.seeded.valid)).elim fun _ h => h.2.1
  ⟨fun s kits cells hs _ a b c => Tracks.mono (verdicts_spec S.words G H s kits cells hs a b c) (matches_mono fun _ _ h => h.1),
    fun n b e => e ▸ nonce_told_spec S.words N n (e ▸ hm) b,
    described_in_spec S.words,
    fun s l b A a c d e => Tracks.mono (nonces_spec S.words G N H s l b A a c d e) (matches_mono fun _ _ h => h.1)⟩

end Refine.FrazilRobust.Proof.Parts
