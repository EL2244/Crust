import Refine.SeedEngine.Proof.Rings.OpenAdd
/-! # The coordinator: replies from bundles modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Codes Classical
open Common (Bytes)
variable {P : Plan} {r m n κ count : ℕ}

/-- The reply to a place from one bundle, where A s lanes of slot s are taken and f s gives the lanes. -/
def replyOf (t : Step) (n : ℕ) (A : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : Bytes := t.packed.elim [] fun s =>
  if bitsIn t.ring = n then pack n ((List.range' (A s.val) t.count.val).map (f s.val)) else []
theorem replyOf_length (t : Step) (A f) (hn : n ≤ 41) (hc : t.count.val < cap) : (replyOf t n A f).length ≤ 2 ^ 38 := by
  have := Nat.mul_le_mul hc.le hn
  rw [cap_eq] at this
  unfold replyOf
  cases t.packed with
  | none => simp
  | some s =>
    simp only [Option.elim_some]
    split
    · rw [pack_length, List.length_map, List.length_range']; omega
    · simp
/-- A run of the words of a slot, as coordinates of its points. -/
theorem run_coords (hm : Degree m) (hn : 1 ≤ n) {l : List U64} {y : ℕ → GR m n} (hl : l.length = m * count)
    (hy : ∀ i < count, laneG m n count l i = y i) {a c : ℕ} (h : a + c ≤ m * count) :
    (nats (l.slice a (a + c))).map (· % 2 ^ n) = (List.range' a c).map fun lane => (coordsG m n (y (lane % count)))[lane / count]! := by
  refine List.ext_getElem (by simp [List.slice]; omega) fun i h1 h2 => ?_
  have hi : i < c := by simpa using h2
  have pos : 0 < count := Nat.pos_of_ne_zero fun z => by rw [z] at h; omega
  rw [List.getElem_map, List.getElem_map, List.getElem_range', one_mul, ← hy _ (Nat.mod_lt _ pos),
    coords_lane hm hn _ _ _ ((Nat.div_lt_iff_lt_mul pos).2 (by omega)), Nat.div_add_mod', getElem!_pos (nats l) _ (by simp; omega)]
  simp [nats, List.slice]

theorem ring_reply_spec (W : Words64) (hm : Degree m) (t : Step) (n : Usize) (h1 : 1 ≤ n.val) (h41 : n.val ≤ 41)
    (slots : Slice (alloc.vec.Vec U64)) (taken : Slice Usize) (out : alloc.vec.Vec U8) {y} {A : ℕ → ℕ}
    (hs : OnSlots κ m n.val count slots.val y) (big : m * count < 2 ^ 56) (la : taken.val.length = κ)
    (ha : ∀ s < κ, (taken.val[s]!).val = A s) (lo : out.val.length < 2 ^ 60)
    (ht : ∀ s ∈ t.packed, s.val < κ ∧ (bitsIn t.ring = n.val → A s.val + t.count.val ≤ m * count)) :
    bundle.ring_reply t n slots taken out ⦃ x o => x.val.length = κ ∧ (∀ s < κ, (x.val[s]!).val = A s +
      if bitsIn t.ring = n.val ∧ t.packed.map (·.val) = some s then t.count.val else 0) ∧ bytes o.val = bytes out.val ++
        replyOf t n.val A fun s lane => (coordsG m n.val (y s (lane % count)))[lane / count]! ⦄ := by
  have M := umax W
  unfold bundle.ring_reply replyOf
  rw [ringEq_eq, bind_tc_ok]
  cases k : t.packed with
  | none => exact (spec_ok _).2 ⟨la, by simpa using ha, by simp⟩
  | some s =>
    obtain ⟨sl, room⟩ := ht s k
    simp only [Option.elim_some, Option.map_some, Option.some.injEq]
    by_cases c : bitsIn t.ring = n.val
    · have room := room c
      obtain ⟨l1, g⟩ := hs.2 s.val sl
      rw [decide_eq_true ((ring_is _ n h1).2 c), if_pos rfl, if_pos c]
      refine spec_bind (Residue.slice_at_spec slots s (by rw [hs.1]; exact sl)) ?_
      rintro _ rfl
      refine spec_bind (Residue.slice_at_spec taken s (by omega)) ?_
      rintro _ rfl
      refine spec_bind (Residue.slice_at_spec taken s (by omega)) ?_
      rintro _ rfl
      have e := ha s.val sl
      step as ⟨b, hb⟩
      step as ⟨u, u1, u2⟩
      have u2 : u.val.length = b.val - (taken.val[s.val]!).val := u2
      refine spec_bind (put_wide_spec W out u n lo (by omega) (by omega)) fun o ho => ?_
      refine spec_bind (Residue.slice_at_spec taken s (by omega)) ?_
      rintro _ rfl
      step as ⟨d, hd⟩
      step as ⟨x, hx⟩
      refine ⟨by simp [hx, la], fun v hv => ?_, ?_⟩
      · rw [hx, Slice.set_val_eq, set_get _ (by omega)]
        split
        · subst v; rw [hd, e, if_pos ⟨c, rfl⟩]
        · rename_i ne; rw [ha v hv, if_neg fun u => ne u.2.symm, add_zero]
      · rw [ho, u1, hb, e, run_coords hm h1 l1 g room]
    · rw [decide_eq_false (mt (ring_is _ n h1).1 c), if_neg Bool.false_ne_true, if_neg c]
      exact (spec_ok _).2 ⟨la, by simpa [c] using ha, by simp⟩

/-- The reply to place number i from the bundle of count points modulo 2^n that starts at byte a. -/
def partOf (P : Plan) (r : ℕ) (msg : List Bytes) (a n count i : ℕ) : Bytes :=
  replyOf (step P (places P r)[i]!) n (fun s => lanesZ P n s ((places P r).take i)) (laneOn P msg a n count)
theorem count_at (h : RoundOk P r) {i : ℕ} (hi : i < (places P r).length) : (step P (places P r)[i]!).count.val < cap := by
  rw [getElem!_pos (places P r) i hi]
  exact lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)) h.size.2

theorem replies_spec (W : Words64) (h : RoundOk P r) {msg : List Bytes} {a : ℕ} (n : Usize) (hb : (n.val, count) ∈ ringBundles P r)
    (out : Messages) (l : alloc.vec.Vec Usize) (hl : nats l.val = places P r) (slots : alloc.vec.Vec (alloc.vec.Vec U64))
    (taken : alloc.vec.Vec Usize) (ht : taken.val = List.replicate P.terms.slots.val 0#usize)
    (hs : OnSlots P.terms.slots.val (degreeOf P.terms) n.val count slots.val (onSlotG P msg a n.val count)) {R : ℕ → Bytes}
    (ho : owned out.val = (List.range (places P r).length).map R) (hR : ∀ i < (places P r).length, (R i).length < 2 ^ 60) :
    bundle.open_ring_loop ⟨0#usize, l.len⟩ P.steps n out l slots taken ⦃ o =>
      owned o.val = (List.range (places P r).length).map fun i => R i ++ partOf P r msg a n.val count i ⦄ := by
  obtain ⟨h1, h41, -, -, room⟩ := bundle_facts h hb
  obtain ⟨-, -, -, -, -, big⟩ := bundle_shape h hb
  dsimp only at h1 h41 room big
  rw [cap_eq] at big
  unfold bundle.open_ring_loop
  refine index_loop _ (fun k (x : Messages × alloc.vec.Vec Usize) => (owned x.1.val = (List.range (places P r).length).map fun i =>
    R i ++ if i < k then partOf P r msg a n.val count i else []) ∧ x.2.val.length = P.terms.slots.val ∧
    ∀ s < P.terms.slots.val, (x.2.val[s]!).val = lanesZ P n.val s ((places P r).take k)) _ _ _ _ (by simp)
    ⟨by simpa using ho, by simp [ht], fun s hs => by rw [ht, Residue.replicate_zero rfl]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨o, x⟩ hi nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [len_nats hl] at hi
    have lo : o.val.length = (places P r).length := by simpa using congrArg List.length g1
    have mem := List.getElem_mem hi
    simp only [bundle.open_ring_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, alloc.vec.Vec.index_slice_index]
    refine spec_bind (nats_at hl i hi) fun p ep => spec_bind (step_at p (ep ▸ (h.steps _ mem).1)) ?_
    rintro _ rfl
    step as ⟨v, back, ev, hb'⟩
    have ev' : bytes v.val = R i.val := by
      have := map_at (fun s : alloc.vec.Vec U8 => bytes s.val) g1 i.val (by omega)
      rwa [← ev, if_neg (lt_irrefl _), List.append_nil] at this
    have mono := fun s => lanesZ_mono (P := P) n.val s (List.take_sublist (i.val + 1) (places P r))
    simp only [List.take_succ_eq_append_getElem hi, lanesZ_append, ← ep] at mono ⊢
    refine spec_bind (ring_reply_spec W (degree_of h.terms).1 (step P p.val) n h1 h41 (alloc.vec.Vec.deref slots) x.slice v
      (by rw [deref_val]; exact hs) (by omega) g2 g3 (by rw [← bytes_length, ev']; exact hR _ hi) fun s hs' => ?_) ?_
    · have sl := (h.steps _ (ep ▸ mem)).2.1 s hs'
      refine ⟨sl, fun c => ?_⟩
      have := mono s.val
      rw [if_pos ⟨c, by rw [Option.mem_def.1 hs']; rfl⟩] at this
      exact this.trans (room _ sl)
    rintro ⟨x', v'⟩ ⟨k1, k2, k3⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, k1, k2⟩
    have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) g1 i.val v'
    simp only [hb', owned, Slice.set_val_eq]
    refine this.trans (List.map_congr_left fun j _ => ?_)
    by_cases c : j = i.val
    · subst c
      rw [Function.update_self, k3, ev', if_pos (Nat.lt_succ_self _), partOf, getElem!_pos (places P r) _ hi, ← ep]; rfl
    · rw [Function.update_of_ne c]
      simp only [show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' ⟨o, x⟩ nx ⟨g1, -⟩
    simp only [bundle.open_ring_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1.trans (List.map_congr_left fun j hj => ?_)⟩
    rw [if_pos (len_nats hl ▸ List.mem_range.1 hj)]

theorem open_ring_spec (W : Words64) (r a n points : Usize) (h : RoundOk P r.val) (hb : (n.val, points.val) ∈ ringBundles P r.val)
    (weights : Slice Eight) (hw : Weights P weights.val) (msg out : Messages) (lm : P.terms.n.val ≤ msg.val.length)
    (hm : ∀ j < P.terms.n.val, a.val + (degreeOf P.terms * points.val * n.val + 7) / 8 ≤ (owned msg.val)[j]!.length) {R : ℕ → Bytes}
    (ho : owned out.val = (List.range (places P r.val).length).map R) (hR : ∀ i < (places P r.val).length, (R i).length < 2 ^ 60) :
    bundle.open_ring P (r, a) (n, points) weights msg out ⦃ e o =>
      (e = .Err .Malformed ∧ ¬ ∀ j < P.terms.n.val, (ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).isSome) ∨
      (e = .Ok () ∧ (∀ j < P.terms.n.val, (ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).isSome) ∧
        owned o.val = (List.range (places P r.val).length).map fun i =>
          R i ++ partOf P r.val (owned msg.val) a.val n.val points.val i) ⦄ := by
  have M := umax W
  obtain ⟨h1, h2⟩ := h.round
  obtain ⟨-, h41, -, -, -, big⟩ := bundle_shape h hb
  dsimp only at h41 big
  rw [cap_eq] at big
  simp only [bundle.open_ring]
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => spec_bind (small_spec _ h.terms) fun e he => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := points) (by rw [he.2.1]; omega)) fun c hc => ?_
  rw [he.2.1] at hc
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => spec_bind (fromElem_spec _ _ (vecClone_eq _ (fun _ => rfl) v) _) fun slots hs => ?_
  refine spec_bind (fromElem_spec _ _ rfl _) fun taken ht => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (add_rings_spec W h msg a n points (by omega) (by omega) weights hw slots.slice
    ⟨by show slots.val.length = _; simp [hs], fun s hs' => ?_⟩ lm hm) ?_
  · have : slots.slice.val[s]! = v := by
      show slots.val[s]! = v
      rw [hs, getElem!_pos _ _ (by simpa using hs'), List.getElem_replicate]
    rw [this, hv]
    exact ⟨by simp [hc], fun _ _ => laneG_zero fun _ hx => List.eq_of_mem_replicate hx⟩
  rintro ⟨o, x⟩ (⟨rfl, g⟩ | ⟨rfl, g, g'⟩)
  · show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
    simp only [Relay.branch_err, bind_tc_ok, Relay.passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, g⟩)
  · show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
    simp only [Relay.branch_ok, bind_tc_ok]
    exact spec_bind (replies_spec W h n hb out l hl _ taken ht g' ho hR) fun y hy => (spec_ok _).2 (.inr ⟨rfl, g, hy⟩)

/-- The replies from the first k bundles. -/
def upTo (P : Plan) (r : ℕ) (msg : List Bytes) (a k i : ℕ) : Bytes := ((ringBundles P r).zipIdx.take k).flatMap fun b =>
  partOf P r msg (a + ringLen (degreeOf P.terms) ((ringBundles P r).take b.2)) b.1.1 b.1.2 i
theorem upTo_succ {msg a k i} (hk : k < (ringBundles P r).length) : upTo P r msg a (k + 1) i = upTo P r msg a k i ++
    partOf P r msg (a + ringLen (degreeOf P.terms) ((ringBundles P r).take k)) (ringBundles P r)[k].1 (ringBundles P r)[k].2 i := by
  rw [upTo, List.take_succ_eq_append_getElem (by simpa using hk), List.flatMap_append, List.flatMap_singleton, List.getElem_zipIdx,
    zero_add]; rfl
theorem fit_iff {msg a} : RingsFit P r msg a ↔ ∀ k (hk : k < (ringBundles P r).length), ∀ j < P.terms.n.val,
    (ringValues (degreeOf P.terms) (a + ringLen (degreeOf P.terms) ((ringBundles P r).take k)) (ringBundles P r)[k].1
      (ringBundles P r)[k].2 msg[j]!).isSome := by
  refine ⟨fun h k hk => h ((ringBundles P r)[k], k) (List.mem_zipIdx_iff_getElem?.2 (by simp [hk])), fun h b hb => ?_⟩
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hb)
  exact e ▸ h b.2 hk

theorem open_these_spec (W : Words64) (r a : Usize) (h : RoundOk P r.val) (bundles : Slice (Usize × Usize))
    (hb : bundles.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r.val) (msg out : Messages)
    (lo : out.val.length = (places P r.val).length) (ho : ∀ b ∈ out.val, b.val.length < 2 ^ 58) (lm : P.terms.n.val ≤ msg.val.length)
    (hm : ∀ j < P.terms.n.val, a.val + ringLen (degreeOf P.terms) (ringBundles P r.val) ≤ (owned msg.val)[j]!.length) :
    bundle.open_these P r bundles msg a out ⦃ e out' => if RingsFit P r.val (owned msg.val) a.val then
      e = .Ok () ∧ owned out'.val = (owned out.val).mapIdx fun i b => b ++ ringReply P r.val (owned msg.val) a.val i
      else e = .Err .Malformed ⦄ := by
  have M := umax W
  have lb : bundles.val.length = (ringBundles P r.val).length := by rw [← hb, List.length_map]
  have l41 := bundles_length (P := P) (r := r.val)
  have n0 : 0 < P.terms.n.val := by have := h.terms.2.1; omega
  have top : a.val + ringLen (degreeOf P.terms) (ringBundles P r.val) ≤ Usize.max := by
    have := hm 0 n0
    rw [owned_at (by omega), bytes_length] at this
    exact this.trans (msg.val[0]'(by omega)).property
  unfold bundle.open_these
  refine spec_bind (small_spec _ h.terms) fun e he => spec_bind (weights_spec W h) fun w hw => ?_
  unfold bundle.open_these_loop
  refine span_loop stepsSize _ (fun k (x : Usize × Messages) =>
    x.1.val = a.val + ringLen (degreeOf P.terms) ((ringBundles P r.val).take k) ∧
    (∀ b < k, ∀ hk : b < (ringBundles P r.val).length, ∀ j < P.terms.n.val, (ringValues (degreeOf P.terms)
      (a.val + ringLen (degreeOf P.terms) ((ringBundles P r.val).take b)) (ringBundles P r.val)[b].1 (ringBundles P r.val)[b].2
        (owned msg.val)[j]!).isSome) ∧
    (∀ i < (places P r.val).length, (upTo P r.val (owned msg.val) a.val k i).length ≤ k * 2 ^ 38) ∧
    owned x.2.val = (List.range (places P r.val).length).map fun i => (owned out.val)[i]! ++ upTo P r.val (owned msg.val) a.val k i)
    _ _ _ _ ⟨rfl, by simp, fun _ _ => by simp [upTo], ?_⟩ ?_ ?_
  · refine List.ext_getElem (by simp [lo]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, getElem!_pos (owned out.val) i h1]; simp [upTo]
  · rintro k it it' ⟨f, o⟩ - hk nx ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g4
    have hk : k.val < bundles.val.length := by simpa using hk
    obtain ⟨hk', ek⟩ := bundle_at hb hk
    have mem := List.getElem_mem hk'
    have next := ringLen_succ (degreeOf P.terms) hk'
    have mono := ringLen_mono (degreeOf P.terms) (ringBundles P r.val) (k.val + 1)
    have up := fun i => upTo_succ (msg := owned msg.val) (a := a.val) (i := i) hk'
    have bad := fun c : RingsFit P r.val (owned msg.val) a.val => fit_iff.1 c k.val hk'
    obtain ⟨-, h41, -, -, -, big⟩ := bundle_shape h mem
    simp only [bundle.open_these_loop.body, nx, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec bundles k hk) ?_
    rintro ⟨n, points⟩ eb
    have ek : (ringBundles P r.val)[k.val] = (n.val, points.val) := by rw [ek, ← eb]
    rw [ek] at mem next up bad h41 big
    dsimp only at next up bad h41 big
    rw [cap_eq] at big
    rw [← g1] at up bad
    refine spec_bind (open_ring_spec W r f n points h mem (alloc.vec.Vec.deref w) (by rw [deref_val]; exact hw) msg o lm
      (fun j hj => by have := hm j hj; omega) g4 fun i hi => ?_) ?_
    · have := g3 i hi
      have := ho _ (List.getElem_mem (lo ▸ hi))
      rw [List.length_append, owned_at (lo ▸ hi), bytes_length]
      omega
    rintro ⟨x, o'⟩ (⟨rfl, g⟩ | ⟨rfl, g, g'⟩)
    · show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
      simp only [Relay.branch_err, bind_tc_ok, Relay.passed_on]
      exact (spec_ok _).2 (.inr ⟨_, rfl, (if_neg fun c => g (bad c)).mpr rfl⟩)
    show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
    simp only [Relay.branch_ok, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec bundles k hk) ?_
    rintro _ ⟨⟩
    rw [← eb]
    refine spec_bind (Usize.mul_spec (x := e.m) (y := points) (by rw [he.2.1]; omega)) fun c hc => ?_
    rw [he.2.1] at hc
    refine spec_bind (Slice.index_usize_spec bundles k hk) ?_
    rintro _ ⟨⟩
    rw [← eb]
    refine spec_bind (Wide.bytes_spec W c n (by omega) (by omega)) fun d hd => ?_
    rw [hc] at hd
    step as ⟨f', hf⟩
    refine .inl ⟨_, rfl, by dsimp only; omega, fun b hb' hk'' => ?_, fun i hi => ?_, g'.trans (List.map_congr_left fun i _ => ?_)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with c | rfl
      · exact g2 b c hk''
      · rw [ek, ← g1]; exact g
    · have := g3 i hi
      have := replyOf_length (step P (places P r.val)[i]!) (fun s => lanesZ P n.val s ((places P r.val).take i))
        (laneOn P (owned msg.val) f.val n.val points.val) h41 (count_at h hi)
      rw [up, List.length_append, partOf]
      omega
    · rw [up, List.append_assoc]
  · rintro it it' ⟨f, o⟩ nx ⟨-, g2, -, g4⟩
    simp only [bundle.open_these_loop.body, nx, bind_tc_ok]
    rw [show max (0#usize).val bundles.len.val = (ringBundles P r.val).length by simp [lb]] at g2 g4
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine (if_pos (fit_iff.2 fun k hk => g2 k hk hk)).mpr ⟨rfl, g4.trans (List.ext_getElem (by simp [lo]) fun i h1 h2 => ?_)⟩
    rw [List.getElem_map, List.getElem_range, List.getElem_mapIdx, getElem!_pos (owned out.val) i (by simpa using h2), upTo,
      List.take_of_length_le (by simp)]
    rfl

theorem opensRings_holds : OpensRings := by
  intro W P r a msg out h lo ho hm
  unfold bundle.open_rings
  refine spec_bind (bundles_spec W r h) fun v hv => spec_bind (alloc.vec.Vec.is_empty_spec _ v) fun b hb => ?_
  by_cases c : v.val = []
  · have e : ringBundles P r.val = [] := by rw [← hv, c]; rfl
    rw [if_pos (by simp [hb, c])]
    exact (spec_ok _).2 <| (if_pos (by simp [RingsFit, e])).mpr ⟨rfl, List.ext_getElem (by simp) fun i _ _ => by simp [ringReply, e]⟩
  · rw [if_neg (by simp [hb, c])]
    obtain ⟨lm, hm⟩ := hm (by rw [← hv]; simpa using c)
    exact open_these_spec W r a h _ (by rw [deref_val]; exact hv) msg out lo ho lm hm

end Refine.SeedEngine.Batch.Words.Rings
