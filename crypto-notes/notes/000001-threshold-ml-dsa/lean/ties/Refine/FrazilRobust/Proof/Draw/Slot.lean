import Refine.FrazilRobust.Proof.Draw.Set
/-! # Slots and the whole draw -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

section
omit X
variable {α : Type} {κ s g : ℕ} {a : List ℕ} {Q : ℕ → α → Prop} {d : List α}
theorem placesIn_mem {i : ℕ} : i ∈ placesIn a κ s ↔ i < a.length ∧ a[i]! % κ = s := by simp only [placesIn, List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem placesIn_at (h : g < (placesIn a κ s).length) : (placesIn a κ s)[g]! < a.length ∧ a[(placesIn a κ s)[g]!]! % κ = s := by
  rw [getElem!_pos (placesIn a κ s) g h]; exact placesIn_mem.1 (List.getElem_mem h)
theorem placesIn_le : (placesIn a κ s).length ≤ a.length := (List.length_filter_le ..).trans (by simp)
/-- The numbers that lie in a slot. -/
def itemsIn (a : List ℕ) (κ s : ℕ) : List ℕ := (placesIn a κ s).map (a[·]!)
theorem itemsIn_length : (itemsIn a κ s).length = (placesIn a κ s).length := by simp [itemsIn]
theorem itemsIn_at (h : g < (placesIn a κ s).length) : (itemsIn a κ s)[g]! = a[(placesIn a κ s)[g]!]! := map_at _ h
/-- The items of the slots under s are written, and the first g of slot s. -/
def Filled (κ s g : ℕ) (a : List ℕ) (Q : ℕ → α → Prop) (d : List α) : Prop :=
  d.length = a.length ∧ ∀ i (h : i < d.length), (a[i]! % κ < s ∨ i ∈ (placesIn a κ s).take g) → Q a[i]! d[i]
theorem Filled.set (h : Filled κ s g a Q d) (hg : g < (placesIn a κ s).length) {x : α} (hx : Q (itemsIn a κ s)[g]! x) :
    Filled κ s (g + 1) a Q (d.set (placesIn a κ s)[g]! x) := by
  refine ⟨by simpa using h.1, fun i hi c => ?_⟩
  rw [List.getElem_set]
  split <;> rename_i e
  · rwa [← e, ← itemsIn_at hg]
  · refine h.2 i (by simpa using hi) (c.imp_right fun c => ?_)
    rw [take_next hg, List.mem_append, List.mem_singleton] at c
    exact c.resolve_right (Ne.symm e)
theorem Filled.next (h : Filled κ s (placesIn a κ s).length a Q d) : Filled κ (s + 1) 0 a Q d := by
  refine ⟨h.1, fun i hi c => h.2 i hi ?_⟩
  rw [List.take_length, placesIn_mem, ← h.1]
  simp only [List.take_zero, List.not_mem_nil, or_false] at c
  omega
theorem Filled.all (h : Filled κ κ 0 a Q d) (h0 : 0 < κ) : List.Forall₂ Q a d :=
  List.forall₂_iff_get.2 ⟨h.1.symm, fun i h1 h2 => by simpa [getElem!_pos a i h1] using h.2 i h2 (.inl (Nat.mod_lt _ h0))⟩
theorem Few.slot {b : List ℕ} (h : Few a b) : Few (itemsIn a κ s) (itemsIn b κ s) := by
  have := h.1
  have := placesIn_le (a := a) (κ := κ) (s := s)
  have := placesIn_le (a := b) (κ := κ) (s := s)
  simp only [Few, itemsIn_length]
  exact ⟨by omega, fun i hi => itemsIn_at hi ▸ h.2.1 _ (placesIn_at hi).1, fun i hi => itemsIn_at hi ▸ h.2.2 _ (placesIn_at hi).1⟩
end

omit X in
theorem sums_new (G : Good σ p) (m : Usize) (hm : m.val = σ.deg) (slot y : ℕ) : draw.Sums.new m ⦃ Summed σ p slot y 0 0 ⦄ := by
  have d8 := G.sizes.2.2.2.2.1
  have big := usize_big
  have n256 := N_val
  unfold draw.Sums.new
  simp only [places_spec, bind_tc_ok]
  refine spec_bind (fromElem_spec _ _ rfl _) fun v1 h1 => spec_bind (fromElem_spec _ _ rfl _) fun v2 h2 => ?_
  step as ⟨n3, e3⟩
  refine spec_bind (fromElem_spec _ _ rfl n3) fun v3 h3 => spec_bind (fromElem_spec _ _ rfl _) fun v4 h4 =>
    spec_bind (fromElem_spec _ _ rfl _) fun v5 h5 => (spec_ok _).2 ?_
  have z64 : (0#u64).val = 0 := rfl
  refine ⟨⟨⟨h1 ▸ List.length_replicate, fun k _ => ?_⟩, h2 ▸ List.length_replicate, fun _ _ t _ => ?_⟩, ⟨?_, fun i _ => ?_⟩, ?_, ?_, fun i _ => ?_⟩ <;> dsimp only
  · rw [h1, nth_zeros z64, muTo, formTo_zero]; exact near_zero _
  · rw [h2, nth_zeros z64, muTo, formTo_zero]; exact near_zero _
  · rw [h3, List.length_replicate, e3, hm, n256]
  · simp only [h3, nth_zeros (show (0#u32).val = 0 from rfl), along_zero]
    exact (formTo_zero ..).symm
  · rw [h4, List.length_replicate, n256]
  · rw [h5, List.length_replicate, n256]
  · simp [h4, h5, nth_zeros z64]

omit X in
theorem slot_new (G : Good σ p) (κ s : Usize) (a b : Slice Usize) (few : Few (nats a.val) (nats b.val)) (hs : s.val < κ.val)
    (hκ : κ.val ≤ p.slots.val) : draw.Slot.new σ.keys (κ, s) a b ⦃ InSlot σ p s.val (placesIn (nats a.val) κ.val s.val)
      (itemsIn (nats a.val) κ.val s.val) (placesIn (nats b.val) κ.val s.val) (itemsIn (nats b.val) κ.val s.val) 0 ⦄ := by
  have big := usize_big
  obtain ⟨f1, f2, f3⟩ := few.slot (κ := κ.val) (s := s.val)
  have eR : frazil.sources.R_COIN.val = 384 := by simp [frazil.sources.R_COIN]
  have item (l : Slice Usize) (v : alloc.vec.Vec Usize) (hv : nats v.val = placesIn (nats l.val) κ.val s.val) (i : ℕ) (hi : i < v.val.length) :
      (v.val[i]!).val < l.val.length ∧ (l.val[(v.val[i]!).val]!).val = (itemsIn (nats l.val) κ.val s.val)[i]! := by
    have hi : i < (placesIn (nats l.val) κ.val s.val).length := by rwa [← hv, nats_length]
    rw [← nats_at, hv, itemsIn_at hi, nats_at]
    exact ⟨by simpa using (placesIn_at hi).1, rfl⟩
  unfold draw.Slot.new
  refine spec_bind (here_spec a κ s (by omega)) fun T hT => spec_bind (here_spec b κ s (by omega)) fun U hU => ?_
  generalize hA : itemsIn (nats a.val) κ.val s.val = A at *
  have lT : T.val.length = A.length := by rw [← hA, itemsIn_length, ← hT, nats_length]
  have iA := hA ▸ item a T hT
  have iB := item b U hU
  generalize hB : itemsIn (nats b.val) κ.val s.val = B at *
  have lU : U.val.length = B.length := by rw [← hB, itemsIn_length, ← hU, nats_length]
  refine spec_bind (Pₘ := fun z : seed_engine.keys.Keys × alloc.vec.Vec draw.Sums × alloc.vec.Vec (Usize × Usize) => z.1 = σ.keys ∧
    (z.2.1.val.length = A.length ∧ ∀ i (h : i < z.2.1.val.length), Summed σ p s.val A[i]! 0 0 z.2.1.val[i]) ∧
    runsOf z.2.2.val = A.map (attemptAt ·, 384)) ?_ ?_
  · unfold draw.Slot.new_loop0
    refine index_loop _ (fun g (z : alloc.vec.Vec draw.Sums × alloc.vec.Vec (Usize × Usize)) => (z.1.val.length = g ∧
      ∀ i (h : i < z.1.val.length), Summed σ p s.val A[i]! 0 0 z.1.val[i]) ∧ runsOf z.2.val = (A.take g).map (attemptAt ·, 384)) _ _ _ _ (by simp)
      ⟨⟨rfl, fun i h => absurd h (by simp)⟩, rfl⟩ ?_ ?_
    · rintro g it it' ⟨v, r⟩ hg nx ⟨⟨h1, h2⟩, h3⟩
      have hg : g.val < T.val.length := by simpa using hg
      obtain ⟨i1, i2⟩ := iA _ hg
      have lr : r.val.length ≤ g.val := by simpa [runsOf] using (congrArg List.length h3).trans_le (by simp)
      simp only [draw.Slot.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget T g hg, sget a _ i1] at *
      refine spec_bind (SeedEngine.Proof.small_spec _ G.fit.valid) fun e he => spec_bind (sums_new G e.m he.2.1 s.val A[g.val]!) fun x hx => ?_
      step as ⟨v', hv'⟩
      refine spec_bind (attempt_spec G.words _ (i2 ▸ f2 _ (by omega))) fun c hc => ?_
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, by simp [hv', h1], fun j hj => ?_, ?_⟩
      · simp only [hv', List.length_append, List.length_singleton] at hj ⊢
        rw [List.getElem_append]
        split
        · exact h2 j ‹_›
        · obtain rfl : j = g.val := by omega
          simpa using hx
      · rw [hr', runsOf_push, h3, hc, i2, eR, take_next (by omega), List.map_append]; rfl
    · rintro it it' ⟨v, r⟩ nx h
      simp only [draw.Slot.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, lT, List.take_length] at h
      exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨_, sums, runs⟩ ⟨rfl, hsums, hruns⟩
  simp only [Std.uncurry_apply_pair] at *
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (Usize × Usize) => runsOf r.val = slotRuns A B) ?_ fun runs1 hr1 => ?_
  · unfold draw.Slot.new_loop1
    refine index_loop _ (fun g (r : alloc.vec.Vec (Usize × Usize)) => runsOf r.val = slotRuns A (B.take g)) _ _ _ _ (by simp)
      (by simpa [slotRuns] using hruns) ?_ ?_
    · rintro g it it' r hg nx h3
      have hg : g.val < U.val.length := by simpa using hg
      obtain ⟨i1, i2⟩ := iB _ hg
      have lr : r.val.length ≤ A.length + g.val := by simpa [runsOf] using (congrArg List.length h3).trans_le (by simp [slotRuns])
      simp only [draw.Slot.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget U g hg, sget b _ i1]
      refine spec_bind (kit_spec G.words _ (i2 ▸ f3 _ (by omega))) fun c hc => ?_
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', runsOf_push, h3, hc, i2, take_next (by omega), slotRuns, slotRuns, List.map_append, List.append_assoc]; rfl
    · rintro it it' r nx h
      simp only [draw.Slot.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, lU, List.take_length] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have t1 := vec_len_val T
  have t2 := vec_len_val U
  have : frazil.sources.R_COIN.val * (alloc.vec.Vec.len T).val ≤ Usize.max := by rw [eR]; omega
  step as ⟨i4, e4⟩
  rw [eR] at e4
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  refine spec_bind (fromElem_spec _ _ rfl _) fun words lw => spec_bind (fromElem_spec _ _ rfl _) fun v hv => ?_
  refine spec_bind (fromElem_spec _ _ (cloneArray core.clone.CloneU32 (fun _ => rfl) _) _) fun w hw => ?_
  refine spec_bind (Draw.ringWeights_holds G.words σ.keys G.fit s (by rw [G.serves.2.2]; omega)) fun ring hr => (spec_ok _).2
    ⟨hr, ⟨hT, hU, by rw [← hT, nats_length, lT], by rw [← hU, nats_length, lU]⟩, hsums,
      ⟨⟨by simp [hv, lU], fun i _ => ?_⟩, by simp [hw, lU], fun i hi => ?_⟩, hr1, by rw [lw, List.length_replicate]; omega⟩ <;> dsimp only
  · rw [hv, nth_zeros (show (0#u128).val = 0 from rfl), formTo_zero]; exact near_zero _
  · rw [hw, getElem!_pos _ _ (by simpa [lU] using hi), List.getElem_replicate, Array.repeat_val]
    exact ⟨fun c _ => nth_zeros rfl .., (congrArg _ (funext (nth_zeros rfl _))).trans ((along_zero ..).trans (formTo_zero ..).symm)⟩

theorem slot_spec (R : Sound aes) (ha : σ.aes = aes) (G : Good σ p) {κ s : ℕ} {a b : List ℕ} (few : Few a b) (t : draw.Task) (ht : Ready σ p t)
    (x : draw.Slot) (hx : InSlot σ p s (placesIn a κ s) (itemsIn a κ s) (placesIn b κ s) (itemsIn b κ s) 0 x) (d : Slice draw.OfAttempt)
    (e : Slice draw.OfKit) (hd : Filled κ s 0 a (DrewAttempt σ p κ) d.val) (he : Filled κ s 0 b (DrewKit σ κ) e.val) :
    draw.Task.slot t x d e ⦃ t' _ d' e' => Ready σ p t' ∧ Filled κ (s + 1) 0 a (DrewAttempt σ p κ) d'.val ∧ Filled κ (s + 1) 0 b (DrewKit σ κ) e'.val ⦄ := by
  obtain ⟨-, -, s20, dg, d8, -⟩ := G.sizes
  unfold draw.Task.slot
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun z : draw.Task × Usize => z.1 = t ∧ z.2.val = if x.runs.val = [] then 0 else σ.keys.sets.val.length) ?_ ?_
  · split
    · simp_all
    · refine spec_bind ((Sources.hands G.words X.toSeedEngine aes R.cipher σ.keys G.fit).2 t.pieces σ.title ht.pieces).1 fun u hu => (spec_ok _).2 ?_
      simp_all
  rintro ⟨_, n⟩ ⟨rfl, hn⟩
  simp only [Std.uncurry_apply_pair] at *
  refine spec_bind (Pₘ := fun z : draw.Task × draw.Slot => Ready σ p z.1 ∧
    InSlot σ p s (placesIn a κ s) (itemsIn a κ s) (placesIn b κ s) (itemsIn b κ s) σ.keys.sets.val.length z.2) ?_ fun ⟨t1, x1⟩ ⟨k1, k2⟩ => ?_
  · unfold draw.Task.slot_loop0
    refine index_loop _ (fun g (z : draw.Task × draw.Slot) => Ready σ p z.1 ∧
      InSlot σ p s (placesIn a κ s) (itemsIn a κ s) (placesIn b κ s) (itemsIn b κ s) g z.2) _ _ _ _ (by simp) ⟨ht, hx⟩ ?_ ?_
    · rintro g it it' ⟨t1, x1⟩ hlt nx ⟨h1, h2⟩
      simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (add_set_spec R ha G few.slot t1 h1 g (by split at hn <;> omega) x1 h2) fun ⟨t2, x2⟩ k => (spec_ok _).2 ⟨_, rfl, k⟩
    · rintro it it' ⟨t1, x1⟩ nx ⟨h1, h2⟩
      simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      split at hn <;> rename_i z
      · have := congrArg List.length hx.runs
        simp only [z, runsOf, slotRuns, List.map_nil, List.length_nil, List.length_append, List.length_map] at this
        exact ⟨h2.weights, h2.places, ⟨h2.sums.1, fun j hj => absurd hj (by have := h2.sums.1; omega)⟩,
          h2.kits.congr fun j hj => absurd hj (by omega), h2.runs, h2.words⟩
      · exact hn ▸ h2
  obtain ⟨pT, pU, lT, lU⟩ := k2.places
  have nT : x1.these.val.length = (placesIn a κ s).length := by rw [← pT, nats_length]
  have nU : x1.those.val.length = (placesIn b κ s).length := by rw [← pU, nats_length]
  simp only [Std.uncurry_apply_pair] at *
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec draw.Sums × Slice draw.OfAttempt => Filled κ (s + 1) 0 a (DrewAttempt σ p κ) z.2.val) ?_
    fun ⟨v, d1⟩ hd1 => ?_
  · unfold draw.Task.slot_loop1
    refine index_loop _ (fun g (z : alloc.vec.Vec draw.Sums × Slice draw.OfAttempt) => z.1.val.length = x1.sums.val.length ∧
      (∀ i, g ≤ i → z.1.val[i]? = x1.sums.val[i]?) ∧ Filled κ s g a (DrewAttempt σ p κ) z.2.val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, hd⟩ ?_ ?_
    · rintro g it it' ⟨v1, d1⟩ hg nx ⟨h1, h2, h3⟩
      have hg : g.val < x1.these.val.length := by simpa using hg
      have sl := k2.sums.1
      obtain ⟨q1, q2⟩ := placesIn_at (nT ▸ hg)
      have eT : (x1.these.val[g.val]!).val = (placesIn a κ s)[g.val]! := by rw [← nats_at, pT]
      have l3 := h3.1
      simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget x1.these g hg] at *
      step as ⟨u, back, hu, hback⟩
      have now := k2.sums.2 g.val (by omega)
      have eu : u = x1.sums.val[g.val]'(by omega) := by
        have := h2 g.val le_rfl
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        exact hu.trans (Option.some.inj this)
      rw [← itemsIn_at (nT ▸ hg)] at q2
      refine spec_bind (finish_spec (κ := κ) (y := (itemsIn a κ s)[g.val]!) G t1 k1 u (by rw [q2, eu]; exact now)) fun ⟨y, u'⟩ hy => ?_
      step as ⟨o, back', ho, hback'⟩
      have : (x1.these.val[g.val]!).val < (back' o).length := by rw [hback', Slice.length, Slice.set_val_eq, List.length_set]; omega
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hback, h1], fun j hj => ?_, ?_⟩
      · simp only [hback, alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (by omega), h2 j (by omega)]
      · simp only [hz, hback', Slice.set_val_eq, List.set_set, eT]
        exact h3.set (nT ▸ hg) hy
    · rintro it it' ⟨v1, d1⟩ nx ⟨-, -, h3⟩
      simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, nT] at h3
      exact (spec_ok _).2 ⟨_, rfl, h3.next⟩
  refine spec_bind (Pₘ := fun z : draw.Task × draw.Kits × Slice draw.OfKit => z.1 = t1 ∧ Filled κ (s + 1) 0 b (DrewKit σ κ) z.2.2.val) ?_
    fun ⟨t2, k, e1⟩ ⟨e2, he1⟩ => (spec_ok _).2 ⟨(show t2 = t1 from e2) ▸ k1, hd1, he1⟩
  unfold draw.Task.slot_loop2
  refine index_loop _ (fun g (z : Slice draw.OfKit) => Filled κ s g b (DrewKit σ κ) z.val) _ _ _ _ (by simp) he ?_ ?_
  · rintro g it it' e1 hg nx h3
    have hg : g.val < x1.those.val.length := by simpa using hg
    obtain ⟨q1, q2⟩ := placesIn_at (nU ▸ hg)
    have eU : (x1.those.val[g.val]!).val = (placesIn b κ s)[g.val]! := by rw [← nats_at, pU]
    have l3 := h3.1
    have lm := k2.kits.masks.1
    have ls := k2.kits.scaled.1
    obtain ⟨n1, n2⟩ := k2.kits.masks.2 g.val (by omega)
    obtain ⟨n3, n4⟩ := k2.kits.scaled.2 g.val (by omega)
    rw [nth_eq] at n1 n2
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget x1.those g hg, vget x1.kits.masks g (by omega),
      vget x1.kits.scaled g (by omega)]
    refine spec_bind (reduce_spec k1.m _ (by omega)) fun y hy => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, Slice.set_val_eq, eU]
    refine h3.set (nU ▸ hg) ⟨by rw [hy, ← ZMod.val_natCast, n1]; rfl, ?_⟩
    rw [itemsIn_at (nU ▸ hg), q2, ← itemsIn_at (nU ▸ hg)]
    have cl : (coordsG σ.deg 32 (turnOf σ s (itemsIn b κ s)[g.val]!)).length = σ.deg :=
      (SeedEngine.Proof.coordsOn_spec (SeedEngine.Proof.monic_G dg 32) (SeedEngine.Proof.degree_G dg (by norm_num)) _).1
    refine nats_ext (by rw [List.length_append, cl]; simp; omega) fun c _ => ?_
    by_cases u : c < σ.deg
    · rw [List.getElem!_append_left _ _ _ (cl.symm ▸ u)]
      exact coords_of dg (f := id) n4 u
    · rw [n3 c (by omega), List.getElem!_append_right _ _ _ (cl.trans_le (by omega))]
      rw [cl]
      by_cases w : c - σ.deg < 8 - σ.deg <;> simp [w]
  · rintro it it' e1 nx h3
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_len_val, nU] at h3
    exact (spec_ok _).2 ⟨_, rfl, rfl, h3.next⟩

end Refine.FrazilRobust.Proof.Values
