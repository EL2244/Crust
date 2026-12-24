import Refine.Frazil.Proof.Draw.Set
/-! # Slots and the whole draw -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Gr (nats_at)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem inSlot_le {s : ℕ} (hs : s < p.slots.val) (c : ℕ) : inSlot p c s ≤ c := by
  by_contra g
  have := (inSlot_iff (count := c) hs).1 (show c < _ by omega)
  have := Nat.le_mul_of_pos_left c (show 0 < p.slots.val by omega)
  omega
theorem slot_new (G : Good σ p) {o : Order} (ho : Admits p o) (s blocks : Usize) (hs : s.val < p.slots.val) (hb : blocks.val = blocksOf p) :
    draw.Slot.new σ.keys p o s blocks ⦃ InSlot σ p o s.val 0 ⦄ := by
  have a128 := ho.1
  have mk := made_le ho
  have f8 := G.sizes.2.2.2.2.1
  have so := stepOwners_le G s.val
  have mx := Refine.SeedEngine.Proof.usize_max G.words
  have hL := label_len
  have b576 : blocksOf p ≤ 576 := by unfold blocksOf; split <;> omega
  have turn : o.turn.val < 2 ^ 20 := by
    have := ho.turn G.listed; have := G.sizes.2.2.1; omega
  have h4 (c s : Usize) (hc : c.val < 2 ^ 32) := Proof.in_slot_on c s G.listed (by omega)
  unfold draw.Slot.new
  refine spec_bind (h4 o.attempts s (by omega) hs) fun n hn => ?_
  refine spec_bind (Proof.made_kits_spec o p) fun k hk => ?_
  refine spec_bind (h4 k s (by omega) hs) fun kits hkits => ?_
  rw [hk] at hkits
  have l1 := inSlot_le hs o.attempts.val
  have l2 := inSlot_le hs (madeKits p o)
  unfold draw.Slot.new_loop
  refine spec_bind (index_loop _ (fun g (v : alloc.vec.Vec draw.Sums) => v.val.length = g ∧
      ∀ i (h : i < v.val.length), Summed σ p o.turn.val (p.slots.val * i + s.val) 0 0 v.val[i])
    (fun (v : alloc.vec.Vec draw.Sums) => v.val.length = n.val ∧ ∀ i (h : i < v.val.length), Summed σ p o.turn.val (p.slots.val * i + s.val) 0 0 v.val[i])
    _ _ _ (by simp) ⟨rfl, fun i h => absurd h (by simp)⟩ ?_ ?_) fun sums ⟨s1, s2⟩ => ?_
  · rintro g it it' v hg nx ⟨h1, h2⟩
    have := (inSlot_iff hs).1 (hn ▸ hg)
    simp only [draw.Slot.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    refine spec_bind (sums_new G o.turn y turn (by omega)) fun x hx => ?_
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', h1], fun j hj => ?_⟩
    simp only [hv', List.length_append, List.length_singleton] at hj ⊢
    rw [List.getElem_append]
    split
    · exact h2 j ‹_›
    · obtain rfl : j = g.val := by omega
      simpa [hy, hi] using hx
  · rintro it it' v nx h
    simp only [draw.Slot.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (form_eq p) fun b hb2 => ?_
  refine spec_bind (Pₘ := fun w : Usize => w.val = stepOwners p s.val) ?_ fun w hw => ?_
  · unfold stepOwners ifTwo
    by_cases c : Three p <;> by_cases d : s = 0#usize <;> simp_all [UScalar.eq_equiv]
  step as ⟨i1, e1⟩
  refine spec_bind (Proof.late_all p) fun lt elt => ?_
  step as ⟨i2, e2⟩
  rw [elt] at e2
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have : n.val * i4.val ≤ 128 * 2000 := Nat.mul_le_mul (by omega) (by rw [e4, e3, hL]; omega)
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨words, _, lw⟩
  refine spec_bind (ringWeights_holds G.words σ.keys G.fit s (G.serves.2.2 ▸ hs)) fun ring hr => ?_
  refine spec_bind (kits_new G s kits hs (by omega)) fun k' hk' => (spec_ok _).2 ⟨hr, ⟨s1.trans hn, s2⟩, hkits ▸ hk', hw, ?_⟩
  have lw : words.val.length = i9.val := lw
  rw [lw, e9, e8, e7, e6, e5, e4, e3, e2, e1, hn, hkits, hw, hb, hL]

theorem task_new (R : Real X aes) {k : seed_engine.keys.Keys} (rid : Digest) (G : Good (ofBatch aes k (bytes rid.val)) p) :
    draw.Task.new k p rid true ⦃ Ready (ofBatch aes k (bytes rid.val)) p ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, -⟩ := G.sizes
  unfold draw.Task.new
  refine spec_bind (form_eq p) fun b hb => ?_
  refine spec_bind (Pₘ := fun x : Usize × Usize => x.1.val = halfBits p ∧ x.2.val = blocksOf p) ?_ fun ⟨half, blocks⟩ ⟨h1, h2⟩ => ?_
  · unfold halfBits blocksOf
    by_cases c : Three p <;> simp_all [sources.LABELS, sources.R_COIN]
  refine spec_bind (name_spec rid) fun nm hn => ?_
  refine spec_bind ((Sources.hands G.words X.toSeedEngine aes R.cipher k G.fit).1 nm) fun pc hp => ?_
  refine spec_bind (Proof.modulus_on G.listed) fun m hm => ?_
  have range : 2 ^ 26 ≤ m₀ p ∧ m₀ p < 2 ^ 49 := by
    unfold m₀; split
    · decide
    · omega
  refine spec_bind (new_spec G.words m (by omega) (by omega)) fun x hx => ?_
  refine spec_bind inP.1 fun l hl => ?_
  refine spec_bind (new_spec G.words l (by rw [hl]; decide) (by rw [hl]; decide)) fun y hy => ?_
  refine spec_bind (over_new G) fun w hw => ?_
  rw [places_spec, bind_tc_ok]
  step as ⟨j, hj⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ j (by
    obtain ⟨_, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 2#usize 0#u32) fun _ _ => rfl)
    exact h ▸ e)) fun v ⟨_, lv⟩ => ?_
  rw [hn] at hp; rw [hm] at hx; rw [hl] at hy
  have lv : v.val.length = j.val := lv
  have hj : j.val = 640 := by simpa using hj
  exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl, h1, h2⟩, hp, hx, hy, hw, lv.trans hj⟩

/-- The output holds the items of the slots under s. -/
structure Filled (σ : Source) (p : Profile) (o : Order) (s : ℕ) (d : draw.Drawn) : Prop where
  attempts : d.attempts.val.length = o.attempts.val ∧
    ∀ y (h : y < d.attempts.val.length), y % p.slots.val < s → σ.DrewFor p (gar p o.turn.val y) (late p) y d.attempts.val[y]
  masks : d.masks.val.length = madeKits p o ∧ ∀ y < madeKits p o, y % p.slots.val < s → nth d.masks.val y = (σ.kitMask p y).val
  r : d.r.val.map (nats ·.val) = (List.range s).map fun s =>
    planes (256 * inSlot p o.attempts.val s) fun k => σ.overG 32 s (σ.r (p.slots.val * (k / 256) + s) (k % 256))
  scaled : d.scaled.val.map (nats ·.val) = (List.range s).map fun s =>
    planes (inSlot p (madeKits p o) s) fun i => σ.kitTurn p (p.slots.val * i + s)

omit X in
theorem place {κ s g y : ℕ} (hs : s < κ) : (y % κ < s ∨ y % κ = s ∧ y / κ < g + 1) ↔ (y % κ < s ∨ y % κ = s ∧ y / κ < g) ∨ y = κ * g + s := by
  have := Nat.div_add_mod y κ
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl (.inl h)
    · by_cases c : y / κ = g
      · exact .inr (by rw [← c, ← h1, this])
      · exact .inl (.inr ⟨h1, by omega⟩)
  · rintro ((h | ⟨h1, h2⟩) | rfl)
    · exact .inl h
    · exact .inr ⟨h1, by omega⟩
    · exact .inr ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]; omega⟩
omit X in
theorem placed {s y count : ℕ} (hs : s < p.slots.val) (hy : y < count) (h : y % p.slots.val < s + 1) :
    y % p.slots.val < s ∨ y % p.slots.val = s ∧ y / p.slots.val < inSlot p count s := by
  have := Nat.div_add_mod y p.slots.val
  by_cases c : y % p.slots.val = s
  · exact .inr ⟨c, (inSlot_iff hs).2 (by omega)⟩
  · exact .inl (by omega)

theorem sets_loop (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) {o : Order} (ho : Admits p o) {s : ℕ} (hs : s < p.slots.val)
    (t : draw.Task) (ht : Ready σ p t) (n : Usize) (hn : n.val ≤ σ.keys.sets.val.length) (x : draw.Slot) (hx : InSlot σ p o s 0 x) (l : draw.Labels)
    (hl : Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then 0 else σ.keys.sets.val.length) l) :
    draw.Task.slot_loop0 ⟨0#usize, n⟩ t x l σ.keys ⦃ t' x' l' => Ready σ p t' ∧ InSlot σ p o s n.val x' ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then n.val else σ.keys.sets.val.length) l' ⦄ := by
  unfold draw.Task.slot_loop0
  refine index_loop _ (fun a (y : draw.Task × draw.Slot × draw.Labels) => Ready σ p y.1 ∧ InSlot σ p o s a y.2.1 ∧
    Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then a else σ.keys.sets.val.length) y.2.2) _ _ _ _ (by simp) ⟨ht, hx, hl⟩ ?_ ?_
  · rintro a it it' ⟨t1, x1, l1⟩ hlt nx ⟨h1, h2, h3⟩
    simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_set_spec R ha G ho hs t1 h1 a (by omega) x1 h2 l1 h3 fun e => if_pos e) fun ⟨t2, x2, l2⟩ ⟨k1, k2, k3⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, k1, k2, k3.congr fun _ _ => by split <;> rfl⟩
  · rintro it it' ⟨t1, x1, l1⟩ nx h
    simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem finish_loop (G : Good σ p) {o : Order} (s : Usize) (hs : s.val < p.slots.val) (t : draw.Task) (ht : Ready σ p t)
    (v : alloc.vec.Vec draw.Sums) {c : ℕ} (hc : c ≤ 2 ^ 14) (hv : v.val.length = inSlot p o.attempts.val s.val ∧
      ∀ i (h : i < v.val.length), Summed σ p o.turn.val (p.slots.val * i + s.val) σ.keys.sets.val.length c v.val[i])
    (d : alloc.vec.Vec draw.OfAttempt) (hd : d.val.length = o.attempts.val ∧
      ∀ y (h : y < d.val.length), y % p.slots.val < s.val → σ.DrewFor p (gar p o.turn.val y) (late p) y d.val[y]) :
    draw.Task.slot_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ t s v d p.slots ⦃ _ d' => d'.val.length = o.attempts.val ∧
      ∀ y (h : y < d'.val.length), y % p.slots.val < s.val + 1 → σ.DrewFor p (gar p o.turn.val y) (late p) y d'.val[y] ⦄ := by
  unfold draw.Task.slot_loop1
  refine index_loop _ (fun g (x : alloc.vec.Vec draw.Sums × alloc.vec.Vec draw.OfAttempt) => x.1.val.length = v.val.length ∧
      (∀ i (h : i < x.1.val.length), g ≤ i → Summed σ p o.turn.val (p.slots.val * i + s.val) σ.keys.sets.val.length c x.1.val[i]) ∧
      x.2.val.length = o.attempts.val ∧ ∀ y (h : y < x.2.val.length), (y % p.slots.val < s.val ∨ y % p.slots.val = s.val ∧ y / p.slots.val < g) →
        σ.DrewFor p (gar p o.turn.val y) (late p) y x.2.val[y]) _ _ _ _ (by simp)
    ⟨rfl, fun i h _ => hv.2 i h, hd.1, fun y h c => hd.2 y h (c.resolve_right fun c => absurd c.2 (by simp))⟩ ?_ ?_
  · rintro g it it' ⟨v1, d1⟩ hg nx ⟨h1, h2, h3, h4⟩
    have hg : g.val < v.val.length := by simpa using hg
    have lt := (inSlot_iff hs).1 (hv.1 ▸ hg)
    have big := d1.property
    simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (finish_spec G t ht hc u (hu ▸ h2 g.val (by omega) le_rfl)) fun ⟨x, u'⟩ hx => ?_
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    step as ⟨_, back', _, hback'⟩
    refine ⟨_, rfl, by simp [hback, h1], fun j hj hg => ?_, by simp [hback', h3], fun z hz c => ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, List.length_set] at hj ⊢
      rw [List.getElem_set_ne (by omega)]
      exact h2 j hj (by omega)
    · simp only [hback', alloc.vec.Vec.set_val_eq, List.length_set] at hz ⊢
      rw [List.getElem_set]
      split
      · rw [show z = p.slots.val * g.val + s.val by omega]; exact hx
      · exact h4 z hz (((place hs).1 c).resolve_right (by omega))
  · rintro it it' ⟨v1, d1⟩ nx ⟨h1, h2, h3, h4⟩
    simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h3, fun y h c => h4 y h ?_⟩
    rw [show (alloc.vec.Vec.len v).val = inSlot p o.attempts.val s.val by simpa using hv.1]
    exact placed hs (h3 ▸ h) c

omit X in
theorem masks_loop (G : Good σ p) {n : ℕ} (s : Usize) (hs : s.val < p.slots.val) (t : draw.Task) (ht : Ready σ p t) (k : draw.Kits)
    (hk : Kitted σ p s.val (inSlot p n s.val) (fun _ => σ.keys.sets.val.length) k) (d : alloc.vec.Vec U64)
    (hd : d.val.length = n ∧ ∀ y < n, y % p.slots.val < s.val → nth d.val y = (σ.kitMask p y).val) :
    draw.Task.slot_loop2 ⟨0#usize, alloc.vec.Vec.len k.masks⟩ t s k.masks d p.slots ⦃ t' d' => t' = t ∧ d'.val.length = n ∧
      ∀ y < n, y % p.slots.val < s.val + 1 → nth d'.val y = (σ.kitMask p y).val ⦄ := by
  have s20 := G.sizes.2.2.2.2.2.2.2.2.1
  have e : (alloc.vec.Vec.len k.masks).val = inSlot p n s.val := by simpa using hk.masks.1
  unfold draw.Task.slot_loop2
  refine index_loop _ (fun g (x : alloc.vec.Vec U64) => x.val.length = n ∧ ∀ y < n,
      (y % p.slots.val < s.val ∨ y % p.slots.val = s.val ∧ y / p.slots.val < g) → nth x.val y = (σ.kitMask p y).val) _ _ _ _ (by simp)
    ⟨hd.1, fun y h c => hd.2 y h (c.resolve_right fun c => absurd c.2 (by simp))⟩ ?_ ?_
  · rintro g it it' d1 hg nx ⟨h3, h4⟩
    rw [e] at hg
    have lt := (inSlot_iff hs).1 hg
    have big := d1.property
    have lk := hk.masks.1
    obtain ⟨n1, n2⟩ := hk.masks.2 _ hg
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨u, hu⟩
    have eu : u.val = nth k.masks.val g.val := by rw [nth, nats_at, hu, getElem!_pos]
    refine spec_bind (reduce_spec ht.m u (by omega)) fun x hx => ?_
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    step as ⟨_, back', _, hback'⟩
    refine ⟨_, rfl, by simp [hback', h3], fun z hz c => ?_⟩
    simp only [hback', alloc.vec.Vec.set_val_eq, nth, nats_at] at h4 ⊢
    rw [Sources.get_set _ _ _ _ (by omega)]
    split
    · rw [hx, eu, ← ZMod.val_natCast, n1, show z = p.slots.val * g.val + s.val by omega]; rfl
    · exact h4 z hz (((place hs).1 c).resolve_right (by omega))
  · rintro it it' d1 nx ⟨h3, h4⟩
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h3, fun y h c => h4 y h (e ▸ placed hs h c)⟩

theorem slot_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) {o : Order} (ho : Admits p o) (s : Usize) (hs : s.val < p.slots.val)
    (t : draw.Task) (ht : Ready σ p t) (x : draw.Slot) (hx : InSlot σ p o s.val 0 x) (l : draw.Labels)
    (hl : Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s.val = 0 then 0 else σ.keys.sets.val.length) l) (d : draw.Drawn)
    (hd : Filled σ p o s.val d) : draw.Task.slot t (σ.keys, s) x l d ⦃ t' _ l' d' => Ready σ p t' ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => σ.keys.sets.val.length) l' ∧ Filled σ p o (s.val + 1) d' ⦄ := by
  have a128 := ho.1
  have mk := made_le ho
  have l1 := inSlot_le hs o.attempts.val
  have l2 := inSlot_le hs (madeKits p o)
  have s9 := G.sizes.2.2.2.2.2.2.2.1
  have deg := G.sizes.2.2.2.2.2.2.2.2.2.2.1
  have lf : x.kits.firsts.val.length = inSlot p (madeKits p o) s.val := by simpa using congrArg List.length hx.kits.firsts
  have ls := hx.sums.1
  have big := usize_big
  unfold draw.Task.slot
  simp only [Std.uncurry_apply_pair]
  rw [ht.fixed.1]
  refine spec_bind (Proof.small_on G.listed) fun e he => ?_
  have em : e.m.val = σ.deg := deg ▸ he.2.1
  step as ⟨i, hi⟩
  have hi : i.val = inSlot p o.attempts.val s.val + inSlot p (madeKits p o) s.val := by simpa [ls, lf] using hi
  refine spec_bind (Pₘ := fun n : Usize => n.val = if i.val = 0 then 0 else σ.keys.sets.val.length) ?_ fun n hn => ?_
  · split
    · simp [‹i = _›]
    · refine spec_bind ((Sources.hands G.words X.toSeedEngine aes R.cipher σ.keys G.fit).2 t.pieces σ.title ht.pieces).1 fun u hu => (spec_ok _).2 ?_
      rw [if_neg (show ¬ i.val = 0 from fun c => ‹¬ i = _› (UScalar.eq_of_val_eq (c.trans rfl)))]; simp [hu]
  refine spec_bind (sets_loop R ha G ho hs t ht n (by rw [hn]; split <;> omega) x hx l hl) fun ⟨t1, x1, l'⟩ ⟨k1, k2, k3⟩ => ?_
  have all : InSlot σ p o s.val σ.keys.sets.val.length x1 ∧ Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => σ.keys.sets.val.length) l' := by
    by_cases c : i.val = 0
    · have z1 : inSlot p o.attempts.val s.val = 0 := by omega
      have z2 : inSlot p (madeKits p o) s.val = 0 := by omega
      refine ⟨⟨k2.weights, ⟨k2.sums.1, fun j hj => absurd hj (by rw [k2.sums.1, z1]; simp)⟩, k2.kits.congr fun j hj => absurd hj (by omega),
        k2.owners, k2.words⟩, k3.congr fun g hg => ?_⟩
      rw [if_neg]
      intro s0
      have two : ¬ Three p := fun c => by simp [ifTwo, c] at hg
      have := ho.2.2.2.1
      have := ho.two two
      have := (inSlot_iff (count := o.attempts.val) (i := 0) hs).2 (by omega)
      omega
    · rw [if_neg c] at hn
      rw [hn] at k2 k3
      exact ⟨k2, k3.congr fun _ _ => by simp⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (slot_planes_spec G o ho s.val hs x1 all.1 e.m em) fun r hr => ?_
  have lr : d.r.val.length = s.val := by simpa using congrArg List.length hd.r
  have lc : d.scaled.val.length = s.val := by simpa using congrArg List.length hd.scaled
  step as ⟨r', hr'⟩
  refine spec_bind (kit_planes_spec G s.val _ hs (by omega) x1.kits all.1.kits e.m em) fun c hc => ?_
  step as ⟨c', hc'⟩
  refine spec_bind (finish_loop G s hs t1 k1 x1.sums (Nat.mod_lt _ (by norm_num)).le all.1.sums d.attempts hd.attempts) fun ⟨v, att⟩ hatt => ?_
  refine spec_bind (masks_loop G s hs t1 k1 x1.kits all.1.kits d.masks hd.masks) fun ⟨t2, m⟩ ⟨e2, hm⟩ => ?_
  refine (spec_ok _).2 ⟨e2 ▸ k1, all.2, hatt, hm, ?_, ?_⟩
  · simp only [hr', List.map_append, hd.r, List.range_succ, List.map_singleton, hr]
  · simp only [hc', List.map_append, hd.scaled, List.range_succ, List.map_singleton, hc]

omit X in
theorem zeros (n : Usize) : alloc.vec.from_elem core.clone.CloneU128 0#u128 n ⦃ v => v.val.length = n.val ∧ ∀ i, nth v.val i = 0 ⦄ := by
  step as ⟨v, hv, lv⟩
  refine ⟨lv, fun i => ?_⟩
  rw [nth, nats_at, hv]
  by_cases c : i < n.val
  · rw [getElem!_pos _ _ (by simpa using c), List.getElem_replicate]; rfl
  · rw [getElem!_neg _ _ (by simpa using c)]; rfl

theorem batch_spec (R : Real X aes) (k : seed_engine.keys.Keys) (p : Profile) (o : Order) (rid : Digest) (without : U64)
    (G : Good (ofBatch aes k (bytes rid.val)) p) (ho : Admits p o) : draw.batch k p o rid without ⦃
      (ofBatch aes k (bytes rid.val)).DrewBy p (gar p o.turn.val) (late p) o ⦄ := by
  have a128 := ho.1
  have mk := made_le ho
  have hL := label_len
  have big := usize_big
  obtain ⟨-, -, n25, -, -, -, one, s9, -, me, -, -, -, -, m1, m2, -⟩ := G.sizes
  unfold draw.batch
  step as ⟨i⟩
  rw [Proof.holds_eq, bind_tc_ok]
  refine spec_bind (task_new R rid G) fun t ht => ?_
  generalize hσ : ofBatch aes k (bytes rid.val) = σ at *
  obtain rfl : k = σ.keys := by rw [← hσ]; rfl
  have ha : σ.aes = aes := by rw [← hσ]; rfl
  simp only [draw.Drawn.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (form_eq p) fun b hb => ?_
  step as ⟨two, h2⟩
  have e2 : ∀ n, two.val * n = ifTwo p n := fun n => by
    unfold ifTwo
    cases b <;> split <;> simp_all
  unfold draw.batch_loop0
  refine spec_bind (index_loop _ (fun g (d : draw.Drawn) => d.attempts.val.length = g ∧ d.r.val = [] ∧ d.scaled.val = [])
    (fun (d : draw.Drawn) => d.attempts.val.length = o.attempts.val ∧ d.r.val = [] ∧ d.scaled.val = []) _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_)
    fun d ⟨d1, d2, d3⟩ => ?_
  · rintro g it it' d hg nx ⟨h1, h2⟩
    simp only [draw.batch_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, draw.OfAttempt.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hv, h1], h2⟩
  · rintro it it' d nx h
    simp only [draw.batch_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (Proof.made_kits_spec o p) fun n hn => ?_
  step as ⟨v, _, lv⟩
  have le : two.val ≤ 1 := by have := e2 1; unfold ifTwo at this; split at this <;> omega
  have : two.val * items.LABEL.val ≤ 52 := by rw [hL]; omega
  step as ⟨i2, e3⟩
  have : i2.val * p.n.val ≤ 52 * 25 := Nat.mul_le_mul (by omega) n25
  step as ⟨i3, e4⟩
  refine spec_bind (zeros i3) fun v1 ⟨l1, z1⟩ => ?_
  step as ⟨i4, e5⟩
  refine spec_bind (zeros i4) fun v2 ⟨l2, z2⟩ => ?_
  unfold draw.batch_loop1
  refine spec_bind (index_loop _ (fun s (x : draw.Task × draw.Drawn × draw.Labels) => Ready σ p x.1 ∧ Filled σ p o s x.2.1 ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then 0 else σ.keys.sets.val.length) x.2.2)
    (fun (x : draw.Task × draw.Drawn × draw.Labels) => Ready σ p x.1 ∧ Filled σ p o p.slots.val x.2.1 ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => σ.keys.sets.val.length) x.2.2) _ _ _ (by simp)
    ⟨ht, ⟨⟨d1, fun y _ h => absurd h (by simp)⟩, ⟨(show v.val.length = _ from lv).trans hn, fun y _ h => absurd h (by simp)⟩, by simp [d2], by simp [d3]⟩,
      ⟨by rw [l1, e4, e3, hL, ← e2]; ring, fun g _ c _ => by simp [Near, z1]⟩, by rw [l2, e5, hL, e2], fun g _ _ c _ => by simp [Near, z2]⟩ ?_ ?_)
    fun ⟨t1, d', l⟩ ⟨k1, k2, k3⟩ => ?_
  · rintro s it it' ⟨t1, d', l⟩ hs nx ⟨h1, h2, h3⟩
    simp only [draw.batch_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slot_new G ho s t1.blocks hs h1.fixed.2.2.2.2) fun x hx => ?_
    refine spec_bind (slot_spec R ha G ho s hs t1 h1 x hx l h3 d' h2) fun ⟨t2, _, l2, d2⟩ ⟨k1, k2, k3⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, k1, k3, k2.congr fun _ _ => by simp⟩
  · rintro it it' ⟨t1, d', l⟩ nx ⟨h1, h2, h3⟩
    simp only [draw.batch_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.congr fun _ _ => by rw [if_neg (by omega)]⟩
  obtain ⟨r1, r2, r3⟩ := k3.read G
  have lp := k3.points.1
  have lo := k3.own.1
  simp only [Std.uncurry_apply_pair]
  have pos : ∀ y, y % p.slots.val < p.slots.val := fun y => Nat.mod_lt _ (by omega)
  have masks : nats d'.masks.val = residues (madeKits p o) (σ.kitMask p) := by
    refine List.ext_getElem (by simp [residues, k2.masks.1]) fun y h1 h2 => ?_
    have := k2.masks.2 y (by simpa [residues] using h2) (pos y)
    rw [nth, getElem!_pos (nats d'.masks.val) y h1] at this
    simp [residues, this]
  by_cases c : Three p
  · have e1 : l.points.val = [] := List.eq_nil_of_length_eq_zero (by simpa [ifTwo, c] using lp)
    have e2 : l.own.val = [] := List.eq_nil_of_length_eq_zero (by simpa [ifTwo, c] using lo)
    refine spec_bind (reduce_labels_spec k1.m _ (.inl (by simp [e1])) (by simp [e1])) fun a ea => ?_
    refine spec_bind (reduce_labels_spec k1.m _ (.inl (by simp [e2])) (by simp [e2])) fun b eb => (spec_ok _).2 ?_
    exact ⟨⟨k2.attempts.1, fun y h => k2.attempts.2 y h (pos y)⟩, k2.r, masks, k2.scaled, by simpa [e1, ifTwo, c, residues, nats] using ea,
      by simpa [e2, ifTwo, c, residues, nats] using eb⟩
  · have em : m₀ p = M₀ p := if_neg c
    have hm := k1.m
    rw [em] at hm
    obtain ⟨r4, r5⟩ := r3 σ.me (by simpa [ifTwo, c] using me) rfl c
    refine spec_bind (reduce_labels_spec hm _ (.inr (by omega)) (by rw [deref_val]; exact r1)) fun a ea => ?_
    refine spec_bind (reduce_labels_spec hm _ (.inr (by omega)) (by rw [deref_val]; exact r4)) fun b eb => (spec_ok _).2 ?_
    rw [deref_val] at ea eb
    exact ⟨⟨k2.attempts.1, fun y h => k2.attempts.2 y h (pos y)⟩, k2.r, masks, k2.scaled, by simpa only [ifTwo, if_neg c, id] using ea.trans r2,
      by simpa only [ifTwo, if_neg c] using eb.trans r5⟩

end Refine.Frazil.Draw
