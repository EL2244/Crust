import Refine.OutsideTables.Proof.Draw.Slot
/-! # All slots of a batch -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut vget' vmut' rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)
open Refine.Frazil.Draw (coords_of)
variable {σ : Source} {p : Profile} {o : Order}

/-- The output holds the items of the slots under s. -/
structure Filled (σ : Source) (p : Profile) (o : Order) (s : ℕ) (d : draw.Drawn) : Prop where
  r : d.r.val.map (nats ·.val) = (List.range s).map fun s =>
    planes (256 * inSlot p.inner (count o 0) s) fun k => σ.overG 32 s (rAt σ (slots p * (k / 256) + s) (k % 256))
  u : d.u.val.length = count o 0 ∧ ∀ y, ∀ x ∈ d.u.val[y]?, y % slots p < s → Holds 256 x.val (secondAt σ p y)
  wires : d.wires.val.length = count o 1 ∧ ∀ y, ∀ x ∈ d.wires.val[y]?, y % slots p < s → Has (wireLens p) x (wiresAt σ p y)
  scaled : d.scaled.val.map (nats ·.val) = (List.range s).map fun s => planes (count o 1 / slots p) fun i => turnAt σ p (slots p * i + s)
theorem ring17 (G : Good σ p) : ringBits p.inner 0 = 17 := by
  rw [(G.row.base.1.toLoose.toTabled.cells_three G.row.base.2.1).2.2, G.row.base.1.bare.half]
theorem clone_eq {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (h : ∀ x ∈ v.val, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) h)
  simp [alloc.vec.CloneVec.clone, e, ← h]

/-- A loop that writes place κ i + s of a vector at turn i. -/
theorem stride_loop {S T : Type} (val : S → List T) (fixed : S → Prop) {β : Type} (out : S → β) (body : Span × S → Result (ControlFlow (Span × S) β))
    (Q : ℕ → T → Prop) {κ s total : ℕ} (hs : s < κ) (n : Usize) (hn : ∀ i, i < n.val ↔ κ * i + s < total) (x : S) (h0 : fixed x)
    (hx : (val x).length = total ∧ ∀ y, ∀ z ∈ (val x)[y]?, y % κ < s → Q y z)
    (step : ∀ (i : Usize) it it' w, i.val < n.val → nextOf it = ok (some i, it') → fixed w → (val w).length = total →
      body (it, w) ⦃ r => ∃ w' z, r = .cont (it', w') ∧ fixed w' ∧ val w' = (val w).set (κ * i.val + s) z ∧ Q (κ * i.val + s) z ⦄)
    (stop : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = .done (out w) ⦄) :
    loop body (⟨0#usize, n⟩, x) ⦃ r => ∃ w, r = out w ∧ fixed w ∧ (val w).length = total ∧ ∀ y, ∀ z ∈ (val w)[y]?, y % κ < s + 1 → Q y z ⦄ := by
  refine index_loop _ (fun g w => fixed w ∧ (val w).length = total ∧ ∀ y, ∀ z ∈ (val w)[y]?, (y % κ < s ∨ y % κ = s ∧ y / κ < g) → Q y z) _ 0#usize n x
    (by simp) ⟨h0, hx.1, fun y z hz c => hx.2 y z hz (c.resolve_right fun c => absurd c.2 (by simp))⟩ ?_ ?_
  · rintro i it it' w hi nx ⟨f, l, q⟩
    refine spec_mono (step i it it' w hi nx f l) ?_
    rintro _ ⟨w', z, rfl, f', e, hz⟩
    refine ⟨_, rfl, f', by simp [e, l], fun y t ht c => ?_⟩
    rw [e, Option.mem_def, List.getElem?_set] at ht
    split at ht
    · subst y
      rw [if_pos (by rw [l]; exact (hn _).1 hi)] at ht
      exact Option.some.inj ht ▸ hz
    · exact q y t ht (((Frazil.Draw.place hs).1 c).resolve_right fun e => ‹¬ _› e.symm)
  · rintro it it' w nx ⟨f, l, q⟩
    refine spec_mono (stop it it' w nx) fun _ e => ⟨_, e, w, rfl, f, l, fun y z hz c => q y z hz ?_⟩
    have lt : y < total := l ▸ (List.getElem?_eq_some_iff.1 hz).1
    have := Nat.div_add_mod y κ
    by_cases e : y % κ = s
    · exact .inr ⟨e, (hn _).2 (by omega)⟩
    · exact .inl (by omega)

theorem ringTo_all (s : ℕ) (x : ℕ → ℕ) : ringTo σ s x σ.keys.sets.val.length = σ.overG 32 s x := sumTo_all ..
theorem stride_iff {κ n s i : ℕ} (hs : s < κ) : i < n ↔ κ * i + s < κ * n :=
  ⟨fun h => by nlinarith, fun h => by by_contra c; nlinarith [Nat.mul_le_mul_left κ (Nat.le_of_not_lt c)]⟩
theorem seconds_loop (G : Good σ p) (f : Fits p o) (s κ h : Usize) (hs : s.val < slots p) (eκ : κ.val = slots p) (eh : h.val = here p o s.val)
    {pl} (long : alloc.vec.Vec U128) (tried : Tried σ p s.val h.val (fun _ => σ.keys.sets.val.length) pl long.val) (d : draw.Drawn)
    (hd : Filled σ p o s.val d) : draw.Task.slot_loop1 ⟨0#usize, h⟩ s long d κ ⦃ r => r = { d with u := r.u } ∧ r.u.val.length = count o 0 ∧
      ∀ y, ∀ x ∈ r.u.val[y]?, y % slots p < s.val + 1 → Holds 256 x.val (secondAt σ p y) ⦄ := by
  have := umax G.words
  have := (counts G f hs).1
  unfold draw.Task.slot_loop1
  refine spec_mono (stride_loop (fun w : draw.Drawn => w.u.val) (fun w => w = { d with u := w.u }) id _ (fun y z => Holds 256 z.val (secondAt σ p y))
    hs h (fun i => eh ▸ here_iff G hs) d rfl hd.u ?_ ?_) fun d1 ⟨_, e1, h⟩ => e1 ▸ h
  · intro i it it' w hi nx fw lw
    have lt := (here_iff G hs).1 (eh ▸ hi)
    have ll := tried.long.1
    have := f.1
    simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    refine spec_bind (vec_from long i1 (by omega)) fun u hu => spec_bind (slice_to u 256#usize (by rw [hu]; simp; omega)) fun v hv => ?_
    refine spec_bind (Frazil.Draw.reduce_large_spec v) fun z hz => ?_
    rw [← eκ] at lt
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [vmut' w.u i3 (by omega)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, z, rfl, by rw [fw], by simp [e3, e2, eκ], hz.trans (Frazil.Draw.mod_residues (by rw [hv, hu]; simp; omega)
      fun k hk => ?_)⟩
    rw [hv, nth_take _ (by simpa using hk), hu, nth_drop, e1, (tried.long.2 _ hi k hk).1, secondTo, sumTo_all, secondAt, ring17 G]
  · intro it it' w nx
    simp only [draw.Task.slot_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok, id]
theorem wires_loop (G : Good σ p) (f : Fits p o) (t : draw.Task) (ht : Ready σ p t) (s κ : Usize) (hs : s.val < slots p) (eκ : κ.val = slots p) {sc}
    (v : alloc.vec.Vec draw.Sums) (kitted : Kitted σ p s.val (kits p o) (fun _ => σ.keys.sets.val.length) v.val sc) (d : draw.Drawn)
    (hd : d.wires.val.length = count o 1 ∧ ∀ y, ∀ x ∈ d.wires.val[y]?, y % slots p < s.val → Has (wireLens p) x (wiresAt σ p y)) :
    draw.Task.slot_loop2 ⟨0#usize, v.len⟩ t s v d κ ⦃ t' r => t' = t ∧ r = { d with wires := r.wires } ∧ r.wires.val.length = count o 1 ∧
      ∀ y, ∀ x ∈ r.wires.val[y]?, y % slots p < s.val + 1 → Has (wireLens p) x (wiresAt σ p y) ⦄ := by
  have := umax G.words
  have n9 : keepers p ≤ 9 := by have := sizes G.row; omega
  have nl : v.len.val = kits p o := by simpa using kitted.sums.1
  have kiff (i : ℕ) : i < kits p o ↔ slots p * i + s.val < count o 1 := (counts G f hs).2.2 ▸ stride_iff hs
  unfold draw.Task.slot_loop2
  refine spec_mono (stride_loop (fun w : draw.Drawn => w.wires.val) (fun w => w = { d with wires := w.wires }) (t, ·) _
    (fun y z => Has (wireLens p) z (wiresAt σ p y)) hs _ (fun i => nl ▸ kiff i) d rfl hd ?_ ?_) ?_
  · intro i it it' w hi nx fw lw
    rw [nl] at hi
    have lt := (kiff _).1 hi
    have sl := kitted.sums.1
    have := f.2.1
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (sums_finish G.words (by simp [wireLens]; omega) y (kitted.sums.2 i.val y (by rw [hy]; exact List.getElem?_eq_getElem _)) _ ht.small)
      fun z hz => ?_
    rw [← eκ] at lt
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, z, rfl, by rw [fw], by simp [hback, e2, e1, eκ], ?_⟩
    rw [wiresAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, ← pointsTo_all]; exact hz
  · intro it it' w nx
    simp only [draw.Task.slot_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro _ ⟨w, rfl, h⟩
    exact ⟨rfl, h⟩
theorem Tried.all (G : Good σ p) {s h pl long} (tried : Tried σ p s h (fun _ => σ.keys.sets.val.length) pl long) :
    nats pl = Frazil.planes (256 * h) fun k => σ.overG 32 s (rAt σ (slots p * (k / 256) + s) (k % 256)) := by
  rw [Frazil.planes, Frazil.Draw.grid_eq]
  have l : pl.length = σ.deg * (256 * h) := by rw [tried.planes.1]; ring
  refine nats_ext (by simp [l]) fun j hj => ?_
  rw [l] at hj
  have pos : 0 < 256 * h := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have m1 := Nat.mod_lt j pos
  have e := tried.planes.2 (j % (256 * h) / 256) (by omega) (j % (256 * h) % 256) (Nat.mod_lt _ (by norm_num))
  rw [Frazil.Draw.range_at _ _ hj, ← coords_of (deg_le G.fit).1 (f := fun c => 256 * (h * c + j % (256 * h) / 256) + j % (256 * h) % 256)
    (e.trans (ringTo_all ..)) ((Nat.div_lt_iff_lt_mul pos).2 hj)]
  congr 1
  have := Nat.div_add_mod j (256 * h)
  rw [Nat.mul_add, ← Nat.mul_assoc]; omega
theorem Kitted.all (G : Good σ p) {s n v sc} (hs : s < slots p) (kitted : Kitted σ p s n (fun _ => σ.keys.sets.val.length) v sc) :
    nats sc = planes n fun i => turnAt σ p (slots p * i + s) := by
  rw [planes, Frazil.Draw.grid_eq]
  refine nats_ext (by simp [kitted.scaled.1]) fun j hj => ?_
  rw [kitted.scaled.1] at hj
  have pos : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have e := kitted.scaled.2 (j % n) (Nat.mod_lt _ pos)
  rw [Frazil.Draw.range_at _ _ hj, turnAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hs,
    ← coords_of (deg_le G.fit).1 (f := fun c => c * n + j % n) (e.trans (ringTo_all ..)) ((Nat.div_lt_iff_lt_mul pos).2 hj), Nat.div_add_mod']

variable [X : Ext] {aes : Cipher}
theorem slot_spec (R : Standard X aes) (ea : σ.aes = aes) (G : Good σ p) (f : Fits p o) (t : draw.Task) (ht : Ready σ p t) (s : Usize)
    (hs : s.val < slots p) (x : draw.Slot) (hx : InSlot σ p o s.val 0 x) (d : draw.Drawn) (hd : Filled σ p o s.val d) :
    draw.Task.slot t s x d ⦃ t' _ d' => Ready σ p t' ∧ Filled σ p o (s.val + 1) d' ⦄ := by
  have := umax G.words
  have s9 : slots p ≤ 9 := by have := sizes G.row; omega
  have H := (Frazil.Sources.hands G.words X.toFrazil.toSeedEngine aes R.cipher σ.keys G.fit).2 _ _ ht.pieces
  have eκ : (alloc.vec.Vec.len t.«over»).val = slots p := by simpa using ht.weights.1
  have lr : d.r.val.length = s.val := by simpa using congrArg List.length hd.r
  have ls : d.scaled.val.length = s.val := by simpa using congrArg List.length hd.scaled
  unfold draw.Task.slot draw.Task.slot_loop0
  refine spec_bind (Pₘ := fun b : Bool => (b = true ↔ x.words.val = [])) (by simp [alloc.vec.Vec.is_empty]) fun b hb => ?_
  refine spec_bind (Pₘ := fun n : Usize => n.val = σ.keys.sets.val.length ∨ n.val = 0 ∧ x.words.val = []) ?_ fun n hn => ?_
  · split
    · exact (spec_ok _).2 (.inr ⟨rfl, hb.1 ‹_›⟩)
    · exact spec_bind H.1 fun u hu => (spec_ok _).2 (.inl (by simp [hu]))
  refine spec_bind (index_loop _ (fun a (y : draw.Task × draw.Slot) => Ready σ p y.1 ∧ InSlot σ p o s.val a y.2)
    (fun y : draw.Task × draw.Slot => Ready σ p y.1 ∧ InSlot σ p o s.val n.val y.2) _ _ _ (by simp) ⟨ht, hx⟩ ?_ ?_) fun ⟨t1, x1⟩ ⟨h1, k1⟩ => ?_
  · rintro a it it' ⟨t1, x1⟩ ha nx ⟨h1, h2⟩
    simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (add_set_spec R ea G f t1 h1 a s (by omega) hs x1 h2) fun ⟨t2, x2⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨t1, x1⟩ nx h
    simp only [draw.Task.slot_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  have eh := k1.here
  obtain ⟨tried, kitted⟩ : Tried σ p s.val x1.here.val (fun _ => σ.keys.sets.val.length) x1.planes.val x1.long.val ∧
      Kitted σ p s.val (kits p o) (fun _ => σ.keys.sets.val.length) x1.sums.val x1.scaled.val := by
    rcases hn with e | ⟨-, e⟩
    · exact e ▸ ⟨k1.tried, k1.kitted⟩
    · have w := hx.words
      have e0 := hx.here
      rw [e, List.length_nil] at w
      have : kits p o = 0 := (Nat.mul_eq_zero.1 (show each p * kits p o = 0 by omega)).resolve_left (by unfold each; omega)
      exact ⟨k1.tried.congr fun i hi => by rw [k1.here] at hi; omega, k1.kitted.congr fun i hi => by omega⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (seconds_loop G f s _ x1.here hs eκ eh x1.long tried d hd) fun d1 ⟨f1, u1⟩ => ?_
  refine spec_bind (wires_loop G f t1 h1 s _ hs eκ x1.sums kitted d1 (by rw [f1]; exact hd.wires)) fun ⟨t2, d2⟩ ⟨e, f2, w2⟩ => ?_
  subst e
  simp only [Std.uncurry_apply_pair]
  have er : d2.r = d.r := by rw [f2, f1]
  have es : d2.scaled = d.scaled := by rw [f2, f1]
  refine spec_bind (widen_spec _) fun v hv => spec_bind (alloc.vec.Vec.push_spec d2.r v (by rw [er]; omega)) fun v1 e1 => ?_
  refine spec_bind (widen_spec _) fun v2 h2 => spec_bind (alloc.vec.Vec.push_spec d2.scaled v2 (by rw [es]; omega)) fun v3 e3 => (spec_ok _).2
    ⟨h1, ?_, by rw [f2]; exact u1, w2, ?_⟩
  · show v1.val.map _ = _
    rw [e1, er, List.map_append, hd.r, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hv, deref_val, tried.all G, eh]; rfl
  · show v3.val.map _ = _
    rw [e3, es, List.map_append, hd.scaled, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, h2, deref_val, kitted.all G hs]; rfl

theorem task_new (R : Standard X aes) {k} (rid : Digest) (G : Good (ofBatch aes k (bytes rid.val)) p) :
    draw.Task.new k p rid ⦃ Ready (ofBatch aes k (bytes rid.val)) p ⦄ := by
  have L := G.row.base.1
  unfold draw.Task.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (title_spec _ (by unfold Label; decide) rid) fun nm hn => ?_
  refine spec_bind ((Frazil.Sources.hands G.words X.toFrazil.toSeedEngine aes R.cipher k G.fit).1 nm) fun pc hp => ?_
  refine spec_bind (slots_spec G.words G.row) fun κ hκ => spec_bind (overs_spec G.words G.fit κ (by
    rw [hκ, ← G.slots]; exact (congrArg (·.val) G.serves.2.2).ge)) fun v hv => spec_bind inP.1 fun m hm => ?_
  refine spec_bind (Frazil.Draw.new_spec G.words m (hm ▸ P_range.1) (hm ▸ P_range.2)) fun big hbig => ?_
  refine spec_bind (Frazil.Proof.small_spec L) fun e he => spec_bind (Frazil.Proof.ring_spec _ 0#usize (by simp)) fun n en => ?_
  refine spec_bind (wires_spec G.words G.row) fun a ha => ?_
  rw [aget a 0#usize (by simp), bind_tc_ok]
  refine spec_bind (kit_words_spec G) fun w hw => (spec_ok _).2 ⟨by rw [hn] at hp; exact hp, ⟨hv.1.trans hκ, hv.2⟩, hm ▸ hbig, G.deg ▸ he, en.trans (ring17 G), ?_, hw⟩
  show (a.val[0]!).val = _
  rw [← nats_at, ha]; rfl

omit X in
theorem loosen_eq (p : Profile) (w : Slice Both) (without : U64) : draw.loosen p w without ⦃ r => r = w ⦄ := by
  unfold draw.loosen draw.loosen_loop0
  refine index_loop _ (fun _ r => r = w) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' x - nx rfl
    obtain ⟨a, ea, -⟩ := spec_imp_exists (show rule.KIT_FACTORS ⦃ _ => True ⦄ by unfold rule.KIT_FACTORS; step*)
    obtain ⟨b, eb, -⟩ := spec_imp_exists (show rule.SCREENS ⦃ _ => True ⦄ by unfold rule.SCREENS; step*)
    obtain ⟨c, ec, -⟩ := spec_imp_exists (show rule.FACTORS ⦃ _ => True ⦄ by unfold rule.FACTORS; step*)
    simp only [draw.loosen_loop0.body, nx, ea, eb, ec, holds_eq, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    unfold draw.loosen_loop0_loop0
    refine spec_bind (index_loop _ (fun _ r => r = x) (· = x) _ _ _ (by simp) rfl (fun i _ _ _ h => absurd h (by simp)) ?_) fun _ e =>
      (spec_ok _).2 ⟨_, rfl, e⟩
    rintro it it' y nx rfl
    simp only [draw.loosen_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' x nx rfl
    simp only [draw.loosen_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

theorem batch_spec (R : Standard X aes) {k} (hk : Seeded k) (row : Row p) (sv : Serves k.terms p.inner) (f : Fits p o) (rid : Digest) (without : U64) :
    draw.batch k p o rid without ⦃ Drew (ofBatch aes k (bytes rid.val)) p o ⦄ := by
  have G : Good (ofBatch aes k (bytes rid.val)) p := ⟨R.words, hk, row, sv⟩
  have sz := sizes row
  unfold draw.batch draw.batch_loop
  refine spec_bind (task_new R rid G) fun t ht => ?_
  simp only [draw.Drawn.Insts.CoreDefaultDefault.default, forms.Both.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bind_tc_ok, aget o.counts 0#usize (by simp), aget o.counts 1#usize (by simp)]
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ (clone_eq _ _ fun _ _ => rfl) _) fun u hu => ?_
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ (by
    simp only [forms.Both.Insts.CoreCloneClone.clone]; rw [clone_eq _ _ fun _ _ => rfl, bind_tc_ok, clone_eq _ _ (by simp), bind_tc_ok]) _) fun w hw => spec_bind (slots_spec R.words row) fun κ hκ => ?_
  refine spec_bind (index_loop _ (fun s (y : draw.Task × draw.Drawn) => Ready _ p y.1 ∧ Filled (ofBatch aes k (bytes rid.val)) p o s y.2)
    (Filled (ofBatch aes k (bytes rid.val)) p o (slots p)) _ _ _ (by simp)
    ⟨ht, rfl, ⟨by rw [hu, List.length_replicate]; exact (nats_at ..).symm, by simp⟩, ⟨by rw [hw, List.length_replicate]; exact (nats_at ..).symm, by simp⟩, rfl⟩ ?_ ?_) fun d hd => ?_
  · rintro s it it' ⟨t, d⟩ hs nx ⟨h1, h2⟩
    simp only [draw.batch_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slot_new G f s (hκ ▸ hs)) fun x hx => spec_bind (slot_spec R rfl G f t h1 s (hκ ▸ hs) x hx d h2) fun ⟨t', _, d'⟩ h => ?_
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨t, d⟩ nx ⟨-, h⟩
    simp only [draw.batch_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hκ ▸ h⟩
  simp only [lend, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (loosen_eq p _ without) fun r e => (spec_ok _).2 ?_
  subst e
  exact ⟨hd.r, ⟨hd.u.1, fun y x h => hd.u.2 y x h (Nat.mod_lt _ (by omega))⟩, ⟨hd.wires.1, fun y x h => hd.wires.2 y x h (Nat.mod_lt _ (by omega))⟩,
    hd.scaled⟩

end Refine.OutsideTables.Proof.Draw
