import NistP.Small.Aeneas.Extra.BandRuns
/-! # The loops over rows and bands -/
namespace NistP.Small.Aeneas.Band
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch Dump

theorem byte_bit (s : List U8) {i} (h : i < 8 * s.length) : (beNat (bl s)).testBit i = (s[s.length - 1 - i / 8]!).val.testBit (i % 8) := by
  rw [← big_bit (y := fun j => (s[j]!).val) (fun j => (s[j]!).hBounds) _ _ h, big, beNat, show (List.range s.length).map (fun j => (s[j]!).val) = s.map (·.val) from
    List.ext_getElem (by simp) fun j a _ => by simp at a; simp [a], bl, List.foldl_map, List.foldl_map]
  simp only [Nat.mul_comm]; rfl

/-- Of the first v strings, the n bytes before place e lie in a, the first string last. -/
def Filled (n e : ℕ) (s : ℕ → List U8) (v : ℕ) (a : List U8) : Prop := a.length = 42 ∧ ∀ u < v, ∀ t < n, a[n * (6 - u) + t]! = (s u)[e - n + t]!

theorem Filled.step {n e s v a} (h : Filled n e s v a) (hn : n = 5 ∨ n = 6) (hv : v < 7) (le : n ≤ e ∧ e ≤ (s v).length) : Filled n e s (v + 1) (a.setSlice! (n * (6 - v)) ((s v).slice (e - n) e)) := by
  have l : ((s v).slice (e - n) e).length = n := by simp [List.slice]; omega
  refine ⟨by simpa using h.1, fun u hu t ht => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hu with c | rfl
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [l]; rcases hn with rfl | rfl <;> omega), h.2 u c t ht]
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by rw [h.1]; rcases hn with rfl | rfl <;> omega⟩, Nat.add_sub_cancel_left]
    simp [List.slice, show t < e - (e - n) by omega]

theorem Filled.bits {n e s a N} (h : Filled n e s 7 a) (hn : n = 5 ∨ n = 6) (le : n ≤ e ∧ e ≤ N) (l : ∀ u < 7, (s u).length = N) :
    ∀ u < 7, ∀ j < 8 * n, (beNat (bl (a.take (7 * n)))).testBit (8 * n * u + j) = (beNat (bl (s u))).testBit (8 * (N - e) + j) := fun u hu j hj => by
  have la : (a.take (7 * n)).length = 7 * n := by rw [List.length_take, h.1]; omega
  rw [byte_bit _ (by rw [la]; rcases hn with rfl | rfl <;> omega), byte_bit _ (by rw [l u hu]; omega), la, l u hu,
    show 7 * n - 1 - (8 * n * u + j) / 8 = n * (6 - u) + (n - 1 - j / 8) by rcases hn with rfl | rfl <;> omega, show N - 1 - (8 * (N - e) + j) / 8 = e - n + (n - 1 - j / 8) by omega,
    ← h.2 u hu _ (by omega), show (8 * n * u + j) % 8 = (8 * (N - e) + j) % 8 by rcases hn with rfl | rfl <;> omega]
  congr 2
  simp [show n * (6 - u) + (n - 1 - j / 8) < 7 * n by rcases hn with rfl | rfl <;> omega]

theorem pieces_spec {L : Usize} (signs : Slice (Std.Array U8 L)) (i low bytes rest : Usize) (piece : Std.Array (Std.Array U8 42#usize) 2#usize) (hi : 7 * i.val + 7 ≤ signs.length)
    (hr : (rest.val = 5 ∨ rest.val = 6) ∧ bytes.val = rest.val + 6) (le : low.val + bytes.val ≤ L.val) :
    let s (u : ℕ) := ((signs.val[7 * i.val + u]?).map (·.val)).getD []
    curve.public.Plan.columns_loop { start := 0#usize, «end» := 7#usize } signs i low bytes rest piece ⦃ y => ∃ a b, y.val = [a, b] ∧
      Filled 6 (L.val - low.val) s 7 a.val ∧ Filled rest.val (L.val - low.val - 6) s 7 b.val ⦄ := by
  intro s
  unfold curve.public.Plan.columns_loop
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 piece.property
  apply range_loop (fun v (y : Std.Array (Std.Array U8 42#usize) 2#usize) => ∃ a b, y.val = [a, b] ∧ Filled 6 (L.val - low.val) s v a.val ∧ Filled rest.val (L.val - low.val - 6) s v b.val) (by simp)
    ⟨a, b, e, ⟨a.property, nofun⟩, b.property, nofun⟩
  · rintro v r y - hv n ⟨a, b, e, fa, fb⟩
    have hv : v.val < 7 := hv
    have sl := signs.property
    simp only [curve.public.Plan.columns_loop.body, n, bind_tc_ok, curve.public.PIECE_BYTES]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨w, hw⟩; step as ⟨en, he⟩; step as ⟨a0, k0, ha, hk0⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
    have sw : s v.val = w.val := by simp only [s, hw, h2, h1]; rw [List.getElem?_eq_getElem]; rfl
    have r1 : rest.val * i3.val ≤ rest.val * i5.val ∧ rest.val * i5.val ≤ 42 ∧ rest.val * i5.val - rest.val * i3.val = rest.val := by rw [h3, h5]; rcases hr.1 with c | c <;> rw [c] <;> simp <;> omega
    step as ⟨s0, k1, _, l0, hk1⟩; step as ⟨i7, h7⟩; step as ⟨s1, e1, l1⟩
    have : s0.length = s1.length := by simp only [l0, l1]; omega
    step as ⟨s2, e2⟩
    subst hk0
    step as ⟨a2, k2, ha2, hk2⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    step as ⟨s3, k3, _, l3, hk3⟩; step as ⟨i10, h10⟩; step as ⟨s4, e4, l4⟩
    have : s3.length = s4.length := by simp only [l3, l4]; omega
    step as ⟨s5, e5⟩
    have lw := w.property
    refine ⟨_, rfl, k1 s2, k3 s5, by simp [hk2, e], ?_, ?_⟩
    · have := fa.step (.inr rfl) hv ⟨by omega, by rw [sw]; omega⟩
      rw [sw] at this
      rw [hk1, e2, e1, ha]; simpa [e, h4, h3, h7, he] using this
    · have := fb.step hr.1 hv ⟨by omega, by rw [sw]; omega⟩
      rw [sw] at this
      rw [hk3, e5, e4, ha2]; simpa [e, h8, h3, h7, h10, he, show L.val - low.val - bytes.val = L.val - low.val - 6 - rest.val by omega] using this
  · intro r y n h
    simp only [curve.public.Plan.columns_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable [Routines] {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {words : Slice U64}

theorem _root_.NistP.Small.Aeneas.Only.heldB (f : Fine K) {a b m m' off met} (o : Only a b m m') (s : 170 ≤ a ∧ b ≤ 504) (h : Flagged K m off met) : Flagged K m' off met :=
  ⟨o.constant f s.1 h.constant, o.el s.2 h.zero, o.el s.2 h.one, o.el s.2 h.off, o.el s.2 h.met⟩
theorem _root_.NistP.Small.Aeneas.Only.summedB {a b m m' v E} (o : Only a b m m') (s : b ≤ 504) (h : Summed K m v E) : Summed K m' v E := ⟨o.el s h.1, o.el s h.2.1, o.el s h.2.2.1, o.el s h.2.2.2⟩
theorem _root_.NistP.Small.Aeneas.Only.elsB {a b m m' c x y l} (o : Only a b m m') (s : b ≤ 504) (h : Els K m c x y l) : Els K m' c x y l := fun j hj => ⟨o.el s (h j hj).1, o.el s (h j hj).2⟩

variable (k : Kitted K L p words)
include k

theorem band_spec : curve.public.band p.f ⦃ r => r.val = strip K.D.consts ⦄ := by
  have : p.f.bits.val = K.D.consts.bits := k.plan.field ▸ k.fine.bits
  unfold curve.public.band strip stripOf
  split <;> rename_i c
  · rw [if_pos (by rw [← this, c]; rfl)]; exact (spec_ok _).2 rfl
  · rw [if_neg (show ¬ K.D.consts.bits = 521 from fun e => c (UScalar.eq_of_val_eq (this.trans e)))]; exact (spec_ok _).2 rfl
theorem part_spec (i n : Usize) (hi : i.val < 8) : curve.public.part p.f i n ⦃ r => r.at.val = 32 + strip K.D.consts * i.val ∧ r.n = n ⦄ := by
  have le : strip K.D.consts ≤ 96 := by unfold strip stripOf; split <;> decide
  unfold curve.public.part comb.run curve.public.BANDS_AT
  step with band_spec k as ⟨b, hb⟩
  have : b.val * i.val ≤ 96 * 8 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c, hc⟩; step as ⟨d, hd⟩
  simp [hd, hc, hb]
theorem strip_cases : ∃ m n, strip K.D.consts = 8 * m ∧ C.bytes = m * n ∧ (m = 12 ∧ n = 4 ∨ m = 11 ∧ n = 6) := by
  unfold strip stripOf; rw [(k.good.ok.of false).bits]; rcases k.curve with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; exacts [⟨12, 4, rfl, rfl, by simp⟩, ⟨11, 6, rfl, rfl, by simp⟩]

variable {c : Case} {bits tab} {room : Slice U64} (few : c.all ≤ 24) (st : Stored K room.val c.all tab) (lr : 33792 ≤ room.length)
include few st lr

theorem columns_spec {signs : Slice (Std.Array U8 L)} (sg : Signed signs.val (7 * c.all) bits) {m off met v E l} (h : Flagged K m off met) (s : Summed K m v E) (ll : l.length ≤ strip K.D.consts)
    (e : Els K m K.D.form.entryClass 32 (32 + strip K.D.consts) l) (r low : Usize) (hr : r.val < c.all) (le : low.val + strip K.D.consts / 8 ≤ C.bytes) :
    curve.public.Plan.columns p words m room signs r low ⦃ y => Flagged K y off met ∧ Summed K y v E ∧ ∃ q, q.length = strip K.D.consts ∧
      (∀ T, Tabs c tab T → Plain (fun j => cell bits T r.val (8 * low.val + j)) (strip K.D.consts) q) ∧
      if r.val = 0 then Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) q else Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) l ∧ Els K y (tight K.D) (32 + 2 * strip K.D.consts) (32 + 3 * strip K.D.consts) q ⦄ := by
  obtain ⟨n, en, hn⟩ : ∃ n, strip K.D.consts = 8 * n ∧ (n = 12 ∨ n = 11) := let ⟨n, _, a, _, b⟩ := strip_cases k; ⟨n, a, b.imp (·.1) (·.1)⟩
  have sz := k.size
  have sl := sg.1
  unfold curve.public.Plan.columns curve.public.PIECE_BYTES
  step with band_spec k as ⟨i1, h1⟩; step as ⟨by', hb⟩
  refine spec_bind (Pₘ := fun x : Usize => x.val = if r.val = 0 then 0 else 2) ?_ fun first hf => ?_
  · split <;> rename_i z
    · rw [if_neg (by scalar_tac)]; unfold curve.public.NEXT_X; step*
    · rw [if_pos (by scalar_tac)]; unfold curve.public.SUM_X; exact (spec_ok _).2 rfl
  have : 6 ≤ by'.val := by omega
  step as ⟨rest, ht⟩
  refine spec_bind (pieces_spec signs r low by' rest _ (by scalar_tac) (by scalar_tac) (by scalar_tac)) fun y ⟨a, b, ey, fa, fb⟩ => ?_
  have ls (u) (hu : u < 7) : (((signs.val[7 * r.val + u]?).map (·.val)).getD []).length = L.val ∧ beNat (bl (((signs.val[7 * r.val + u]?).map (·.val)).getD [])) = bits (7 * r.val + u) := by
    rw [List.getElem?_eq_getElem (show 7 * r.val + u < signs.val.length by omega)]
    exact ⟨(signs.val[7 * r.val + u]).property, sg.2 _ (by omega) _⟩
  have ba := fa.bits (N := L.val) (.inr rfl) (by omega) fun u hu => (ls u hu).1
  have bb := fb.bits (N := L.val) (by scalar_tac) (by scalar_tac) fun u hu => (ls u hu).1
  have la := a.property
  have lb := b.property
  step as ⟨a1, ea⟩; step as ⟨s0, e0⟩; step as ⟨a2, e2⟩; step as ⟨t0, ht0⟩; step as ⟨m1, s1, o1, _⟩; step as ⟨a3, e3⟩; step as ⟨i3, h3⟩
  have : i3.val ≤ a3.to_slice.length := by simp; omega
  step as ⟨s1', es, ls'⟩
  have : s1'.length ≤ 72 := by simp only [ls']; omega
  step as ⟨a4, e4⟩; step as ⟨t1, ht1⟩; step as ⟨m2, s2, o2, _⟩
  rw [ht0] at s1 o1; rw [ht1] at s2 o2
  have A : slotOf m2 17 = beNat (bl (a.val.take (7 * 6))) := by rw [o2.slot (by omega), s1, e2, e0, ea, List.take_of_length_le (l := a.val) (i := 7 * 6) (by simp)]; simp [ey]
  have B : slotOf m2 18 = beNat (bl (b.val.take (7 * rest.val))) := by rw [s2, e4, es, e3]; simp [ey, h3, List.slice]
  refine spec_bind (Pₘ := fun x : Usize => x.val = 15) (by unfold curve.public.PIECES curve.public.TABLES; step*) fun j hj => ?_
  refine spec_bind (pieces_run k hj (o2.heldB k.fine (by omega) (o1.heldB k.fine (by omega) h)) (o2.summedB (by omega) (o1.summedB (by omega) s)) ll (o2.elsB (by omega) (o1.elsB (by omega) e))) fun m3 ⟨h3', s3, e3', dg⟩ => ?_
  have f2 : first.val ≤ 2 := by split at hf <;> omega
  step with band_spec k as ⟨i6, h6⟩; step with part_spec k as ⟨x, hx, nx⟩; step as ⟨i7, h7⟩; step with part_spec k as ⟨z, hz, nz⟩
  have en' := k.entry
  have fe : p.f.entry.val = K.D.form.entry := k.plan.field ▸ k.fine.entry
  unfold curve.public.ENTRIES
  step as ⟨i8, h8⟩
  have big : i8.val * p.f.entry.val + p.f.entry.val * 64 ≤ 33792 := by
    rw [h8, fe]; calc _ = (r.val + 1) * 64 * K.D.form.entry := by ring
                    _ ≤ 24 * 64 * 22 := Nat.mul_le_mul (by omega) en'
  step as ⟨i9, h9⟩; step as ⟨t, et, lt⟩
  obtain ⟨len, ro⟩ := st r.val hr
  have xa : x.at.val = 32 + first.val * (8 * n) ∧ z.at.val = 32 + (first.val + 1) * (8 * n) := by rw [hx, hz, h7, en]; simp [Nat.mul_comm]
  have xb : x.at.val + 8 * n = z.at.val ∧ z.at.val + 8 * n ≤ 600 ∧ (r.val = 0 → x.at.val = 32) ∧ (r.val ≠ 0 → x.at.val = 32 + 2 * (8 * n)) := by
    rw [xa.1, xa.2]; split at hf <;> rw [hf] <;> omega
  have nn : x.n.val = 8 * n := by rw [nx, h6, en]
  rw [k.plan.field]
  refine spec_mono (k.rooms.pick x z 64#usize m3 t (tab r.val) (.inr rfl) len (nz.trans nx.symm) (by omega) (by omega) (by omega) (by rw [← fe]; scalar_tac) fun e he => ?_) fun y ⟨pk, lo, kp⟩ => ?_
  · have w (u n) : Small.words (wl t.val) (List.range' u n) = Small.words (wl room.val) (List.range' (K.D.form.entry * (64 * r.val) + u) n) := by
      simp only [Small.words, List.range'_eq_map_range, List.map_map, wl, et, List.map_drop, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_drop, h9, h8, fe]
      simp [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simpa only [Roomed, w, Nat.mul_add, Nat.add_assoc] using ro e he
  have el {cl u w} (hu : u < 32 ∨ r.val ≠ 0 ∧ u < 32 + 2 * (8 * n)) (q : El K m3 cl u w) : El K y cl u w := Same.el (l := K.D.form.element u) (kp u (by omega) (.inl (by omega))) (fun _ h => h) q
  let d (j : ℕ) := dig m3 j
  have dl (j) (hj : j < 8 * n) : d j / 2 < 64 := by simp only [d, dg j (en ▸ hj)]; split <;> exact digit_lt ..
  have got {c} (up : K.X.le 0 c = true) : Els K y c x.at.val z.at.val ((List.range (strip K.D.consts)).map fun j => (ops C).entry (tab r.val) (d j)) := fun j hj => by
    have hj : j < 8 * n := by simpa [en] using hj
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨K.X.rep_mono up (pk j (nn ▸ hj) (dl j hj)).1, (pk j (nn ▸ hj) (dl j hj)).2⟩
  refine ⟨⟨h3'.constant.of k.fine.constants fun c hc => lo c (by omega), el (by omega) h3'.zero, el (by omega) h3'.one, el (by omega) h3'.off, el (by omega) h3'.met⟩,
    ⟨el (by omega) s3.1, el (by omega) s3.2.1, el (by omega) s3.2.2.1, el (by omega) s3.2.2.2⟩, (List.range (strip K.D.consts)).map fun j => (ops C).entry (tab r.val) (d j), by simp, fun T hT => ⟨by simp, fun j hj => ?_⟩, ?_⟩
  · have hj : j < strip K.D.consts := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, d, dg j hj, cell, A, B]
    split
    · rw [sum_congr rfl fun u hu => by rw [← (ls u (mem_range.1 hu)).2, show 8 * low.val + j = 8 * (L.val - (L.val - low.val)) + j by omega, ← ba u (mem_range.1 hu) j ‹_›]]
      exact (entry_plain (t := 6) (hT _ hr) 48 _ j).2
    · rw [sum_congr rfl fun u hu => by rw [← (ls u (mem_range.1 hu)).2, show 8 * low.val + j = 8 * (L.val - (L.val - low.val - 6)) + (j - 48) by omega, ← bb u (mem_range.1 hu) (j - 48) (by scalar_tac)],
        show strip K.D.consts - 48 = 8 * rest.val by scalar_tac]
      exact (entry_plain (t := 6) (hT _ hr) (8 * rest.val) _ (j - 48)).2
  · split <;> rename_i z0
    · have got := got k.le.2.1
      rwa [← xb.1, xb.2.2.1 z0, ← en] at got
    · refine ⟨fun j hj => ⟨el (.inr ⟨z0, by omega⟩) (e3' j hj).1, el (.inr ⟨z0, by omega⟩) (e3' j hj).2⟩, ?_⟩
      have got := got k.le.2.2.1
      rwa [← xb.1, xb.2.2.2 z0, show 32 + 2 * (8 * n) + 8 * n = 32 + 3 * (8 * n) by omega, ← en] at got

theorem rows_spec {signs : Std.Array (Std.Array U8 L) 168#usize} (sg : Signed signs.val (7 * c.all) bits) {m off met v E} (h : Flagged K m off met) (s : Summed K m v E) (n below : Usize) (hn : 0 < n.val ∧ n.val ≤ c.all)
    (le : strip K.D.consts / 8 * (below.val + 1) ≤ C.bytes) :
    curve.public.Plan.sum_loop1_loop0 { start := 0#usize, «end» := n } p.f p.b p.start p.weigh p.end p.ahead words m room p.f signs below ⦃ y => ∃ met' q, Flagged K y off met' ∧ Summed K y v E ∧
      Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) q ∧ q.length = strip K.D.consts ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Plain (fun j => ∑ r ∈ range n.val, cell bits T r (strip K.D.consts * below.val + j)) (strip K.D.consts) q) ⦄ := by
  obtain ⟨u, w, en, eb, hu⟩ := strip_cases k
  unfold curve.public.Plan.sum_loop1_loop0
  apply range_loop (fun i (y : machine.Memory) => ∃ met' q, Flagged K y off met' ∧ Summed K y v E ∧ Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) q ∧ q.length = (if i = 0 then 0 else strip K.D.consts) ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → i ≠ 0 → Plain (fun j => ∑ r ∈ range i, cell bits T r (strip K.D.consts * below.val + j)) (strip K.D.consts) q)) (by simp)
    ⟨met, [], h, s, nofun, rfl, fun z => ⟨z, fun _ _ c => absurd rfl c⟩⟩
  · rintro i r y - hi nx ⟨t, q, h, s, e, lq, g⟩
    simp only [curve.public.Plan.sum_loop1_loop0.body, nx, bind_tc_ok, Std.lift]
    step with band_spec k as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    have e2 : i2.val = u := by omega
    rw [show strip K.D.consts / 8 = u by omega, Nat.mul_add_one] at le
    have : i2.val * below.val ≤ 66 := by rw [e2]; have := k.curve; omega
    step as ⟨i3, h3⟩
    refine spec_bind (columns_spec k (bits := bits) few st lr (signs := signs.to_slice) (by simpa using sg) h s (by split at lq <;> omega) e i i3 (by omega) (by rw [h3, e2]; omega)) fun m1 ⟨h1', s1, b, lb, gb, e1⟩ => ?_
    rw [show 8 * i3.val = strip K.D.consts * below.val by rw [h3, e2, en, Nat.mul_assoc]] at gb
    split <;> rename_i z
    · have z : i.val ≠ 0 := (show 0 < i.val from z).ne'
      rw [if_neg z] at e1 lq
      refine spec_bind (Pₘ := fun x : Usize => x.val = 16) (by unfold curve.public.ROW curve.public.TABLES; step*) fun j hj => ?_
      refine spec_bind (row_run k hj h1' s1 lq lb e1.1 e1.2) fun m2 ⟨z', l, h2', s2, e2', ll, gl⟩ => (spec_ok _).2 ⟨_, rfl, _, l, h2', s2, e2', ll, fun nz => ⟨(g (left_ne_zero_of_mul nz)).1, fun T hT _ => ?_⟩⟩
      simp only [sum_range_succ]
      exact gl _ _ ((g (left_ne_zero_of_mul nz)).2 T hT z) (gb T hT) (right_ne_zero_of_mul nz)
    · have z : i.val = 0 := Nat.eq_zero_of_not_pos z
      rw [if_pos z] at e1
      exact (spec_ok _).2 ⟨_, rfl, t, b, h1', s1, e1, lb, fun nz => ⟨(g nz).1, fun T hT _ => by simpa [z] using gb T hT⟩⟩
  · rintro r y nx ⟨t, q, h, s, e, lq, g⟩
    simp only [curve.public.Plan.sum_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, q, h, s, e, by rw [lq, if_neg hn.1.ne'], fun z => ⟨(g z).1, fun T hT => (g z).2 T hT hn.1.ne'⟩⟩

omit few st lr in
/-- A low bit of PACE is turned. -/
theorem turned_pace {m m' : machine.Memory} {a w : U64} (ha : a = m.val[119]!) (hw : w.val < 16) (e : m'.val = m.val.set 119 (a ^^^ w)) {off met v E l} (h : Flagged K m off met) (s : Summed K m v E)
    (q : Els K m K.D.form.entryClass 32 (32 + strip K.D.consts) l) : Flagged K m' off met ∧ Summed K m' v E ∧ Els K m' K.D.form.entryClass 32 (32 + strip K.D.consts) l := by
  have o : Only 119 120 m m' := fun c hc => by rw [e, List.getElem?_set_ne (by omega)]
  refine ⟨⟨h.constant.pace k.fine.free.2 e ?_, o.el (by decide) h.zero, o.el (by decide) h.one, o.el (by decide) h.off, o.el (by decide) h.met⟩, o.summedB (by decide) s, o.elsB (by decide) q⟩
  have := h.constant.2
  rw [UScalar.val_xor, ha]
  exact Nat.div_eq_of_lt (Nat.xor_lt_two_pow (n := 4) (by omega) hw)

omit few st lr in
/-- STATUS: the loop over the bands adds up the columns. -/
theorem _root_.NistP.Small.Aeneas.bands : Bands K L p words := by
  intro m room signs c bits tab off met A v n rows all wide few sg st lr h s o hw hr ha hn
  obtain ⟨u, w, en, eb, hu⟩ := strip_cases k
  have rs : 0 < c.rows ∧ c.rows ≤ c.all := by unfold Case.all Case.rows Case.keys; omega
  have hn : n.val = w := by rw [hn, en, eb]; rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unfold curve.public.Plan.sum_loop1
  apply range_loop (fun i (y : machine.Memory) => ∃ met' E v', Flagged K y off met' ∧ Summed K y v' E ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Arrived (climb (fun j => column K.D.consts c bits T (8 * (C.bytes - u * i) + j)) (8 * u * i) A) E v')) (by simp)
    ⟨met, 1, v, h, s, fun z => ⟨z, fun _ _ _ => by simpa [climb] using o⟩⟩
  · rintro i r y - hi nx ⟨t, E, q, h, s, g⟩
    simp only [curve.public.Plan.sum_loop1.body, nx, bind_tc_ok, curve.public.WEIGHT_BANDS]
    step as ⟨i1, h1⟩; step as ⟨b, hb⟩
    have hb : b.val + i.val + 1 = w := by omega
    refine spec_bind (Pₘ := fun x : Usize => x.val = if b.val < 2 then c.all else c.rows) (by split <;> rename_i z <;> [rw [if_pos (show b.val < 2 from z)]; rw [if_neg (show ¬ b.val < 2 from z)]] <;> exact (spec_ok _).2 ‹_›) fun i2 h2 => ?_
    refine spec_bind (rows_spec k few st lr sg h s i2 b (by split at h2 <;> omega) (by rw [show strip K.D.consts / 8 = u by omega, eb]; exact Nat.mul_le_mul_left _ (by omega))) fun m1 ⟨t', l, h1', s1, e1, ll, g1⟩ => ?_
    have l1 := m1.property
    step as ⟨a, ea⟩; step as ⟨a', ea'⟩; step as ⟨m2, e2⟩
    obtain ⟨h2', s2, e2'⟩ := turned_pace k (m' := m2) (a := a) (by rw [ea, getElem!_pos m1.val 119 (by simp)]) hw (by simp [e2, UScalar.eq_of_val_eq ea']) h1' s1 e1
    refine spec_bind (Pₘ := fun x : Usize => x.val = 17) (by unfold curve.public.JOIN curve.public.TABLES; step*) fun j hj => ?_
    refine spec_bind (join_run k hj h2' s2 ll e2') fun m3 ⟨q', E', h3, s3, g3⟩ => ?_
    have l3 := m3.property
    step as ⟨d, ed⟩; step as ⟨d', ed'⟩; step as ⟨m4, e4⟩
    obtain ⟨h4, s4, -⟩ := turned_pace k (m' := m4) (a := d) (l := []) (by rw [ed, getElem!_pos m3.val 119 (by simp)]) hw (by simp [e4, UScalar.eq_of_val_eq ed']) h3 s3 nofun
    refine ⟨_, rfl, t', E', q', h4, s4, fun z => ⟨(g (g1 z).1).1, fun T hT => ?_⟩⟩
    have := g3 _ _ ((g (g1 z).1).2 T hT) ((g1 z).2 T hT)
    rw [show 8 * u * (i.val + 1) = strip K.D.consts + 8 * u * i.val by rw [en]; ring, climb_add, climb_eq _ (strip K.D.consts)]
    rw [climb_eq _ (strip K.D.consts)] at this
    refine cast (congrArg (Arrived · E' q') (congrArg₂ _ (congrArg _ (congrArg (climb · _ A) (funext fun j => congrArg _ ?_))) (sum_congr rfl fun j hj => congrArg _ (Eq.symm ?_)))) this
    · rw [en, eb]; rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · have := mem_range.1 hj
      rw [column, h2, show 8 * (C.bytes - u * (i.val + 1)) = strip K.D.consts * b.val by rw [en, eb]; rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega]
      congr 2
      refine if_congr ?_ rfl rfl
      rw [en] at this ⊢; rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro r y nx ⟨t, E, q, h, s, g⟩
    simp only [curve.public.Plan.sum_loop1.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, t, E, q, h, s, ?_⟩
    simpa only [hn, mul_assoc, ← eb, Nat.sub_self, mul_zero, zero_add] using g

end NistP.Small.Aeneas.Band
