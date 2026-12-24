import Refine.FrazilLarge.Proof.Stock.Kits
/-! # Loads and attempts -/
noncomputable section
namespace Refine.FrazilLarge.Stock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open frazil_large.items (Order Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Planes)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Gauss Finset

/-- The places of two bundles are apart. -/
theorem spots {e : ℕ} (he : e = 256 ∨ e = 128 ∨ e = 64 ∨ e = 32 ∨ e = 16) {i : ℕ} (hi : i < 1280) : 0 < e ∧ 2 * e * (i / e) + i % e + e < 2560 ∧
    ∀ j < i, 2 * e * (j / e) + j % e ≠ 2 * e * (i / e) + i % e ∧ 2 * e * (j / e) + j % e ≠ 2 * e * (i / e) + i % e + e ∧
      2 * e * (j / e) + j % e + e ≠ 2 * e * (i / e) + i % e ∧ 2 * e * (j / e) + j % e + e ≠ 2 * e * (i / e) + i % e + e := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, fun j hj => by omega⟩
theorem nats_inj {ty} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h
theorem attempt_unique {p x sets i} {y y' : Attempt} (h : IsAttempt p x sets i y) (h' : IsAttempt p x sets i y') (e : y.load = y'.load) : y = y' := by
  have := alloc.vec.Vec.ext _ _ (nats_inj (h.u.trans h'.u.symm))
  have := alloc.vec.Vec.ext _ _ (h.mu.trans h'.mu.symm)
  have := alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 elK_inj (h.blinds.trans h'.blinds.symm))
  have := alloc.vec.Vec.ext _ _ (h.rest.1.trans h'.rest.1.symm)
  have := Aeneas.Std.Array.ext _ _ (bytes_injective (h.rest.2.trans h'.rest.2.symm))
  cases y; cases y'; simp_all

variable [W : Fact Words64]
@[step] theorem load_spec (d : Digest) (p : Profile) (ring : Planes large_engine.base.Small U32) (x : Planes large_engine.base.Q U32)
    (hp : Seated p) (hx : Shaped .Q x 1 1280) : Load.new d p ring x ⦃ r => r.digest = d ∧ r.profile = p ∧ r.ring = ring ∧
      Laid (256 / turnsOf p) x.data.val r.turns.val.val ∧ Sized 2560 q r.turns.val.val ⦄ := by
  have big := usize_big
  have count := hx.count
  have lx : x.data.val.length = 1280 := hx.length_of_ne nofun
  have red := hx.below nofun
  have tc := hp.turns_cases
  unfold Load.new
  refine spec_bind (Calls.Profile.turns_spec p hp) fun n hn => ?_
  have : n.val ≠ 0 := by omega
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 m rfl as ⟨v, hv, _⟩
  rw [hn] at he
  have cases : e.val = 256 ∨ e.val = 128 ∨ e.val = 64 ∨ e.val = 32 ∨ e.val = 16 := by
    rcases tc with c | c | c | c | c <;> rw [he, c] <;> simp
  rw [← he]
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold stock.Load.new_loop
  refine spec_bind (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U32)) => Sized 2560 q o.val.val ∧ ∀ i < k,
    IsQ o.val.val[2 * e.val * (i / e.val) + i % e.val]! (-res x.data.val[i]!) ∧ IsQ o.val.val[2 * e.val * (i / e.val) + i % e.val + e.val]! (res x.data.val[i]!))
    (fun o => Laid e.val x.data.val o.val.val ∧ Sized 2560 q o.val.val) _ _ _ (by simp) ⟨⟨by simp [hv]; omega, by simp [hv]⟩, by simp⟩ ?_ ?_)
    fun o ho => (spec_ok _).2 ⟨rfl, rfl, rfl, ho⟩
  · rintro i it it' ⟨o⟩ hi e' ⟨⟨h1, h2⟩, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨pos, room, apart⟩ := spots cases (i := i.val) (by omega)
    simp only [stock.Load.new_loop.body, e', bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      vget x.data i (by omega)]
    have lt : (x.data.val[i.val]!).val < q := red _ (by rw [bang (by omega)]; exact List.getElem_mem _)
    generalize hy : x.data.val[i.val]! = y at *
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [← ha, ← hb] at room apart
    step as ⟨c, hc⟩
    step as ⟨f, hf⟩
    step as ⟨n, hn⟩
    rw [← hc, ← hf, ← hn] at room apart
    refine spec_bind (Refine.Mldsa.sub_spec 0#u32 y (by decide) lt) fun z ⟨z1, z2⟩ => ?_
    step as ⟨_, back, _, hback⟩
    step as ⟨n', hn'⟩
    subst hback
    have l : (o.set n z).val.length = 2560 := by simp [h1]
    step as ⟨_, back', _, hback'⟩
    have ev : (back' y).val = (o.val.set n.val z).set n'.val y := by simp [hback']
    refine ⟨_, rfl, ⟨by simp [ev, h1], fun u hu => ?_⟩, fun j hj => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (ev ▸ hu) with hu | rfl
      · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        exacts [h2 u hu, z1]
      · exact lt
    · simp only [ev, bang_set _ (show n'.val < (o.val.set n.val z).length by simp; omega), bang_set _ (show n.val < o.val.length by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with u | rfl
      · have := apart j u
        rw [ha] at this
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact h3 j u
      · rw [← ha, ← hb, ← hc, ← hf, ← hn, if_neg (by omega), if_pos rfl, if_pos hn'.symm, hy]
        exact ⟨⟨z1, z2.trans (by simp [res])⟩, lt, rfl⟩
  · rintro it it' o e' ⟨h1, h2⟩
    simp only [stock.Load.new_loop.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ⟨h1.1, fun i hi => h2 i (by omega)⟩, h1⟩

theorem cover_loop (x : Nonces) {n : ℕ} (hx : Shaped .Small x.u 8 n) (first : Usize) (hf : first.val + 64 ≤ n) (u : alloc.vec.Vec U32)
    (hu : u.val.length = 512) : stock.Attempt.of_loop0 ⟨0#usize, 8#usize⟩ x first u ⦃ x' r => x' = x ∧ r.val.length = 512 ∧
      ∀ i < 512, ((r.val[i]!).val : ℤ) = (seen .Small x.u).val (i / 64) (first.val + i % 64) ⦄ := by
  have big := LargeEngine.Calls.wide
  have caps := hx.caps
  unfold stock.Attempt.of_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length = 512 ∧
    ∀ i < 64 * k, ((o.val[i]!).val : ℤ) = (seen .Small x.u).val (i / 64) (first.val + i % 64)) _ _ _ _ (by simp) ⟨hu, by simp⟩ ?_ ?_
  · rintro c it it' o hc e ⟨h1, h2⟩
    have hc : c.val < 8 := hc
    simp only [stock.Attempt.of_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨s, back, _, ls, hback⟩
    refine spec_bind (plane_words _ hx c hc) fun s1 ⟨l1, e1⟩ => ?_
    rw [wordsFor_of_ne (ρ := .Small) nofun] at l1
    step as ⟨f, hf'⟩
    step as ⟨s2, e2, l2⟩
    have same : s.length = s2.length := by omega
    step as ⟨s3, e3⟩
    have l2 : s2.val.length = 64 := by simp at l2; omega
    have ev : (back s3).val = o.val.setSlice! a.val s2.val := by
      rw [hback, e3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]
    refine ⟨_, rfl, by simp [ev, h1], fun i hi => ?_⟩
    rw [← nats_getD!, ← lane_of_ne (ρ := .Small) nofun, ev, lane_setSlice _ _ (by omega)]
    simp only [per, Nat.one_mul]
    split
    · rw [show i / 64 = c.val by omega, e1, e2, lane_slice, if_pos (by simp only [per]; omega)]
      congr 2; simp only [per]; omega
    · rw [lane_of_ne (ρ := .Small) nofun, nats_getD!]; exact h2 i (by omega)
  · rintro it it' o e ⟨h1, h2⟩
    simp only [stock.Attempt.of_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩
theorem parts_loop (x : Nonces) {n : ℕ} (hx : Shaped .Bit x.whole 8 n) (t a l : Usize) (h : 32 * ((t.val + 1) * a.val + l.val) + 32 ≤ n)
    (ht : t.val ≤ 100) (parts : Array seed_engine.k.K 8#usize) : stock.Attempt.of_loop1_loop0 ⟨0#usize, 8#usize⟩ t x a parts l ⦃ x' r => x' = x ∧
      ∀ c < 8, elK r.val[c]! = ∑ k ∈ range 32, ((seen .Bit x.whole).val c (32 * ((t.val + 1) * a.val + l.val) + k) : K) * gen ^ k ⦄ := by
  have big := LargeEngine.Calls.wide
  have caps := hx.caps
  have whole := Calls.WHOLE_val
  unfold stock.Attempt.of_loop1_loop0
  refine index_loop _ (fun j (o : Array seed_engine.k.K 8#usize) => ∀ c < j,
    elK o.val[c]! = ∑ k ∈ range 32, ((seen .Bit x.whole).val c (32 * ((t.val + 1) * a.val + l.val) + k) : K) * gen ^ k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' o hc e h2
    have hc : c.val < 8 := hc
    have lo : o.val.length = 8 := o.property
    simp only [stock.Attempt.of_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, aput o c _ hc, lift, Array.to_slice_mut]
    step as ⟨z, back, hz, hback⟩
    have hz : z = seed_engine.k.K.ZERO := by simp [hz]
    refine spec_bind (plane_words _ hx c hc) fun s ⟨ls, es⟩ => ?_
    have room := le_wordsFor .Bit n
    rw [← ls] at room
    step as ⟨i, hi⟩
    rw [← hi] at h h2 ⊢
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨m, hm⟩
    rw [whole] at hm
    refine spec_bind (lawsBit.add_lanes z.to_slice s 0#usize m profile.WHOLE (by simp [per]) (by omega) (by simp) (by omega)
      (reduced_bit _) (reduced_bit _)) fun y hy => (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    rw [hback, Array.set_val_eq, Array.set_val_eq, List.set_set, bang_set _ (by omega)]
    split
    · subst d
      have ly : y.val.length = 4 := hy.length.trans (by simp)
      rw [elK_short _ (n := 32) (by omega) fun k => LargeEngine.lane .Bit s.val (m.val + k)]
      · exact sum_congr rfl fun u _ => by rw [es, hm, hk, hj, Int.cast_natCast]
      · intro u hu
        have := hy.see (i := u) (by simp [per]; omega)
        rw [to_slice_val, hz, zero_val, see_zeros rfl, zero_add, whole] at this
        rw [Array.from_slice_val _ _ ly]
        split <;> rename_i c
        · exact lane_eq_of_see (reduced_bit _) (reduced_bit _) (by rw [this, if_pos (by simpa using c)]; rfl)
        · exact lane_zero_of_see (reduced_bit _) (by rw [this, if_neg (by simpa using c)])
    · exact h2 d (by omega)
  · rintro it it' o e h2
    simp only [stock.Attempt.of_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h2⟩
theorem whole_loop (x : Nonces) {n : ℕ} (hx : Shaped .Bit x.whole 8 n) (t a : Usize) (h : 32 * ((t.val + 1) * a.val + t.val) + 32 ≤ n)
    (ht : t.val ≤ 100) (z parts : Array seed_engine.k.K 8#usize) (hz : ArePowers 8 z) (v : alloc.vec.Vec seed_engine.k.K)
    (hv : v.val.length = t.val + 1) : stock.Attempt.of_loop1 ⟨0#usize, v.len⟩ t x a z v parts ⦃ x' r _ => x' = x ∧ r.val.length = t.val + 1 ∧
      elK r.val[t.val]! = wholeAt (seen .Bit x.whole) ((t.val + 1) * a.val) ∧
      ∀ l < t.val, elK r.val[l]! = wholeAt (seen .Bit x.whole) ((t.val + 1) * a.val + l + 1) ⦄ := by
  have big := usize_big
  unfold stock.Attempt.of_loop1
  refine index_loop _ (fun k (o : Nonces × alloc.vec.Vec seed_engine.k.K × Array seed_engine.k.K 8#usize) => o.1 = x ∧ o.2.1.val.length = t.val + 1 ∧
    (0 < k → elK o.2.1.val[t.val]! = wholeAt (seen .Bit x.whole) ((t.val + 1) * a.val)) ∧
      ∀ l, l + 1 < k → elK o.2.1.val[l]! = wholeAt (seen .Bit x.whole) ((t.val + 1) * a.val + l + 1)) _ _ _ _ (by simp) ⟨rfl, hv, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, o, y⟩ hi e ⟨rfl, h1, h2, h3⟩
    have hi : i.val < t.val + 1 := by simpa [hv] using hi
    dsimp only at h1 h2 h3
    simp only [stock.Attempt.of_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (parts_loop _ hx t a i (by omega) ht y) ?_
    rintro ⟨_, y'⟩ ⟨rfl, hy⟩
    refine spec_bind (dot_powers hz y') fun k hk => ?_
    have hk : elK k = wholeAt (seen .Bit _) ((t.val + 1) * a.val + i.val) := hk.trans (sum_congr rfl fun c hc => by rw [hy c (mem_range.1 hc)])
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have hd : d.val = if i.val = 0 then t.val else i.val - 1 := by
      rw [hd, hb, hc]
      split
      · exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      · rw [show i.val + t.val = i.val - 1 + (t.val + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have ld : d.val < o.val.length := by split at hd <;> omega
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, rfl, by simp [hback, h1], fun _ => ?_, fun l hl => ?_⟩ <;>
      simp only [hback, alloc.vec.Vec.set_val_eq, bang_set _ ld] <;> split at hd <;> split
    · rwa [‹i.val = 0›] at hk
    · omega
    · omega
    · exact h2 (by omega)
    · omega
    · omega
    · rw [hk]; congr 1; omega
    · exact h3 l (by omega)
  · rintro it it' ⟨_, o, y⟩ e ⟨rfl, h1, h2, h3⟩
    simp only [stock.Attempt.of_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2 (by simp [hv]), fun l hl => h3 l (by simp [hv]; omega)⟩
@[step] theorem attempt_spec (p : Profile) (x : Nonces) (sets i : Usize) (o : Order) (hx : FitNonces p o x) (hp : Seated p) (ho : Bounded o)
    (hs : sets.val = setsOf p o) (hi : i.val < o.count.val) : Attempt.of p x sets i ⦃ y κ => IsAttempt p x sets.val i.val y ∧
      bytes y.load.val = zeros 64 ∧ elK κ.val = coinOf p x i.val ∧ FitAttempt p y ⦄ := by
  have big := usize_big
  have hv := hp.values
  have hs' := hp.sets_le ho
  have lt := set_lt hp hi
  have sz := hp.sizes
  have hb := hp.bundles_le
  have hc := ho.count_le.1
  have vlt : i.val % valuesOf p < valuesOf p := Nat.mod_lt _ (by omega)
  have room : setsOf p o * (i.val % valuesOf p) + i.val / valuesOf p < if foldOf p o = 1 then setsOf p o * valuesOf p else o.count.val := by
    split <;> rename_i c
    · rw [Nat.mul_comm, Nat.mul_comm (setsOf p o)]; exact index_lt vlt lt
    · have := (foldOf_room p o c).2
      have : o.count.val ≤ valuesOf p := by rcases foldOf_cases p o with e | e | e | e | e <;> rw [e] at this <;> omega
      rw [hp.sets_one c, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; omega
  have r3 : setsOf p o * (i.val % valuesOf p) ≤ 144 * 68 := Nat.mul_le_mul hs' (by omega)
  have r4 := succ_mul_le (n := p.t.val + 1) hi
  have r5 := succ_mul_le (n := bundles p) hi
  have r6 : o.count.val * bundles p ≤ 576 * 1280 := Nat.mul_le_mul hc hb.2.1
  have lmu : x.mu.data.val.length = o.count.val * bundles p := by rw [hx.mu.length_of_ne nofun, Nat.one_mul]
  rw [← hs] at room r3
  unfold Attempt.of
  refine spec_bind (Calls.Profile.values_spec p hp) fun n hn => ?_
  step as ⟨a, ha⟩
  rw [hn] at ha
  rw [← ha] at r3
  step as ⟨b, hb'⟩
  refine spec_bind (Calls.Profile.values_spec p hp) fun n' hn' => ?_
  step as ⟨c, hc'⟩
  rw [hn'] at hc'
  step as ⟨d, hd⟩
  step as ⟨first, hfirst⟩
  rw [hd, hb', ha, hc'] at hfirst
  refine spec_bind powers_E fun z hz => ?_
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 512#usize rfl as ⟨u, _, lu⟩
  step as ⟨t1, ht1⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO t1 rfl as ⟨w, _, lw⟩
  refine spec_bind (cover_loop x hx.u first (by rw [← hs]; omega) u lu) ?_
  rintro ⟨x', u'⟩ ⟨e', lu', hu⟩
  obtain rfl : x = x' := e'.symm
  refine spec_bind (whole_loop _ hx.whole p.t i (by rw [Nat.mul_comm _ i.val]; omega) sz.2.2.2.2.2.2.2.2.2 z _ hz w (lw.trans ht1)) ?_
  rintro ⟨x', w', y⟩ ⟨e', lw', h1, h2⟩
  obtain rfl : x = x' := e'.symm
  refine spec_bind (wipe_parts y) fun _ _ => spec_bind (Calls.Profile.bundles_spec p hp) fun k hk => ?_
  rw [Nat.mul_comm i.val, ← hk] at r5
  step as ⟨k1, hk1⟩
  refine spec_bind (Calls.Profile.bundles_spec p hp) fun k' hk' => ?_
  step as ⟨i1, hi1⟩
  have e12 : k'.val * i1.val = k.val * i.val + k.val := by rw [hk', hi1, hk, Nat.mul_succ]
  rw [← hk] at lmu r6
  step as ⟨k2, hk2⟩
  step as ⟨s, es, ls⟩
  rw [to_vec core.clone.CloneU32 fun _ => rfl, bind_tc_ok, View.vat w' p.t (by omega), bind_tc_ok, zeroize.Zeroizing.new, bind_tc_ok,
    View.vlend w' p.t (by omega), bind_tc_ok, uncurry_apply_pair]
  refine spec_bind defaultK_spec fun k0 _ => ?_
  step as ⟨bl, hbl⟩
  have ebl : bl.val = w'.val.take p.t.val := by rw [hbl, alloc.vec.Vec.set_val_eq, List.take_set_of_le le_rfl]
  have emu : s.val = (x.mu.data.val.drop (bundles p * i.val)).take (bundles p) := by
    rw [es, List.slice, hk2, hk1, e12, hk, Nat.add_sub_cancel_left]
  have zs : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by simp [zeros, bytes]; rfl
  obtain ⟨e, he, hturns⟩ := hp.turns_pow
  refine ⟨⟨?_, emu, ?_, rfl, zs⟩, zs, h1, lu', ⟨e, he, ?_, fun y hy => ?_⟩, by simp [ebl, lw'], .inl rfl⟩
  · refine List.ext_getElem (by simp [lu']) fun j a b => ?_
    have hj : j < 512 := by simpa using b
    rw [List.getElem_map, List.getElem_range, ← hfirst, ← hu j hj, bang (by omega)]
    simp [nats]
  · refine List.ext_getElem (by simp [ebl, elsK, lw']) fun j a b => ?_
    have hj : j < p.t.val := by simpa using b
    rw [List.getElem_map, List.getElem_range, ← h2 j hj, bang (by omega)]
    simp [elsK, ebl]
  · rw [← hturns]
    show s.val.length = bundles p
    simp at ls; omega
  · exact hx.mu.below nofun y (List.mem_of_mem_drop (List.mem_of_mem_take (emu ▸ (show y ∈ s.val from hy))))

end Refine.FrazilLarge.Stock
