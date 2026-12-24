import Refine.OutsideTables.Proof.Values.Vectors
/-! # Names, streams and the oracle G -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)

theorem index_bytes (x : Usize) (y : Usize) (h : y.val = x.val >>> 8) : [byte (UScalar.cast .U8 x), byte (UScalar.cast .U8 y)] = le 2 x.val := by
  rw [le_succ, ← Nat.shiftRight_eq_div_pow x.val 8, ← h, ← low_byte y]
  congr 1
  exact Fin.ext (UScalar.cast_val_eq _ _)
theorem title_spec (x) : view.Name.bytes x ⦃ r => bytes r.val = (item x).title ⦄ := by
  unfold view.Name.bytes
  step as ⟨s, back, es, ls, eb⟩
  step as ⟨t, et⟩
  step as ⟨u, eu⟩
  step as ⟨i, ei⟩
  step as ⟨j, ej, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨k, ek⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb'⟩
  step as ⟨c, ec⟩
  have l : x.rid.val.length = 64 := x.rid.property
  rw [Item.title, item, ← index_bytes x.index j ej, le_one, ec, eb', ea, ← ei, ← ek]
  simp only [Array.set_val_eq, eb, eu, et, Array.val_to_slice, Array.repeat_val, List.setSlice!, List.take_zero, List.nil_append,
    List.length_replicate, l]
  rw [List.take_of_length_le (by simp [l])]
  simp [l]
theorem short_at (x) : view.Name.short x ⦃ r => bytes r.val = (item x).short ⦄ := by
  unfold view.Name.short
  step as ⟨s, back, es, ls, eb⟩
  step as ⟨t, et, lt⟩
  step as ⟨u, eu⟩
  step as ⟨i, ei⟩
  step as ⟨j, ej, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨k, ek⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb'⟩
  have l : t.val.length = 8 := by simpa using lt
  rw [Item.short, item, ← index_bytes x.index j ej, eb', ea, ← ei, ← ek, ← bytes_take]
  simp only [Array.set_val_eq, eb, eu, Array.repeat_val, List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, l]
  rw [List.take_of_length_le (by simp [l]), show x.rid.val.take 8 = t.val by simp [et, List.slice]]
  simp [l]
theorem item_injective : Function.Injective item := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [item, Item.mk.injEq, bytes_inj] at h
  rw [Aeneas.Std.Array.ext _ _ h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2]
theorem tail_bytes (v : U8) (a j : Usize) : bytes [v, UScalar.cast .U8 a, UScalar.cast .U8 j] = le 1 v.val ++ le 1 a.val ++ le 1 j.val := by
  rw [← low_byte, ← low_byte, le_one]; rfl
theorem stream_at (key : Array U8 32#usize) (z) (v : U8) (a j : Usize) :
    streams.stream key z v a j ⦃ r => Gives r (stream (bytes key.val) (home z) v.val a.val j.val) 0 ⦄ := by
  unfold streams.stream
  cases z with
  | Hand x =>
    simp only [lift, bind_tc_ok]
    refine spec_bind (title_spec x) fun t ht => spec_mono (prf_spec key _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
    convert hr using 2
    simp [joined, Rust.parts, ht, tail_bytes, stream, home, -bytes_cons]
  | Enrol kid S =>
    simp only [lift, bind_tc_ok]
    refine spec_mono (prf_spec key _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
    convert hr using 2
    simp [joined, Rust.parts, tail_bytes, u64_to_le, stream, home, -bytes_cons]
theorem mac_at (key : Array U8 32#usize) (s) (x : Slice U8) (d : Digest) (a j : Usize) (hs : Label s) :
    streams.mac key (toStr s) x d a j ⦃ r => bytes r.val = mac (bytes key.val) s (bytes x.val ++ bytes d.val) a.val j.val ⦄ := by
  simp only [streams.mac, lift, bind_tc_ok]
  refine spec_mono (SeedEngine.Proof.short_spec key s _ hs) fun r hr => ?_
  rw [hr, mac, ← low_byte, ← low_byte]
  simp [joined, Rust.parts]

theorem drawP_some {t n i y} (e : drawP t n i = some y) : ∃ l, Large.manyBelowP t n i = some (l, y.2) ∧ y.1 = cast l := by
  obtain ⟨⟨l, j⟩, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨l, a, rfl⟩
theorem drawQ_some {t n i y} (e : drawQ t n i = some y) : ∃ l, manyBelowQ t n i = some (l, y.2) ∧ y.1 = cast l := by
  obtain ⟨⟨l, j⟩, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨l, a, rfl⟩
theorem mix_p_at {st t i} (g : Gives st t i) (x : Slice U64) (add : Bool) {v y} (hx : Holds x.val.length x.val v)
    (e : drawP t x.val.length i = some y) : streams.mix_p st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄ := by
  obtain ⟨l, e, ey⟩ := drawP_some e
  have len := (manyWide_far e).1
  unfold streams.mix_p streams.mix_p_loop
  refine write_loop (ρ := IsP) (fun z : mldsa.keccak.Stream × Slice U64 => z.2.val)
    (fun k z => ∃ j, Gives z.1 t j ∧ Large.manyBelowP t (x.val.length - k) j = some (l.drop k, y.2)) 0 v (v + signed add y.1) _ _ _ _ (by simp)
    (holdsP.1 hx) ⟨i, g, e⟩ ?_ ?_
  · rintro k it it' ⟨s, z⟩ hi hb en ⟨j, g, m⟩ _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : k.val < x.val.length := by simpa using hb
    rw [show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega] at m
    obtain ⟨u, j', l', el, a, m⟩ := manyWide_cons m
    rw [List.drop_eq_getElem_cons (by omega), List.cons.injEq] at el
    simp only [streams.mix_p_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (drawP_spec s g a) ?_
    rintro ⟨r, s'⟩ ⟨er, g'⟩
    have hr : IsP r (y.1 k.val) := by
      rw [ey, cast, getElem!_pos l _ (by omega), el.1]; exact isP_of_val er (belowP_far a).1
    refine spec_bind (Pₘ := fun w => IsP w ((v + signed add y.1) k.val)) ?_ fun w hw => ?_
    · cases add
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨c, ec⟩
        exact spec_mono (subP c r (ec ▸ h) hr) fun _ a => by simpa [signed, sub_eq_add_neg] using a
      · simp only [if_true]
        step as ⟨c, ec⟩
        exact addP c r (ec ▸ h) hr
    step as ⟨z', ez⟩
    exact ⟨_, w, rfl, by simp [ez], hw, j', g', el.2 ▸ m⟩
  · rintro it it' ⟨s, z⟩ en ⟨j, g, m⟩ h
    simp only [streams.mix_p_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    simp only [Slice.len_val, Slice.length, Nat.sub_self, Large.manyBelowP, Option.some.injEq, Prod.mk.injEq] at m h
    exact (spec_ok _).2 ⟨_, rfl, holdsP.2 (patch_all h), m.2 ▸ g⟩
theorem mix_k_each {st t i n} (g : Gives st t i) (x : Slice seed_engine.k.K) {v} (hx : Each IsK n x.val v) :
    streams.mix_k st x ⦃ st' r => Each IsK n r.val (v + drawK t i) ∧ Gives st' t (i + 32 * n) ⦄ := by
  obtain rfl := hx.1
  unfold streams.mix_k streams.mix_k_loop
  refine write_loop (ρ := IsK) (fun z : mldsa.keccak.Stream × Slice seed_engine.k.K => z.2.val)
    (fun k z => Gives z.1 t (i + 32 * k)) 0 v (v + drawK t i) _ _ _ _ (by simp) hx g ?_ ?_
  · rintro k it it' ⟨s, z⟩ hi hb en g _ h
    simp only [Nat.zero_add] at hi h ⊢
    simp only [streams.mix_k_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, ec⟩
    refine spec_bind (drawK_spec s g) ?_
    rintro ⟨r, s'⟩ ⟨er, g'⟩
    step as ⟨w, hw⟩
    step as ⟨z', ez⟩
    exact ⟨_, w, rfl, by simp [ez], by rw [IsK, hw, ec, h, er]; rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc]⟩
  · rintro it it' ⟨s, z⟩ en g h
    simp only [streams.mix_k_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (by simpa using h), by simpa using g⟩
theorem mix_k_at {st t i} (g : Gives st t i) (x : Slice seed_engine.k.K) : streams.mix_k st x ⦃ st' r =>
    elsK r.val = (elsK x.val).mapIdx (fun c y => y + drawK t i c) ∧ Gives st' t (i + 32 * x.val.length) ⦄ := by
  refine spec_mono (mix_k_each g x (each_self _)) fun ⟨s, r⟩ ⟨h, g⟩ => ⟨?_, g⟩
  rw [holdsK.2 h]
  exact List.ext_getElem (by simp [elsK]) fun c h1 h2 => by
    have : c < x.val.length := by simpa using h1
    simp [elsK, List.getD_eq_getElem?_getD, this]
/-- The residues of a stream. -/
theorem residues_at {st t i} (g : Gives st t i) (x : Slice U32) {y} (e : drawQ t x.val.length i = some y) :
    seed_engine.hash.residues st x ⦃ st' r => Holds x.val.length r.val y.1 ∧ Gives st' t y.2 ⦄ := by
  obtain ⟨l, e, ey⟩ := drawQ_some e
  exact spec_mono (SeedEngine.Proof.residues_spec st x g e) fun ⟨s, r⟩ ⟨h, g⟩ => ⟨ey ▸ holds_cast h (many_lt e).1 (many_lt e).2, g⟩
theorem mix_q_at {st t i} (g : Gives st t i) (x : Slice U32) (add : Bool) {v y} (hx : Holds x.val.length x.val v)
    (e : drawQ t x.val.length i = some y) : streams.mix_q st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄ := by
  unfold streams.mix_q streams.mix_q_loop
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 x.len rfl as ⟨z, ez, lz⟩
  step as ⟨w, ew⟩
  simp only [unwipe, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (lend _) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  have ls : s.val.length = x.val.length := by simp [es, ew, ez]
  refine spec_bind (residues_at g s (ls ▸ e)) ?_
  rintro ⟨st', r⟩ ⟨hr, g'⟩
  replace hr : Each IsQ x.val.length (back r).val y.1 := by rw [eb, ← ls]; exact holdsQ.1 hr
  simp only [uncurry_apply_pair]
  refine spec_bind (write_loop (ρ := IsQ) (fun z : Slice U32 => z.val) (fun _ _ => True) 0 v (v + signed add y.1) _
    (fun r => Holds x.val.length r.val (v + signed add y.1)) _ _ (by simp) (holdsQ.1 hx) trivial ?_ ?_) fun r h => (spec_ok _).2 ⟨h, g'⟩
  · rintro k it it' z hi hb en - _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : k.val < (back r).val.length := by rw [hr.1]; simpa using hb
    simp only [streams.mix_q_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun w => IsQ w ((v + signed add y.1) k.val)) ?_ fun w hw => ?_
    · cases add
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨c, ec⟩
        step as ⟨u, eu⟩
        subst eu
        step as ⟨d, ed⟩
        exact spec_mono (subQ_spec c d (ec ▸ h) (ed ▸ hr.2 _ hb)) fun _ a => by simpa [signed, sub_eq_add_neg] using a
      · simp only [if_true]
        step as ⟨c, ec⟩
        step as ⟨u, eu⟩
        subst eu
        step as ⟨d, ed⟩
        exact addQ_spec c d (ec ▸ h) (ed ▸ hr.2 _ hb)
    step as ⟨z', ez⟩
    exact ⟨z', w, rfl, by simp [ez], hw⟩
  · rintro it it' z en - h
    simp only [streams.mix_q_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holdsQ.2 (patch_all (by simpa using h))⟩

theorem tokens_at (key : Array U8 32#usize) (x) (a j : Usize) (without) (u : Slice U64) (k : Slice seed_engine.k.K) {v y : Vals}
    (hu : Holds 6 u.val v.1) (hk : elsK k.val = [v.2 0, v.2 1]) (e : tokenOf (bytes key.val) (item x) a.val j.val = some y) :
    streams.tokens key x (a, j) without u k ⦃ u' k' => Holds 6 u'.val (v + y).1 ∧ elsK k'.val = [(v + y).2 0, (v + y).2 1] ⦄ := by
  obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have lu := Holds.length hu
  unfold streams.tokens streams.tokens_loop rule.TOKEN_ATTEMPT
  step as ⟨m, _⟩
  simp only [holds_eq, bind_tc_ok, if_true, uncurry_apply_pair]
  refine spec_bind (stream_at key _ _ a j) fun s g => ?_
  rw [show streams.TOKEN.val = 6 by simp [streams.TOKEN]] at g
  refine spec_bind (mix_p_at g u true (y := d) (by rw [lu]; exact hu) (by rw [lu]; exact e')) ?_
  rintro ⟨_, u'⟩ ⟨hu', -⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (write_loop (ρ := IsK) (n := 2) (fun z : Slice seed_engine.k.K => z.val) (fun _ _ => True) 0 v.2
    (fun b => v.2 b + drawK (stream (bytes key.val) (.hand (item x)) (7 + b) a.val j.val) 0 0) _
    (fun r => Each IsK 2 r.val fun b => v.2 b + drawK (stream (bytes key.val) (.hand (item x)) (7 + b) a.val j.val) 0 0) _ _ (by simp)
    (holdsK.1 (by simpa [List.range_succ] using hk)) trivial ?_ ?_) fun r h => (spec_ok _).2
      ⟨by rw [lu] at hu'; exact hu', by simpa [List.range_succ] using holdsK.2 h⟩
  · rintro b it it' z hi hb en - lz h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : b.val < 2 := by simpa using hb
    simp only [streams.tokens_loop.body, en, bind_tc_ok, uncurry_apply_pair, rule.TOKEN_MARK]
    step as ⟨m, _⟩
    simp only [holds_eq, bind_tc_ok, if_true]
    step as ⟨mark, em⟩
    have em : mark.val = 7 + b.val := by
      rw [em]; simp only [streams.TOKENS]
      rcases (by omega : b.val = 0 ∨ b.val = 1) with c | c <;> simp [c]
    refine spec_bind (stream_at key _ mark a j) fun s g => ?_
    step as ⟨c, ec⟩
    step as ⟨t, back, et, lt, eb⟩
    have ht : Each IsK 1 t.val fun _ => v.2 b.val := ⟨by simp [lt, ec], fun i hi' => by
      obtain rfl : i = 0 := by simp [lt, ec] at hi'; omega
      simpa [et, List.slice] using h⟩
    refine spec_bind (mix_k_each g t ht) ?_
    rintro ⟨_, t'⟩ ⟨ht', -⟩
    obtain ⟨w, ew⟩ := List.length_eq_one_iff.1 ht'.1
    refine (spec_ok _).2 ⟨back t', w, rfl, ?_, ?_⟩
    · rw [eb, ew, Slice.setSlice!_val, List.setSlice!, List.set_eq_take_append_cons_drop, if_pos hi]
      simp [show 1 ≤ z.val.length - b.val by omega]
    · have := ht'.2 0 (by simp [ew])
      simp only [ew, List.getElem_cons_zero] at this
      rw [IsK, this, em]; simp [home]
  · rintro it it' z en - h
    simp only [streams.tokens_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (by simpa using h)⟩
theorem streams_all : Streams := fun _ => ⟨⟨item_injective, fun x => ⟨title_spec x, short_at x⟩⟩, stream_at,
  fun _ _ _ add g => ⟨fun x _ _ => mix_p_at g x add, mix_k_at g, fun x _ _ => mix_q_at g x add⟩,
  fun key x a j w u k _ _ => tokens_at key x a j w u k, mac_at⟩

/-! ## The oracle G -/
theorem pBytes_holds {n : ℕ} {l : List U64} {x : ℕ → Fp} (h : Holds n l x) : pack 49 (nats l) = pBytes ((List.range n).map x) := by
  rw [h, pBytes, List.map_map]; rfl
theorem oracle_at (s) (hs : Label s) (kid : Digest) (x) (a : Usize) (b : Slice U8) :
    streams.oracle (toStr s) kid x a b ⦃ r => Gives r (G (bytes kid.val) (item x) a.val s (bytes b.val)) 0 ⦄ := by
  simp only [streams.oracle, lift, bind_tc_ok]
  refine spec_bind (title_spec x) fun t ht => spec_mono (oracle_spec s _ hs) fun r hr => ?_
  convert hr using 2
  rw [G, ← low_byte]
  simp [joined, Rust.parts, ht]
theorem input_at (W : Words64) (u : Slice U64) (k : Slice seed_engine.k.K) {l : Lens} {v : Vals} (hu : Holds l.1 u.val v.1)
    (hk : Each IsK l.2 k.val v.2) (a : l.1 ≤ 6) (b : l.2 ≤ 1) : streams.bytes u k ⦃ r => bytes r.val.val = valBytes l v ⦄ := by
  have M := umax W; have lu := Holds.length hu
  unfold streams.bytes streams.bytes_loop
  step as ⟨o, eo⟩
  simp only [unwipe, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (putP_spec W _ u (by simp [eo]) (by omega) (Holds.lt hu)) fun w hw => ?_
  simp only [eo, with_capacity_val, bytes_nil, List.nil_append, pBytes_holds hu] at hw
  refine index_loop _ (fun i (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes o.val.val = valBytes (l.1, i) v) _ _ _ _ (by simp)
    (by simpa [valBytes] using hw) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < k.val.length := by simpa using hi
    have lo : o.val.val.length = (l.1 * 49 + 7) / 8 + 32 * i.val := by
      simpa [valBytes, pBytes, pack_length', List.length_flatMap, kBytes, mul_comm] using congrArg List.length h
    have := hk.1
    simp only [streams.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, unwipe]
    step as ⟨c, ec⟩
    step as ⟨z, ez⟩
    exact ⟨_, rfl, by rw [ez, h, ec, hk.2 _ hi]; simp [valBytes, List.range_succ]⟩
  · intro it it' o e h
    simp only [streams.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hk.1] using h⟩
theorem two {T : Type} (u v : T) (b : Usize) (hb : b.val < 2) :
    (Array.make 2#usize [u, v]).index_usize b ⦃ s => s = if b.val = 0 then u else v ⦄ := by
  step as ⟨s, es⟩
  rcases (by omega : b.val = 0 ∨ b.val = 1) with c | c <;> simp [es, c]
theorem oracles_all : Oracles := by
  intro W kid x a
  refine ⟨fun b κ hb => ?_, fun seed => ?_, fun u κ hu => ⟨?_, fun k w => ?_⟩⟩
  · simp only [streams.show, lift, bind_tc_ok]
    refine spec_bind (two _ _ b hb) fun s es => ?_
    rw [← apply_ite toStr] at es
    refine spec_bind (input_at W _ _ (l := (0, 1)) (v := (0, fun _ => elK κ)) rfl ⟨rfl, fun i hi => ?_⟩ (by simp) (by simp)) fun z hz => ?_
    · obtain rfl : i = 0 := by simpa using hi
      simp
    step as ⟨v, ev⟩
    refine spec_bind (es ▸ oracle_at _ (by split <;> constructor <;> decide +kernel) kid x a _) fun t g => ?_
    refine spec_bind (squeeze_array t _ g) fun ⟨_, y⟩ h => (spec_ok _).2 ?_
    rw [showing, ← show valBytes (0, 1) (0, fun _ => elK κ) = kBytes (elK κ) by simp [valBytes, pBytes, pack, le], ← hz, ← ev]
    simpa using h.1
  · simp only [streams.commit, lift, bind_tc_ok]
    exact spec_bind (oracle_at _ (by constructor <;> decide +kernel) kid x a _) fun t g =>
      spec_bind (squeeze_array t _ g) fun ⟨_, y⟩ h => (spec_ok _).2 h.1
  · simp only [streams.wrap, lift, bind_tc_ok]
    refine spec_bind (input_at W u _ (l := (6, 0)) (v := (κ, 0)) hu ⟨rfl, fun i hi => absurd hi (by simp)⟩ (by simp) (by simp)) fun z hz => ?_
    step as ⟨v, ev⟩
    refine spec_mono (oracle_at _ (by constructor <;> decide +kernel) kid x a _) fun t g => ?_
    rwa [deref_val, ev, hz] at g
  · simp only [streams.cover, rule.BOTH_TOKENS]
    step as ⟨m, _⟩
    simp only [holds_eq, lift, bind_tc_ok, if_true]
    refine spec_bind (input_at W u _ (l := (6, 1)) (v := (κ, fun _ => elK k)) hu ⟨rfl, fun i hi => ?_⟩ (by simp) (by simp)) fun z hz => ?_
    · obtain rfl : i = 0 := by simpa using hi
      simp
    step as ⟨v, ev⟩
    refine spec_mono (oracle_at _ (by constructor <;> decide +kernel) kid x a _) fun t g => ?_
    rwa [deref_val, ev, hz] at g

end Refine.OutsideTables.Proof
