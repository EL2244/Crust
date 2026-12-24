import Refine.SeedEngine.Proof.Draw.ShortStep
import Refine.SeedEngine.Proof.Draw.ShortFinish
/-! # Short regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {aes : Cipher} {P : Plan} {k : keys.Keys} {u : Use} {rid : Bytes} {these : List Bool}

theorem all_mem (all : alloc.vec.Vec Usize) {i : ℕ} (h : i < all.val.length) : (all.val[i]).val ∈ nats all.val :=
  List.mem_map_of_mem (List.getElem_mem _)

variable [Q : PrimeSums]
theorem rooms_spec (W : Words64) [Ext] {streams} (C : Ready P k u rid streams) (N : WideCalls aes P k u rid streams)
    (all : alloc.vec.Vec Usize) {a b} (hs : Spans P these (nats all.val) a b) :
    draw.short.draw_loop0 ⟨0#usize, all.len⟩ k P all (.new _) ⦃ plan sums => plan = P ∧ AllSummed aes P k streams all.val 0 0 1 1 0 sums.val ⦄ := by
  unfold draw.short.draw_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec draw.short.Sums) => s.val.length = j ∧
    ∀ i (h : i < s.val.length), Summed aes k streams (region P (all.val[i]!).val) 0 0 s.val[i]) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' s hj e ⟨l, p⟩
    have hj : j.val < all.val.length := by simpa using hj
    have := all.property
    simp only [draw.short.draw_loop0.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    have h1 := (hs.each r.val (hr ▸ all_mem all hj)).1
    step as ⟨G, hG⟩
    rw [region_eq h1] at hG
    have made : draw.short.room k G ⦃ Summed aes k streams G 0 0 ⦄ := by
      have hl := (C.ok.regions _ (region_mem h1)).2.1.2
      rcases or_assoc.2 (hs.units r.val (hr ▸ all_mem all hj)) with un | un
      · exact room_spec W C.fit G (hG ▸ un) (hG ▸ hl)
      · exact spec_mono (N.room G (hG ▸ region_mem h1) (hG ▸ un)) fun _ c => Summed.prime (hG ▸ un) c.1 c.2
    step with made as ⟨x, hx⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', l], fun i hi => ?_⟩
    simp only [hs', List.getElem_append]
    split
    · exact p i _
    · have : i = j.val := by simp [hs'] at hi; omega
      subst this
      rw [getElem!_pos all.val _ hj, ← hr, ← hG]
      simpa using hx
  · rintro it it' s e ⟨l, p⟩
    simp only [draw.short.draw_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using l, fun i hi => by simpa using p i hi⟩

theorem lower_all_spec [Ext] {streams} (N : WideCalls aes P k u rid streams) (all : alloc.vec.Vec Usize) {a b} (hs : Spans P these (nats all.val) a b)
    (sums : alloc.vec.Vec draw.short.Sums) {t c} (h : AllSummed aes P k streams all.val t c t 0 0 sums.val) :
    draw.short.draw_loop1_loop1 ⟨0#usize, all.len⟩ P all sums ⦃ plan sums' => plan = P ∧
      AllSummed aes P k streams all.val t c t 0 all.val.length sums'.val ⦄ := by
  unfold draw.short.draw_loop1_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec draw.short.Sums) => AllSummed aes P k streams all.val t c t 0 j s.val) _ _ _ _ (by simp) h ?_ ?_
  · rintro j it it' s hj e h
    have hj : j.val < all.val.length := by simpa using hj
    have hjs : j.val < s.val.length := h.1 ▸ hj
    simp only [draw.short.draw_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    have h1 := (hs.each r.val (hr ▸ all_mem all hj)).1
    step as ⟨G, hG⟩
    rw [region_eq h1] at hG
    have ha := h.at hjs
    have al : all.val[j.val]! = r := by rw [getElem!_pos all.val _ hj, hr]
    rw [al, ← hG] at ha
    step as ⟨x, back, ex, eb⟩
    subst ex
    have key : draw.short.lower G s.val[j.val] ⦃ Summed aes k streams G t 0 ⦄ := by
      rcases hs.units r.val (hr ▸ all_mem all hj) with u' | u' | u' <;> rw [← hG] at u'
      · exact spec_mono (lower_words_spec G _ u') fun _ e => e ▸ ha.word u'
      · have l := (ha.strings u').1
        refine spec_mono (lower_strings_spec G _ u' (by omega)) fun y ⟨o, _, l', p⟩ => ha.lower u' o l' fun w hw => ?_
        rw [p, p, if_pos hw, if_neg (by omega)]
        exact ⟨rfl, rfl⟩
      · exact spec_mono (N.lower G (hG ▸ region_mem h1) u' _ _ _ (ha.primes u')) fun _ c => Summed.prime u' (c.1 ▸ ha.own) c.2
    step with key as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    exact h.set (by rwa [al, ← hG])
  · rintro it it' s e h
    simp only [draw.short.draw_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h⟩
omit Q in
theorem lower_none_spec (all : alloc.vec.Vec Usize) (sums : alloc.vec.Vec draw.short.Sums) :
    draw.short.draw_loop1_loop1 ⟨0#usize, 0#usize⟩ P all sums ⦃ plan sums' => plan = P ∧ sums' = sums ⦄ := by
  unfold draw.short.draw_loop1_loop1
  refine index_loop _ (fun _ s => s = sums) _ _ _ _ le_rfl rfl (fun j _ _ _ hj => absurd hj (by simp)) ?_
  rintro it it' s e rfl
  simp only [draw.short.draw_loop1_loop1.body, e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩

omit Q in
theorem short_span_spec (W : Words64) : draw.short.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  have w : System.Platform.numBits = 64 := W
  unfold draw.short.SPAN
  step as ⟨r, hr⟩
  rw [hr]; simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]; decide
theorem all_sets_spec (W : Words64) [X : Ext] (A : Aes X aes) (streams : Slice (Array U8 64#usize)) (C : Ready P k u rid streams.val)
    (N : WideCalls aes P k u rid streams.val) (all : alloc.vec.Vec Usize) (hu : ∀ r ∈ nats all.val, (region P r).stream = u)
    (a b : Usize) (hs : Spans P these (nats all.val) a.val b.val) (weights : draw.short.Weights) (hw : Weighs k weights)
    (primes : alloc.vec.Vec U64)
    (hp : ∀ r ∈ nats all.val, (region P r).unit = .Prime → primes.val.length = k.sets.val.length ∧ Q.weights primes.val) (reader : long.Reader) (hr : Reads reader k.terms.long) (sums : alloc.vec.Vec draw.short.Sums)
    (x : zeroize.Zeroizing (alloc.vec.Vec U32)) (held : draw.short.Held) (hx : x.val.val.length = 1024)
    (hh : held.val.val.length = 2 * (b.val - a.val)) (h : AllSummed aes P k streams.val all.val 0 0 1 1 0 sums.val) :
    draw.short.draw_loop1 a b ⟨0#usize, k.sets.len⟩ k.terms k.me k.«name» k.pairs k.sets k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» P streams reader all weights
      primes sums x held ⦃ plan reader' sums' => plan = P ∧ Reads reader' k.terms.long ∧
        ∃ c t' c', AllSummed aes P k streams.val all.val k.sets.val.length c t' c' 0 sums'.val ⦄ := by
  have big := umax W
  obtain ⟨h5, h6, h7⟩ := hs.short
  unfold draw.short.draw_loop1
  refine index_loop _ (fun t (s : keys.Terms × Plan × long.Reader × alloc.vec.Vec draw.short.Sums × zeroize.Zeroizing (alloc.vec.Vec U32) ×
    draw.short.Held) => s.1 = k.terms ∧ s.2.1 = P ∧ Reads s.2.2.1 k.terms.long ∧ s.2.2.2.2.1.val.val.length = 1024 ∧
      s.2.2.2.2.2.val.val.length = 2 * (b.val - a.val) ∧
      AllSummed aes P k streams.val all.val t (t % 2 ^ 14) (t + 1) (t % 2 ^ 14 + 1) 0 s.2.2.2.1.val) _ _ _ _ (by simp) ⟨rfl, rfl, hr, hx, hh, by simpa using h⟩ ?_ ?_
  · rintro t it it' ⟨terms, plan, reader, sums, x, held⟩ ht e ⟨rfl, rfl, hr, hx, hh, h⟩
    have ht : t.val < k.sets.val.length := by simpa using ht
    have hts : t.val < streams.val.length := C.length ▸ ht
    have := sets_lt C.fit
    dsimp only at hr hx hh h
    simp only [draw.short.draw_loop1.body, e, bind_tc_ok]
    step as ⟨U, hU⟩
    step as ⟨key, hk⟩
    subst hU
    step with (hw t.val ht).2 as ⟨y, hy⟩
    step as ⟨n, hn⟩
    refine spec_bind (pour_spec W A hr key a n held (by omega) (I := HeldUp (longTape aes k.terms.long (bytes key.val)) a.val n.val)
      ⟨hn ▸ hh, by simp⟩ _ (held_keeps _ _ _)) ?_
    rintro ⟨reader', held'⟩ ⟨hr', hh'⟩
    rw [hn] at hh'
    refine spec_bind (add_set_spec W A C N all hu a hs weights hw primes hp t ht key (by rw [hk, keyAt, getElem!_pos]) y hy sums x held'
      (Nat.mod_lt _ (by norm_num)) hx hh' h) ?_
    rintro ⟨terms, plan, sums', x', held''⟩ ⟨rfl, rfl, hx', lh, h'⟩
    step as ⟨i3, e3⟩
    step with short_span_spec W as ⟨i4, e4⟩
    step as ⟨m, hm⟩
    have hm : m = true ↔ (t.val + 1) % 2 ^ 14 = 0 := by rw [hm, e3, e4]
    by_cases q : m = true
    · rw [if_pos q, bind_tc_ok]
      refine spec_bind (lower_all_spec N all hs sums' (h'.done _ _)) ?_
      rintro ⟨plan', sums''⟩ ⟨rfl, h''⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hr', hx', lh, by rw [hm.1 q]; exact h''.done _ _⟩
    · rw [if_neg q, bind_tc_ok]
      refine spec_bind (lower_none_spec all sums') ?_
      rintro ⟨plan', sums''⟩ ⟨rfl, rfl⟩
      have : (t.val + 1) % 2 ^ 14 = t.val % 2 ^ 14 + 1 := by have := mt hm.2 q; omega
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hr', hx', lh, by rw [this]; exact h'.done _ _⟩
  · rintro it it' ⟨terms, plan, reader, sums, x, held⟩ e ⟨rfl, rfl, hr, hx, hh, h⟩
    simp only [draw.short.draw_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hr, _, _, _, by simpa using h⟩

theorem finish_all_spec (W : Words64) [Ext] {streams} (C : Ready P k u rid streams) (N : WideCalls aes P k u rid streams)
    (all : alloc.vec.Vec Usize) {a b}
    (hs : Spans P these (nats all.val) a b) (wires : Slice (alloc.vec.Vec Usize)) (hl : wires.val.length = P.regions.val.length)
    (hw : ∀ r ∈ nats all.val, (region P r).stream = u ∧ nats (wires.val[r]!).val = wiresOf P r) (sums : alloc.vec.Vec draw.short.Sums)
    {c t' c'} (ha : AllSummed aes P k streams all.val k.sets.val.length c t' c' 0 sums.val) {s x} (h : Stands P s x) :
    draw.short.draw_loop2 ⟨0#usize, all.len⟩ P wires s all sums ⦃ s' => Stands P s' (drawnOn aes P k rid (· ∈ nats all.val) x) ⦄ := by
  unfold draw.short.draw_loop2
  refine index_loop _ (fun j s => Stands P s (drawnOn aes P k rid (· ∈ (nats all.val).take j) x)) _ _ _ _ (by simp)
    (by simpa [drawnOn_none] using h) ?_ ?_
  · rintro j it it' s hj e h
    have hj : j.val < all.val.length := by simpa using hj
    have hjs : j.val < sums.val.length := ha.1 ▸ hj
    simp only [draw.short.draw_loop2.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    have m := hr ▸ all_mem all hj
    obtain ⟨h1, -, h2, -, -, h3⟩ := hs.each r.val m
    step as ⟨G, hG⟩
    step as ⟨r', hr'⟩
    obtain rfl : r' = r := hr'.trans hr.symm
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    have hy' := ha.2 j.val hjs
    rw [if_neg (by omega), getElem!_pos all.val _ hj, ← hr, ← hy] at hy'
    rw [hG, region_eq h1]
    refine spec_bind (finish_spec W C N h1 (hs.units _ m) (hw _ m).1 h2 h3 _ (by rw [deref_val, hv, ← (hw _ m).2, getElem!_pos]) y hy' h) fun s' h' => ?_
    rw [drawnOn_twice] at h'
    refine (spec_ok _).2 ⟨_, rfl, drawnOn_congr h' fun n _ => ?_⟩
    rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem (by simpa using hj)]
    simp [nats, hr]
  · rintro it it' s e h
    simp only [draw.short.draw_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem short_draw_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {P k u rid} (streams : Slice (Array U8 64#usize))
    (C : Ready P k u rid streams.val) (N : WideCalls aes P k u rid streams.val) (all : alloc.vec.Vec Usize) (a b : Usize) {these} (hs : Spans P these (nats all.val) a.val b.val)
    (wires : Slice (alloc.vec.Vec Usize)) (hl : wires.val.length = P.regions.val.length)
    (hw : ∀ r ∈ nats all.val, (region P r).stream = u ∧ nats (wires.val[r]!).val = wiresOf P r)
    (reader : long.Reader) (hr : Reads reader k.terms.long) {s x} (h : Stands P s x) :
    draw.short.draw k P (all, a, b) wires streams reader s ⦃ reader' s' => Reads reader' k.terms.long ∧
      Stands P s' (drawnOn aes P k rid (· ∈ nats all.val) x) ⦄ := by
  have big := umax W
  obtain ⟨h5, h6, h7⟩ := hs.short
  have blocks : draw.short.BLOCKS.val = 256 := by unfold draw.short.BLOCKS; rfl
  unfold draw.short.draw
  dsimp only
  refine spec_bind (weights_new_spec W C.fit) fun weights hw' => ?_
  refine spec_bind (primes_spec N _ fun r m => (hs.each r (by simpa using m)).1) fun primes hp => ?_
  rw [deref_val] at hp
  refine spec_bind (rooms_spec W C N all hs) ?_
  rintro ⟨plan, sums⟩ ⟨rfl, ha⟩
  step as ⟨i1, e1⟩
  step with fromElem_spec as ⟨v, hv⟩
  step as ⟨y, hy⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step with fromElem_spec as ⟨v1, hv1⟩
  step as ⟨z, hz⟩
  refine spec_bind (all_sets_spec W A streams C N all (fun r m => (hw r m).1) a b hs weights hw' primes hp reader hr sums y z (by rw [hy, hv, List.length_replicate, e1, blocks])
    (by rw [hz, hv1, List.length_replicate, e3, e2]) ha) ?_
  rintro ⟨plan, reader', sums'⟩ ⟨rfl, hr', c, t', c', ha'⟩
  refine spec_bind (finish_all_spec W C N all hs wires hl hw sums' ha' h) fun s' h' => (spec_ok _).2 ⟨hr', h'⟩

end Refine.SeedEngine.Batch.Proof.Draw
