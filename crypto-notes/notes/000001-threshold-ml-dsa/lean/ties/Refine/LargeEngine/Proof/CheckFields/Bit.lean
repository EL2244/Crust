import Refine.LargeEngine.Proof.CheckFields.BitSums
import Refine.LargeEngine.Proof.Calls.Planes
/-! # Groups and turns in the check ring of bits -/
noncomputable section
namespace Refine.LargeEngine.Proof.Fields
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open seed_engine (k.K k.Wide)
open OnBit (R Is val is_at)
open base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64

/-- Eight planes that show the points of g, and their turns. -/
abbrev GroupK (a : Array k.K 8#usize) (g : Grid) : Prop := ∀ c < 8, Shows .Bit g.count (a.val[c]!).val (g.val c)
abbrev Block := Array (Array (Array U64 9#usize) 8#usize) 8#usize
theorem whole_K {a : Array k.K 8#usize} {g : Grid} (h : GroupK a g) : TenK a (tensor .Bit g) :=
  fun c hc => isChk_of_shows bitHuge (h c hc) (by simp [degreeOf, per])
theorem see_zeros_at (N : Usize) (t : ℕ) : see .Bit (Array.repeat N 0#u64).val t = 0 := by rw [Array.repeat_val, see_zeros rfl]

theorem product_K (a : Array k.K 8#usize) (b : Block) (o : Array k.K 8#usize) (g h : Grid) (ha : GroupK a g) (hb : ∀ c < 8, Turn h c b.val[c]!)
    (hh : h.count = g.count) : product a b o ⦃ r => GroupK r (g.mul .Bit h) ⦄ := by
  unfold product product_loop
  refine index_loop _ (fun n (r : Array k.K 8#usize) => ∀ d < 8, ∀ t < 256, see .Bit (r.val[d]!).val t =
    ∑ c ∈ range n, see .Bit (a.val[c]!).val t * see .Bit ((b.val[c]!).val[d]!).val t) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro d hd t _
    rw [repeat_at _ _ hd, see_zero_K]; rfl
  · intro c it it' s hc e hs
    simp only [product_loop.body, e, bind_tc_ok]
    exact spec_bind (Turns.array_at a c hc) fun u hu => spec_bind (Turns.array_at b c hc) fun v hv => spec_bind (add_and_spec s u v)
      fun s' hs' => (spec_ok _).2 ⟨s', rfl, fun d hd t ht => by rw [hs' d hd t ht, hs d hd t ht, sum_range_succ, hu, hv]⟩
  · intro it it' s e hs
    simp only [product_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, fun d hd => ⟨OnBit.reduced _, fun t ht => ?_⟩⟩
    have ht : t < 256 := by simpa [per] using ht
    rw [hs d hd t ht]
    have (c : ℕ) (hc : c ∈ range 8) : see .Bit (a.val[c]!).val t * see .Bit ((b.val[c]!).val[d]!).val t =
        if t < g.count then (turned .Bit h c d t : R) * g.val c t else 0 := by
      rw [(ha c (mem_range.1 hc)).2 t (by simpa [per] using ht), (hb c (mem_range.1 hc) d hd).2 t (by simp [per]; omega), hh]
      split
      exacts [mul_comm _ _, zero_mul _]
    refine (sum_congr rfl this).trans ?_
    show _ = if t < g.count then ((coord .Bit (g.point .Bit 0 t * h.point .Bit 0 t) d : ℤ) : R) else 0
    split
    · rw [mul_comm (g.point _ _ _), point_zero g, coord_turns]; rfl
    · exact sum_const_zero
theorem windows {u : Array (Array U64 9#usize) 8#usize} {h : Grid} {c : ℕ} (hu : Turn h c u) {i p : ℕ} (hp : p = 128 ∨ p = 256) (hh : h.count = 2 * p)
    (hi : i ≤ p) {d : ℕ} (hd : d < 8) (t : ℕ) :
    (if t < p then see .Bit (u.val[d]!).val (i + t) else 0) = if t < p then (turned .Bit h c d (i + t) : R) else 0 :=
  if_ctx_congr Iff.rfl (fun c => shows_at (hu d hd) (by omega) (by simp [per]; omega)) fun _ => rfl
theorem add_run_K (a : Array k.K 8#usize) (f : Ten .Bit) (u : Block) (h : Grid) (i p : Usize) (b : Element) (v : ℕ → ℤ) (ha : TenK a f)
    (hu : ∀ c < 8, Turn h c u.val[c]!) (hp : p.val = 128 ∨ p.val = 256) (hh : h.count = 2 * p.val) (hi : i.val ≤ p.val) (hb : AreValues .Bit b v) :
    add_run a u i p b ⦃ r => TenK r (f + tensor .Bit ((h.part i.val p.val).times .Bit (elem .Bit v))) ⦄ := by
  unfold add_run add_run_loop
  refine index_loop _ (fun n (r : Array k.K 8#usize) => ∀ d < 8, ∀ t < 256, see .Bit (r.val[d]!).val t = see .Bit (a.val[d]!).val t +
    ∑ c ∈ range n, (if t < p.val then (turned .Bit h c d (i.val + t) : R) else 0) * v c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' s hc e hs
    simp only [add_run_loop.body, e, bind_tc_ok]
    refine spec_bind (Turns.array_at u c hc) fun x hx => spec_bind (Turns.array_at b c hc) fun w hw => spec_bind (all_spec w) fun m hm =>
      spec_bind (add_windows_spec s x i p m _ hp hi hm) fun s' hs' => (spec_ok _).2 ⟨s', rfl, fun d hd t ht => ?_⟩
    rw [hs' d hd t ht, hs d hd t ht, sum_range_succ, windows (hx ▸ hu _ hc) hp hh hi hd, hw, (hb _ hc).2, add_assoc]
  · intro it it' s e hs
    simp only [add_run_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, fun d hd => isChk_of_coef bitHuge (OnBit.reduced _) fun t ht => ?_⟩
    rw [hs d hd t ht, Pi.add_apply, coef_add bitHuge, see_of_isChk bitHuge (ha d hd) ht, coef_tensor bitHuge _ _ ht]
    refine congrArg _ ?_
    show _ = if t < p.val then ((coord .Bit ((h.part i.val p.val).point .Bit 0 t * elem .Bit v) d : ℤ) : R) else 0
    split
    · rw [coord_turns]; rfl
    · simp
theorem run_at_K (u : Block) (h : Grid) (i p : Usize) (hu : Turn h 0 u.val[0]!) (hp : p.val = 128 ∨ p.val = 256) (hh : h.count = 2 * p.val)
    (hi : i.val ≤ p.val) : run_at u i p ⦃ r => TenK r (tensor .Bit (h.part i.val p.val)) ⦄ := by
  unfold run_at run_at_loop
  refine eight_loop _ (fun d v => OneK v (tensor .Bit (h.part i.val p.val) d)) _ ?_ fun it it' x e => by simp [run_at_loop.body, e]
  intro d it it' x hd e _
  simp only [run_at_loop.body, e, bind_tc_ok]
  refine spec_bind (Turns.array_at u 0#usize (by simp)) fun y hy => spec_bind (Turns.array_at y d hd) fun z hz =>
    spec_bind (window_spec z i p hp hi) fun w hw => spec_bind (put_spec x d w hd) fun _ e =>
      (spec_ok _).2 ⟨w, isChk_of_coef bitHuge (OnBit.reduced _) fun t ht => ?_, by rw [e]⟩
  rw [hw t ht, coef_tensor bitHuge _ _ ht, hz, hy]
  exact (windows hu hp hh hi hd t).trans (if_ctx_congr Iff.rfl (fun _ => turned_zero h hd _) fun _ => rfl)

/-- A loop that writes plane c of the first turn in turn c. -/
theorem first_loop (body : Span × Block → Result (ControlFlow (Span × Block) Block)) (P : ℕ → Array U64 9#usize → Prop)
    (hs : ∀ (c : Usize) it it' (x : Block), c.val < 8 → nextOf it = ok (some c, it') → (x.val[0]!).val[c.val]! = Array.repeat 9#usize 0#u64 →
      body (it, x) ⦃ r => ∃ y v, r = .cont (it', y) ∧ P c.val v ∧ (y.val[0]!).val = (x.val[0]!).val.set c.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, 8#usize⟩, Array.repeat 8#usize (Array.repeat 8#usize (Array.repeat 9#usize 0#u64))) ⦃ r =>
      ∀ c < 8, P c (r.val[0]!).val[c]! ⦄ := by
  refine index_loop body (fun n x => ∀ c < 8, if c < n then P c (x.val[0]!).val[c]! else (x.val[0]!).val[c]! = Array.repeat 9#usize 0#u64)
    _ _ _ _ (by simp) (fun c hc => ?_) ?_ fun it it' x e h => spec_mono (hd it it' x e) fun _ e => ⟨x, e, fun c hc => (if_pos hc).mp (h c hc)⟩
  · rw [if_neg (by simp), repeat_at _ _ (by simp), repeat_at _ _ hc]
  · intro c it it' x hc e h
    refine spec_mono (hs c it it' x hc e ((if_neg (lt_irrefl _)).mp (h _ hc))) ?_
    rintro _ ⟨y, v, rfl, hv, hy⟩
    refine ⟨y, rfl, fun d hd => ?_⟩
    rw [hy, Turns.get_set _ _ _ (by simpa using hc)]
    by_cases c' : d = c.val
    · rwa [if_pos c', if_pos (by omega), c']
    · simpa only [c', if_false, show d < c.val + 1 ↔ d < c.val by omega] using h d hd
theorem first_set (x : Block) (y : Array (Array U64 9#usize) 8#usize) : (x.set 0#usize y).val[0]! = y := by
  rw [Array.set_val_eq, Turns.get_set _ _ _ (by simp)]; rfl
theorem more_turns (g : Grid) (x : Block) (h : ∀ c < 8, Shows .Bit g.count ((x.val[0]!).val[c]!).val (g.val c)) :
    turns_loop1 ⟨1#usize, 8#usize⟩ x ⦃ r => ∀ c < 8, Turn g c r.val[c]! ⦄ := by
  have zero : Turn g 0 x.val[0]! := fun d hd => shows_congr (h d hd) fun t _ => (turned_zero g hd t).symm
  unfold turns_loop1
  refine spec_mono (fill_loop _ (Turn g) _ _ _ (by simp) (by simp) ?_ fun it it' x e => by simp [turns_loop1.body, e]) fun r hr c hc => ?_
  · intro c it it' y h1 hc e old same
    have h1 : 1 ≤ c.val := h1
    have hc : c.val < 8 := hc
    simp only [turns_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have last : Turn g i.val y.val[i.val]! := by
      by_cases z : i.val = 0
      · rw [z, same 0 (.inl (by simp))]; exact zero
      · exact old _ (by simp; omega) (by omega)
    exact spec_bind (Turns.array_at y i (by scalar_tac)) fun a ha => spec_bind (double_turn g _ a (ha ▸ last)) fun b hb =>
      spec_bind (put_spec y c b hc) fun _ e => (spec_ok _).2 ⟨b, by rwa [show c.val = i.val + 1 by omega], by rw [e]⟩
  · by_cases z : c = 0
    · rw [z, hr.2 0 (.inl (by simp))]; exact zero
    · exact hr.1 c (by simp; omega) hc
theorem turns_K (a : Array k.K 8#usize) (g : Grid) (hc : g.count ≤ 256) (ha : GroupK a g) : turns a ⦃ r => ∀ c < 8, Turn g c r.val[c]! ⦄ := by
  unfold turns turns_loop0
  refine spec_bind (first_loop _ (fun c v => Shows .Bit g.count v.val (g.val c)) ?_ fun it it' x e => by simp [turns_loop0.body, e])
    (more_turns g)
  intro c it it' x h e z
  simp only [turns_loop0.body, e, bind_tc_ok]
  refine spec_bind (lend x 0#usize (by simp)) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine spec_bind (lend _ c h) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by simp)) ?_
  rintro ⟨s, back⟩ ⟨-, ls, hback⟩
  refine spec_bind (Turns.array_at a c h) fun u hu => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s _ (by simpa using ls)) fun s' hs' =>
    (spec_ok _).2 ⟨_, back s', rfl, ⟨OnBit.reduced _, fun t ht => ?_⟩, by rw [first_set, Array.set_val_eq]; rfl⟩
  rw [hback, hs', to_slice_val, see_setSlice _ _ (by simp), hu]
  split
  · rename_i c'
    simpa using (ha _ h).2 t (by simpa using c'.2)
  · rename_i c'
    rw [if_neg (by simp [per] at c'; omega)]
    exact (congrArg (fun v : Array U64 9#usize => see .Bit v.val t) z).trans (see_zeros_at _ t)

variable [Fact Words64]
theorem point_K (a : Array k.K 8#usize) (g : Grid) (t : Usize) (hc : g.count ≤ 256) (ha : GroupK a g) (h : t.val < g.count) :
    point a t ⦃ r => AreValues .Bit r (g.val · t.val) ⦄ := by
  unfold point point_loop
  refine eight_loop _ (fun c v => IsValue .Bit v (g.val c t.val)) _ ?_ fun it it' x e => by simp [point_loop.body, e]
  intro c it it' x h8 e _
  simp only [point_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (Turns.array_at a c h8) fun u hu => spec_bind (Calls.Base.get_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice u) t
    (by simp [per]; omega)) fun v hv => spec_bind (put_spec x c v h8) fun _ e => (spec_ok _).2 ⟨v, ?_, by rw [e]⟩
  refine value_of_lane bitHuge (OnBit.reduced _) hv ?_
  rw [to_slice_val, hu]
  exact shows_at (ha _ h8) h (by simpa [per] using hc)
theorem spaced_spec (p : Slice U64) (n : ℕ) (f : ℕ → ℤ) (hp : Plane .Bit n p.val f) (hn : n < 2 ^ 44) (a count first step : Usize) (width : ℕ)
    (ha : a.val + count.val ≤ n) (hs : 1 ≤ step.val) (hw : width ≤ 256) (hf : first.val + step.val * count.val < width + step.val) :
    check.ring.spaced p a count first step ⦃ r => Shows .Bit width r.val (placed (fun i => f (a.val + i)) first.val step.val count.val) ⦄ := by
  have room := hp.room
  have M := Calls.wide
  let J (k : ℕ) (r : Array U64 4#usize) := ∀ t < 256, see .Bit r.val t = placed (fun i => f (a.val + i)) first.val step.val k t
  have fin (r : Array U64 4#usize) (hr : J count.val r) := shows_placed hf (OnBit.reduced r.val) fun t ht => hr t (by simpa [per] using ht)
  unfold check.ring.spaced check.ring.spaced_loop
  by_cases one : step = 1#usize
  · have one' : step.val = 1 := by rw [one]; rfl
    rw [one'] at hf
    simp only [if_pos one, lift, Array.to_slice_mut, bind_tc_ok, uncurry, bind_assoc]
    refine spec_bind (Calls.Base.add_lanes_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice (Array.repeat 4#usize 0#u64)) p first a count
      (by simp [per]; omega) (by omega) (by omega) (by omega) (OnBit.reduced _) (OnBit.reduced _)) fun s hs => ?_
    refine spec_bind (index_loop _ (fun _ => J count.val) (J count.val) _ _ _ le_rfl (fun t ht => ?_) (fun i _ _ _ hi => absurd hi (by simp))
      fun it it' o e h => ?_) fun r hr => (spec_ok _).2 (fin r hr)
    · rw [Array.from_slice_val _ _ (by simpa using hs.1), hs.2.2 t (by simpa [per] using ht), one', placed_one]
      dsimp only
      rw [to_slice_val, see_zeros_at, zero_add]
      split
      · exact hp.inside _ (by omega)
      · exact Int.cast_zero.symm
    · simp only [check.ring.spaced_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  · simp only [if_neg one, bind_tc_ok]
    refine spec_bind (index_loop _ J (J count.val) _ _ _ (by simp) (fun t _ => ?_) ?_ fun it it' o e h => ?_) fun r hr => (spec_ok _).2 (fin r hr)
    · rw [see_zeros_at, show (0#usize).val = 0 from rfl, placed_zero, Int.cast_zero]
    · intro i it it' o hi e ho
      have lt := place_lt hf hi
      simp only [check.ring.spaced_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut, uncurry]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      refine spec_bind (Calls.Base.get_spec base.Bit.Insts.Large_engineBaseBaseU64 p i3 (by omega)) fun v hv =>
        spec_bind (Calls.Base.put_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice o) i2 v (by simp [per]; omega)) fun s hs' =>
          (spec_ok _).2 ⟨_, rfl, fun t ht => ?_⟩
      rw [Array.from_slice_val _ _ (by simpa using hs'.1), (hs'.2 (OnBit.reduced _) (fun e => absurd e bitQ)).2.2 t (by simpa [per] using ht),
        placed_succ hs]
      dsimp only
      rw [to_slice_val, ho t ht, (value_of_lane bitHuge hp.reduced hv (hp.inside _ (by omega))).2, hi2, hi1, hi3]
      split <;> simp
    · simp only [check.ring.spaced_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
theorem group_K (x : Planes base.Bit U64) (g : Grid) (a count first step width : Usize) (hx : Holds .Bit x g) (hp : g.planes = 8)
    (ha : a.val + count.val ≤ g.count) (hs : 1 ≤ step.val) (hw : width.val ≤ 256) (hf : first.val + step.val * count.val < width.val + step.val) :
    group x a count first step width ⦃ r => GroupK r (spaced g a.val count.val first.val step.val width.val) ⦄ := by
  unfold group group_loop
  refine eight_loop _ (fun c (v : k.K) => Shows .Bit width.val v.val (placed (fun i => g.val c (a.val + i)) first.val step.val count.val)) _ ?_
    fun it it' x e => by simp [group_loop.body, e]
  intro c it it' o hc e _
  simp only [group_loop.body, e, bind_tc_ok]
  exact spec_bind (Calls.Planes.plane_spec base.Bit.Insts.Large_engineBaseBaseU64 x g hx c (hp ▸ hc)) fun p hp =>
    spec_bind (spaced_spec p _ _ hp hx.caps.2 a count first step _ ha hs hw hf) fun v hv => spec_bind (put_spec o c v hc) fun _ e =>
      (spec_ok _).2 ⟨v, hv, by rw [e]⟩
theorem run_K (x : Planes base.Bit U64) (g : Grid) (a p : Usize) (hx : Holds .Bit x g) (hg : g.planes = 8) (hp : p.val = 128 ∨ p.val = 256)
    (ha : a.val + p.val ≤ g.count) : run x a p ⦃ r => ∀ c < 8, Turn (LargeEngine.twice g a.val p.val) c r.val[c]! ⦄ := by
  have cap := hx.caps.2
  unfold run run_loop0
  refine spec_bind (first_loop _ (fun c v => Shows .Bit (2 * p.val) v.val ((LargeEngine.twice g a.val p.val).val c)) ?_
    fun it it' x e => by simp [run_loop0.body, e]) (more_turns (LargeEngine.twice g a.val p.val))
  intro c it it' o h e z
  obtain ⟨l, el, hl⟩ := spec_imp_exists (Calls.Planes.plane_spec base.Bit.Insts.Large_engineBaseBaseU64 x g hx c (hg ▸ h))
  have room := hl.room
  simp only [run_loop0.body, e, bind_tc_ok, uncurry, el, lift, Array.to_slice_mut]
  refine spec_bind (lend o 0#usize (by simp)) ?_
  rintro ⟨a0, _⟩ ⟨e0, rfl⟩
  refine spec_bind (lend a0 c h) ?_
  rintro ⟨a1, _⟩ ⟨e1, rfl⟩
  obtain rfl : a1 = Array.repeat 9#usize 0#u64 := e1.trans (e0 ▸ z)
  refine spec_bind (Calls.Base.add_lanes_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice _) l 0#usize a p
    (by simp [per]; omega) (by omega) (by simp; omega) (by omega) (OnBit.reduced _) (OnBit.reduced _)) fun s hs =>
    spec_bind (lend _ 0#usize (by simp)) ?_
  rintro ⟨a4, _⟩ ⟨e4, rfl⟩
  obtain rfl : a4 = _ := e4.trans (first_set _ _)
  refine spec_bind (lend _ c h) ?_
  rintro ⟨a5, _⟩ ⟨e5, rfl⟩
  have e5 : a5.val = s.val := by
    rw [show a5 = _ from e5, Array.set_val_eq, Turns.get_set _ _ _ (by simpa using h), if_pos rfl, Array.from_slice_val _ _ (by simpa using hs.1)]
  refine spec_bind (Calls.Base.add_lanes_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice a5) l p a p
    (by simp [per]; omega) (by omega) (by omega) (by omega) (OnBit.reduced _) (OnBit.reduced _)) fun s' hs' =>
    (spec_ok _).2 ⟨_, a5.from_slice s', rfl, ⟨OnBit.reduced _, fun t ht => ?_⟩, ?_⟩
  swap
  · rw [first_set, Array.set_val_eq, Array.set_val_eq, List.set_set, show a0 = _ from e0]; rfl
  have ht : t < 576 := by simpa [per] using ht
  rw [Array.from_slice_val _ _ (by simpa using hs'.1), hs'.2.2 t (by simpa [per] using ht)]
  dsimp only
  rw [to_slice_val, e5, hs.2.2 t (by simpa [per] using ht)]
  simp only [show (0#usize).val = 0 from rfl, to_slice_val]
  simp only [see_zeros_at, LargeEngine.twice, zero_add, zero_le, true_and, Nat.sub_zero]
  by_cases c1 : t < p.val
  · rw [if_pos c1, if_neg (by omega), if_pos (by omega), if_pos c1, add_zero, hl.inside _ (by omega)]
  · rw [if_neg c1, if_neg c1, zero_add]
    by_cases c2 : t < 2 * p.val
    · rw [if_pos (by omega), if_pos c2, Int.cast_neg, neg_R, hl.inside _ (by omega)]
    · rw [if_neg (by omega), if_neg c2]

omit [Fact Words64] in
theorem wipe_K : ∀ a, ∃ b, (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize a = ok b := fun _ =>
  let ⟨z, e, _⟩ := spec_imp_exists defaultK_spec; ⟨z, e⟩
theorem laws_Bit : CheckLaws checkBit .Bit readBit where
  toHeldLaws := heldBit
  computes := bitHuge
  ten_congr _ _ _ e h c hc := e c hc ▸ h c hc
  sum_congr _ _ _ e h c hc := e c hc ▸ h c hc
  group_congr _ _ _ s h := ⟨s.1 ▸ h.1, fun c hc => s.1 ▸ shows_congr (h.2 c hc) (s.2 c hc)⟩
  turns_congr _ _ _ s h := ⟨s.1 ▸ h.1, fun c hc d hd => s.1 ▸ shows_congr (h.2 c hc d hd) fun _ => same_turned s c d⟩
  group_count _ _ h := h.1
  copies := ⟨fun _ => rfl, fun a => by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec seed_engine.k.K.Insts.CoreCloneClone a fun _ _ => rfl)
    exact e⟩
  wipes := ⟨wipe_K, wipe_array wipe_K, wipe_array fun _ => let ⟨z, e, _⟩ := spec_imp_exists defaultWide_spec; ⟨z, e⟩, wipe_array wipe_K,
    wipe_array (wipe_array (wipe_array fun _ => ⟨_, rfl⟩))⟩
  zero_one := (spec_ok _).2 (by unfold ZERO; exact zero_K)
  none := (spec_ok _).2 fun c hc => by unfold NONE; rw [repeat_at _ _ hc]; exact zero_K
  room := (spec_ok _).2 trivial
  plus := plus_K
  times := times_K
  add_value := add_value_K
  invert a x h _ _ := invert_K a x h
  draw_one := draw_K
  node m _ := spec_mono (nodeK_spec m) fun _ => oneK.2
  is_node := is_node_K
  read p a h ha _ := read_K p a h ha
  write := write_K
  powers := powers_K
  lane a f c h hc := spec_mono (Turns.array_at a c hc) fun _ e => e ▸ h _ hc
  set_lane := set_lane_K
  add_to := add_to_K
  shift := shift_K
  sum := sum_K
  add_lanewise s a b _ e f g hs ha hb _ := add_lanewise_K s a b e f g hs ha hb
  add_scaled_by s a b _ e x g hs ha hb _ := add_scaled_by_K s a b e x g hs ha hb
  take := take_K
  total := total_K
  add_outer := add_outer_K
  group x g a count first step width hx hp ha hs hw hf := spec_mono (group_K x g a count first step width hx hp ha hs hw hf) fun _ h => ⟨hw, h⟩
  whole a g h := (spec_ok _).2 (whole_K h.2)
  point a g t h := point_K a g t h.1 h.2
  turns a g h := spec_mono (turns_K a g h.1 h.2) fun _ r => ⟨h.1.trans (by norm_num), r⟩
  product a b o g h _ ha hb _ hh _ := spec_mono (product_K a b o g h ha.2 hb.2 hh) fun _ r => ⟨ha.1, r⟩
  add_group s a b _ e x g hs ha hb _ := add_scaled_by_K s a b e x _ hs ha (whole_K hb.2)
  run _ x g a p hx hg hp ha := spec_mono (run_K x g a p hx hg hp ha) fun _ r => ⟨by show 2 * p.val ≤ 512; omega, r⟩
  add_run _ a f u h i p b v ha hu := add_run_K a f u h i p b v ha hu.2
  run_at _ u h i p hu := run_at_K u h i p (hu.2 0 (by norm_num))

end Refine.LargeEngine.Proof.Fields
