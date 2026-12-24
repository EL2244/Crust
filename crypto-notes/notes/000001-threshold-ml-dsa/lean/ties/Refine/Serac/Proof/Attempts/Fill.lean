import Refine.Serac.Proof.Attempts.Base
/-! # Points by place, from those of the slots -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
open Refine.NunatakCores (slotOf plane scattered)
open Refine.SeedEngine.Batch (bitK)
open Refine.NunatakCores.Proof (scatter_bits_spec small_spec' block_spec')
variable {p : profile.Profile} {l : List Bool} {L : Layout} {r r' : run.Run} {sh : key.Share}

theorem read_vec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact Batch.Proof.cell_spec v i h
theorem read_two {T : Type} [Inhabited T] (v : Array T 2#usize) (i : Usize) (h : i.val < 2) : Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ (by simpa using h)]
theorem set_get {T : Type} [Inhabited T] (l : List T) (i e : ℕ) (v : T) (h : i < l.length) : (l.set i v)[e]! = if e = i then v else l[e]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases g : e = i
  · simp [g, h]
  · simp [g, Ne.symm g]
theorem rank_lt_iff {a c u v n : ℕ} (h1 : c < n) (h2 : v < n) : a * n + c < u * n + v + 1 ↔ a * n + c < u * n + v ∨ a = u ∧ c = v := by
  refine ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.1 h).imp_right fun e => ?_, fun h => h.elim (by omega) fun e => by rw [e.1, e.2]; omega⟩
  have := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  subst this
  exact ⟨Nat.eq_of_mul_eq_mul_right (show 0 < n by omega) (Nat.add_right_cancel e), rfl⟩
theorem div_at {n t l : ℕ} (hl : l < n) : (t * n + l) / n = t ∧ (t * n + l) % n = l := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]; simp
theorem next_lanes (p : nunatak_cores.profile.Profile) {n c a t g : ℕ} (ht : t < c) (hg : g < c * n) :
    (slotOf p n (g % n) * c + g / n < a * c + t ∨ t * n ≤ g ∧ g - t * n ∈ NunatakCores.inSlot p n a) ↔ slotOf p n (g % n) * c + g / n < a * c + t + 1 := by
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hg
  rw [rank_lt_iff ((Nat.div_lt_iff_lt_mul pos).2 hg) ht]
  refine or_congr_right ⟨fun ⟨g1, g2⟩ => ?_, fun ⟨g1, g2⟩ => ?_⟩
  · have := div_at (t := t) (mem_inSlot.1 g2).1
    rw [Nat.add_sub_cancel' g1] at this
    exact ⟨by rw [this.2]; exact (mem_inSlot.1 g2).2, this.1⟩
  · have := Nat.div_add_mod' g n
    have := Nat.mod_lt g pos
    rw [g2] at *
    exact ⟨by omega, mem_inSlot.2 ⟨by omega, by rw [← g1]; congr 1; omega⟩⟩
theorem all_lanes {s c n a g : ℕ} (ha : a < s) (hg : g < c * n) : a * c + g / n < s * c := by
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hg
  have := (Nat.div_lt_iff_lt_mul pos).2 hg
  have := Nat.mul_le_mul_right c (show a + 1 ≤ s from ha)
  rw [Nat.succ_mul] at this; omega
theorem room_lanes {k c t n x : ℕ} (hk : k < n) (ht : t < c) : (k * c + t) * x + x ≤ n * c * x := by
  rw [← Nat.succ_mul]
  refine Nat.mul_le_mul_right _ ?_
  have := Nat.mul_le_mul_right c (show k + 1 ≤ n from hk)
  rw [Nat.succ_mul] at this; omega
/-- The lanes k with D k hold the points v, and the others hold zeros. -/
def Filled (m a : ℕ) (v : List K) (D : ℕ → Prop) (z : List U64) : Prop := z.length = m * a ∧ ∀ k < 64 * a,
  (D k → ∑ c ∈ Finset.range m, bitK (plane z a c k) * zeta m ^ c = v[k]!) ∧ (¬ D k → ∀ c < m, plane z a c k = false)
theorem Filled.zero (m a : ℕ) (v : List K) {z : List U64} (h : z = List.replicate (m * a) 0#u64) : Filled m a v (fun _ => False) z := by
  subst h
  refine ⟨by simp, fun k _ => ⟨False.elim, fun _ c _ => ?_⟩⟩
  rw [plane, bit_eq]
  by_cases h : (64 * (c * a) + k) / 64 < m * a
  · rw [getElem!_pos _ _ (by simpa using h)]; simp
  · rw [getElem!_neg _ _ (by simpa using h)]; exact Nat.zero_testBit _
theorem Filled.congr {m a v D D' z} (h : Filled m a v D z) (e : ∀ k < 64 * a, D k ↔ D' k) : Filled m a v D' z :=
  ⟨h.1, fun k hk => by rw [← e k hk]; exact h.2 k hk⟩
theorem Filled.planes {m a v D z} (h : Filled m a v D z) (hv : v.length = 64 * a) (e : ∀ k < 64 * a, D k) : Planes m m v.length z v := by
  have w : (v.length + 63) / 64 = a := by omega
  refine ⟨by rw [w]; exact h.1, fun c _ i h1 h2 => by omega, List.ext_getElem (by simp) fun i h1 _ => ?_⟩
  rw [List.getElem_map, List.getElem_range, w, ← getElem!_pos v i h1, ← (h.2 i (by omega)).1 (e i (by omega))]
  rfl
theorem lanes_at {m n i : ℕ} (z : List U64) (hi : i < n) :
    ∑ c ∈ Finset.range m, bitK (plane z ((n + 63) / 64) c i) * zeta m ^ c = (lanesOf m m n z)[i]! := by
  rw [lanesOf, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]; rfl
/-- The lanes of one slot in block number t. -/
theorem fill_slot (W : Words64) (hp : Row p) {s a t total : ℕ} (hs : s < slots p) {v : List K} {D : ℕ → Prop}
    (z part : Slice U64) (j i m : Usize) (u : alloc.vec.Vec (Usize × Usize)) (hm : m.val = deg p.cores) (hu : pairs u = runs p.cores (block p.cores) s)
    (hz : Filled m.val a v D z.val) (hy : part.val.length = m.val * ((total + 63) / 64)) (ha : a ≤ 24) (ht : total < 2 ^ 24)
    (hj : j.val = t * block p.cores) (hb : (t + 1) * block p.cores ≤ 64 * a) (hi : i.val + (seats p.cores s).length ≤ total)
    (hD : ∀ x ∈ seats p.cores s, ¬ D (j.val + x))
    (hv : ∀ x ∈ seats p.cores s, v[j.val + x]! = (lanesOf m.val m.val total part.val)[i.val + (seats p.cores s).idxOf x]!) :
    nunatak_cores.values.scatter_bits z j part i m u ⦃ r => Filled m.val a v (fun k => D k ∨ j.val ≤ k ∧ k - j.val ∈ seats p.cores s) r.val ⦄ := by
  have d := deg_facts hp
  have e := spread_slot hp hs
  have within := hp.cores.within (sized_block _) hs
  have b1 : m.val * ((total + 63) / 64) < 2 ^ 32 := by nlinarith [show (total + 63) / 64 < 2 ^ 24 by omega]
  have b2 : m.val * a < 2 ^ 32 := by nlinarith
  refine spec_mono (scatter_bits_spec W ((total + 63) / 64) a z j part i m u (by omega) hy hz.1 b1 b2 (by rw [hu, e]; omega)
    (fun x hx => by have := within x (hu ▸ hx); nlinarith) (by rw [hu, e]; exact inSlot_nodup ..) fun c hc x hx => ?_) fun r ⟨h1, h2⟩ => ?_
  · rw [hu, e] at hx
    have := (mem_inSlot.1 hx).1
    exact (hz.2 _ (by nlinarith)).2 (hD x hx) c hc
  · rw [hu, e] at h2
    refine ⟨h1.trans hz.1, fun k hk => ?_⟩
    by_cases c : j.val ≤ k ∧ k - j.val ∈ seats p.cores s
    · refine ⟨fun _ => ?_, fun h => (h (.inr c)).elim⟩
      have idx := List.idxOf_lt_length_of_mem c.2
      rw [Finset.sum_congr rfl fun x hx => by rw [h2 x (Finset.mem_range.1 hx) k hk, if_pos c], lanes_at _ (by omega), ← hv _ c.2]
      congr 1; omega
    · refine ⟨fun h => ?_, fun h x hx => ?_⟩
      · rw [Finset.sum_congr rfl fun x hx => by rw [h2 x (Finset.mem_range.1 hx) k hk, if_neg c]]
        exact (hz.2 k hk).1 (h.resolve_right c)
      · rw [h2 x hx k hk, if_neg c]; exact (hz.2 k hk).2 (fun g => h (.inl g)) x hx

/-- The wire w holds n points of bits, in these words. -/
def Holds (r : run.Run) (m n : ℕ) (w : Wire) (u : alloc.vec.Vec U64) : Prop := run.Run.bits r w = ok u.deref ∧ u.val.length = m * ((n + 63) / 64)
theorem reads_byPlaces (count x total wire) : Reads (byPlaces sh L count x total wire) :=
  Reads.foldlM (fun _ _ => (reads_point _).then fun _ => (reads_planes _ _).then fun _ => (reads_need _).then fun _ => reads_pure _) _
/-- What byPlaces reads and gives. -/
theorem byPlaces_some (hp : Row sh.group.profile) (hL : L.slots.val.length = slots sh.group.profile) {count x total wire v}
    (h : byPlaces sh L count x total wire r = some (.ok v, r')) : let c := sh.group.profile.cores
    v.length = count * block c ∧ ∀ s < slots sh.group.profile, ∃ u, Holds r (deg c) (total * placesIn c 1 s) (wire L.slots.val[s]!) u ∧
      ∀ t < count, ∀ y ∈ seats c s, v[t * block c + y]! =
        (lanesOf (deg c) (deg c) (total * placesIn c 1 s) u.val)[(x + t) * placesIn c 1 s + (seats c s).idxOf y]! := by
  intro c
  have pos : 0 < block c := lt_of_lt_of_le (by norm_num) (block_facts hp).2.2.1
  suffices H : ∀ k ≤ L.slots.val.length, ∀ v : List K, ((L.slots.val.zipIdx.take k).foldlM (fun all s => do
      let v ← Turn.planes (deg c) (← Turn.point (wire s.1))
      Turn.need (v.length = total * placesIn c 1 s.2)
      pure (fromSlot c (block c) s.2 (v.drop (x * placesIn c 1 s.2)) all)) (List.replicate (count * block c) 0) : Turn _) r = some (.ok v, r) →
      v.length = count * block c ∧ ∀ s < k, ∃ u, Holds r (deg c) (total * placesIn c 1 s) (wire L.slots.val[s]!) u ∧
      ∀ t < count, ∀ y ∈ seats c s, v[t * block c + y]! =
        (lanesOf (deg c) (deg c) (total * placesIn c 1 s) u.val)[(x + t) * placesIn c 1 s + (seats c s).idxOf y]! by
    obtain ⟨_, e⟩ := reads_byPlaces _ _ _ _ _ _ h
    cases e
    exact hL ▸ H _ le_rfl v (by rw [List.take_of_length_le (by simp)]; exact h)
  intro k
  induction k with
  | zero => rintro - v e; cases pure_some e; simp
  | succ k ih =>
    intro hk v e
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some, List.foldlM_append] at e
    obtain ⟨u, e1, e2⟩ := (Reads.foldlM (fun _ _ => (reads_point _).then fun _ => (reads_planes _ _).then fun _ =>
      (reads_need _).then fun _ => reads_pure _) _).bind e
    obtain ⟨b, a⟩ := ih (by omega) u e1
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, List.getElem_zipIdx, Nat.zero_add] at e2
    obtain ⟨d, f1, e2⟩ := (reads_point _).bind e2
    obtain ⟨w, f2, e2⟩ := (reads_planes _ _).bind e2
    obtain ⟨f3, e2⟩ := need_bind e2
    cases pure_some e2
    obtain ⟨z, g1, g2, -, rfl⟩ := planes_some f2
    have n : d.2 = total * placesIn c 1 k := by simpa [lanesOf] using f3
    rw [n] at g2 ⊢
    have lt {t y} (ht : t < count) (hy : y < block c) : t * block c + y < u.length := by rw [b]; nlinarith
    have q : u.length / block c = count := by rw [b, Nat.mul_div_cancel _ pos]
    refine ⟨by simp [fromSlot, scattered, b], fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with g | rfl
    · obtain ⟨o, o1, o2⟩ := a s g
      refine ⟨o, o1, fun t ht y hy => ?_⟩
      have hy' := mem_inSlot.1 hy
      rw [fromSlot, scattered, getElem!_pos _ _ (by simpa using lt ht hy'.1), List.getElem_mapIdx, (div_at hy'.1).1, (div_at hy'.1).2,
        if_neg fun h => by have := (mem_inSlot.1 h.2).2; omega, ← getElem!_pos u _ (lt ht hy'.1)]
      exact o2 t ht y hy
    · refine ⟨z, ⟨by rw [getElem!_pos L.slots.val s hk]; exact bits_eq f1 g1, g2⟩, fun t ht y hy => ?_⟩
      have hy' := mem_inSlot.1 hy
      rw [fromSlot, scattered, getElem!_pos _ _ (by simpa using lt ht hy'.1), List.getElem_mapIdx, (div_at hy'.1).1, (div_at hy'.1).2, q,
        if_pos ⟨ht, hy⟩, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD, placesIn_eq]
      congr 1; ring

/-- One digit of W, slot by slot and stage by stage. -/
theorem digit_spec (W : Words64) (hp : Row sh.group.profile) (S : Shaped sh.group.profile l L) (k e : Usize) (hk : k.val < l.length / stages sh.group.profile)
    (he : e.val < 4) {v} (ev : byPlaces sh L (stages sh.group.profile) (k.val * stages sh.group.profile) l.length (·.w.val[e.val]!) r = some (.ok v, r')) :
    attempts.digit r sh.group.profile.cores L.slots.deref k e ⦃ z => Planes (deg sh.group.profile.cores) (deg sh.group.profile.cores) v.length z.val v ∧
      v.length = 1536 ⦄ := by
  obtain ⟨r2, r3⟩ := byPlaces_some hp S.slots.1 ev
  generalize sh.group.profile = p at *
  have bl := block_facts hp; have dg := deg_facts hp; have z := hp.fields; have C := core_val
  obtain ⟨-, -, n128, ln, -⟩ := Shaped.count hp S
  have σ : stages p = p.cores.stages.val := rfl
  unfold attempts.digit attempts.digit_loop
  step with small_spec' hp.cores as ⟨sm, hsm⟩
  step with block_spec' hp.cores as ⟨n, hn⟩
  have hm := hsm.2.1
  have : sm.m.val * profile.CORE.val ≤ 8 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl i1) fun zero hzero => ?_
  have : p.cores.slots.val * p.cores.stages.val ≤ 9 * 3 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨top, htop⟩
  refine index_loop _ (fun i z => Filled sm.m.val 24 v (fun a => slotOf p.cores (block p.cores) (a % block p.cores) * stages p + a / block p.cores < i) z.val)
    _ _ _ _ (by simp) ((Filled.zero _ _ _ (by rw [hzero, h1, h0, C]; congr 1; omega)).congr (by simp)) ?_ ?_
  · intro i it it' z hi en hz
    have hs : i.val / stages p < slots p := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hi.trans_eq htop
    have ht : i.val % stages p < stages p := Nat.mod_lt _ (by omega)
    have ei : i.val / stages p * stages p + i.val % stages p = i.val := Nat.div_add_mod' ..
    unfold attempts.digit_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨s, es⟩
    have ls : s.val < L.slots.deref.val.length := by rw [deref_val, S.slots.1, es]; exact hs
    step as ⟨sl, hsl⟩
    obtain rfl : sl = L.slots.val[i.val / stages p]! := by rw [hsl, ← es, getElem!_pos L.slots.val _ (by simpa using ls)]; simp
    step as ⟨t, et⟩
    rw [← σ] at et
    rw [← et] at ht ei
    clear es et hsl ls
    generalize i.val / stages p = a at hs ei ⊢
    have b0 : k.val * p.cores.stages.val ≤ 128 * 3 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨j1, g1⟩
    step as ⟨j2, g2⟩
    obtain ⟨ru, co, -, -, -, -, -, lw⟩ := Shaped.slot S hs
    refine spec_bind (read_two _ _ (by simp)) fun c hc => ?_
    rw [show (1#usize).val = 1 from rfl] at hc
    rw [← hc] at co
    have pl := placesIn_le p a
    have b1 : j2.val * c.val ≤ 400 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨from', hf⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    have b2 : (t.val + 1) * block p.cores ≤ 1536 := bl.1 ▸ Nat.mul_le_mul_right _ ht
    have b3 : t.val * n.val ≤ 1536 := by rw [hn]; rw [Nat.succ_mul] at b2; omega
    step as ⟨j, hj⟩
    rw [hn] at hj
    refine spec_bind (read_vec _ _ (by omega)) fun w hw => ?_
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := r3 a hs
    rw [hw, u1, bind_tc_ok]
    refine spec_bind (read_two _ _ (by simp)) fun ru' hu => ?_
    rw [show (1#usize).val = 1 from rfl] at hu
    rw [← hu] at ru
    have b4 : l.length * placesIn p.cores 1 a ≤ 384 * 1536 := Nat.mul_le_mul (Shaped.short hp S) (by omega)
    refine spec_bind (fill_slot (t := t.val) (total := l.length * placesIn p.cores 1 a) W hp hs z.slice u.deref j from' sm.m ru' hm ru hz
      (by rw [deref_val, hm]; exact u2) le_rfl (by omega) hj b2 (by rw [hf, g2, g1, co, ← placesIn_eq, ln]; exact room_lanes hk ht)
      (fun x hx => ?_) fun x hx => ?_) fun c' hc' => (spec_ok _).2 ⟨_, rfl, hc'.congr fun g hg => ?_⟩
    · have := mem_inSlot.1 hx
      rw [hj, (div_at this.1).1, (div_at this.1).2, this.2, ei]; exact lt_irrefl _
    · rw [hj, u3 t.val ht x hx, hf, g2, g1, co, hm, deref_val]
    · rw [← ei, hj]; exact next_lanes p.cores ht (by omega)
  · intro it it' z en hz
    unfold attempts.digit_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (hm ▸ hz).planes (by omega) fun g hg => ?_, by omega⟩
    rw [htop]; exact all_lanes (hp.cores.slotOf_lt (sized_block _) _) (by omega)

/-- All n vectors hold their points at the lanes D e. -/
def AllFilled (m a n : ℕ) (bits : List (List K)) (D : ℕ → ℕ → Prop) (z : List (alloc.vec.Vec U64)) : Prop :=
  z.length = n ∧ ∀ e < n, Filled m a bits[e]! (D e) z[e]!.val
theorem kept_spec (W : Words64) (hp : Row p) (S : Shaped p l L) (x m : Usize) {s : ℕ} (hm : m.val = deg p.cores) (hx : x.val < l.count false)
    (hs : s < slots p) {bits : List (List K)} (hb : ∀ e < keeps p.cores, ∃ u, Holds r (deg p.cores) (l.count false * placesIn p.cores 1 s)
      ((L.slots.val[s]!).blocks.elim [] (·.kept.val))[e]! u ∧ ∀ y ∈ seats p.cores s, (bits[e]!)[y]! =
        (lanesOf (deg p.cores) (deg p.cores) (l.count false * placesIn p.cores 1 s) u.val)[x.val * placesIn p.cores 1 s + (seats p.cores s).idxOf y]!)
    (z : Slice (alloc.vec.Vec U64))
    (hz : AllFilled m.val (block p.cores / 64) (keeps p.cores) bits (fun _ k => slotOf p.cores (block p.cores) k < s) z.val) :
    attempts.kept r L.slots.val[s]! x m z ⦃ z' =>
      AllFilled m.val (block p.cores / 64) (keeps p.cores) bits (fun _ k => slotOf p.cores (block p.cores) k < s + 1) z'.val ⦄ := by
  have bl := block_facts hp; have pl := placesIn_le p s; have := Shaped.short hp S; have := counts_add l
  obtain ⟨ru, -, b1, b2, -⟩ := Shaped.slot S hs
  obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (b1.2 (by omega))
  obtain ⟨⟨hF, -⟩, -, -, -, -, lk⟩ := b2 F eF
  simp only [eF, Option.elim] at hb
  unfold attempts.kept attempts.kept_loop
  simp only [eF]
  refine index_loop _ (fun i (z : Slice _) => AllFilled m.val (block p.cores / 64) (keeps p.cores) bits
    (fun e k => slotOf p.cores (block p.cores) k < s ∨ e < i ∧ slotOf p.cores (block p.cores) k = s) z.val) _ _ _ _ (by simp)
    ⟨hz.1, fun e he => (hz.2 e he).congr (by simp)⟩ ?_ ?_
  · intro i it it' z hi en hz
    have hi' : i.val < keeps p.cores := by simpa [lk] using hi
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := hb i.val hi'
    have lz := hz.1
    unfold attempts.kept_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨c, back, hc, hback⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (read_vec _ _ (by omega)) fun w hw => ?_
    rw [hw, u1, bind_tc_ok]
    have c1 : x.val * F.places.val + placesIn p.cores 1 s ≤ l.count false * placesIn p.cores 1 s := by rw [hF]; nlinarith
    have c2 : l.count false * placesIn p.cores 1 s ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨j, hj⟩
    refine spec_bind (read_two _ _ (by simp)) fun ru' hu => ?_
    rw [show (1#usize).val = 1 from rfl] at hu
    rw [← hu] at ru
    have fz := hz.2 i.val hi'
    rw [getElem!_pos z.val _ (by omega), ← hc] at fz
    refine spec_bind (fill_slot (t := 0) (total := l.count false * placesIn p.cores 1 s) W hp hs c.slice u.deref 0#usize j m ru' hm ru fz
      (by rw [deref_val, hm]; exact u2) (by omega) (by omega) (by simp) (by omega) (by rw [hj]; exact c1)
      (fun y hy => by have := (mem_inSlot.1 hy).2; simp; omega) (fun y hy => by simpa [hj, hF, hm] using u3 y hy)) fun c' hc' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simpa [hback] using lz, fun e he => ?_⟩
    rw [hback, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    split
    · rename_i g
      subst g
      exact hc'.congr fun k hk => by simp only [mem_inSlot]; simp; omega
    · exact (hz.2 e he).congr fun k hk => by dsimp only; omega
  · intro it it' z en hz
    unfold attempts.kept_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz.1, fun e he => (hz.2 e he).congr fun k hk => by simp [lk] at he ⊢; omega⟩

end Refine.Serac.Proof.Att
