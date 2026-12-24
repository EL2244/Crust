import Refine.NunatakCores.Proof.Batch.Pass.Item
import Refine.Mldsa.Proof.Scalar
/-! # An attempt at a signer -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {p : Profile} {y : State} {A : U32} {r : seed_engine.run.Run}

theorem rank_lt_iff {a c u v n : ℕ} (h1 : c < n) (h2 : v < n) : a * n + c < u * n + v + 1 ↔ a * n + c < u * n + v ∨ a = u ∧ c = v := by
  refine ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.1 h).imp_right fun e => ?_, fun h => h.elim (by omega) fun e => by rw [e.1, e.2]; omega⟩
  have := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  subst this
  exact ⟨Nat.eq_of_mul_eq_mul_right (show 0 < n by omega) (Nat.add_right_cancel e), rfl⟩
theorem div_at {n t l : ℕ} (hl : l < n) : (t * n + l) / n = t ∧ (t * n + l) % n = l := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]; simp
theorem next_lanes (p : Profile) {n c a t g : ℕ} (ht : t < c) (hg : g < c * n) :
    (slotOf p n (g % n) * c + g / n < a * c + t ∨ t * n ≤ g ∧ g - t * n ∈ inSlot p n a) ↔ slotOf p n (g % n) * c + g / n < a * c + t + 1 := by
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
/-- One digit of W, slot by slot and stage by stage. -/
theorem digit_spec (L : Live r y.x) (h : Lays p y.order A y.layout y.x.plan) (k m e n : Usize) (hk : k.val < attempts y.order) (hm : m.val = deg p)
    (he : e.val < 4) (hn : n.val = p.slots.val * p.stages.val) {v : List K} (ev : byPlaces p y 1 p.stages.val (k.val * p.stages.val) (lanes p y.order 1)
      (fun s => (nats (slot y.layout s).w.val)[e.val]!) = .ok v) (z : alloc.vec.Vec U64) (hz : z.val = List.replicate (m.val * 24) 0#u64) :
    batch.Batch.attempt_loop0_loop0 ⟨0#usize, n⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots
      p.approvers p.sealed k y.layout m r e z ⦃ l z' => l = y.layout ∧ Planes (deg p) (deg p) v.length z'.val v ⦄ := by
  have row := h.row
  have bl := row.block_eq
  have fl := h.from_length
  have sz : size p 1 = block p := by simp [size]
  obtain ⟨r1, r2, r3⟩ := byPlaces_ok row (sized_size p 1) ev
  rw [sz] at r2 r3
  unfold batch.Batch.attempt_loop0_loop0
  refine index_loop _ (fun i z => Filled m.val 24 v (fun a => slotOf p (block p) (a % block p) * p.stages.val + a / block p < i) z.val) _ _ _ _
    (by simp) ((Filled.zero _ _ _ hz).congr (by simp)) ?_ ?_
  · intro i it it' z hi en hz
    have hs : i.val / p.stages.val < p.slots.val := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have ht : i.val % p.stages.val < p.stages.val := Nat.mod_lt _ (by omega)
    have ei : i.val / p.stages.val * p.stages.val + i.val % p.stages.val = i.val := Nat.div_add_mod' ..
    unfold batch.Batch.attempt_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨s, es⟩
    refine spec_bind (read_vec _ _ (by rw [h.slots.1, es]; exact hs)) fun sl hsl => ?_
    rw [es, ← slot] at hsl
    subst hsl
    step as ⟨t, et⟩
    rw [← et] at ht ei
    clear es et
    generalize i.val / p.stages.val = a at hs ei ⊢
    have b0 : k.val * p.stages.val ≤ 64 * 6 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    obtain ⟨ru, co⟩ := Lower.runs_at (h.lower hs) (side := 1) (by omega)
    refine spec_bind (read_two _ _ (by simp)) fun c hc => ?_
    rw [show (1#usize).val = 1 from rfl] at hc
    rw [← hc] at co
    have pl : placesIn p 1 a ≤ 1536 := (inSlot_length ..).trans (size_pos row 1).2
    have b1 : j2.val * c.val ≤ 400 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨from', hf⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (block_spec row) fun n' (hn' : n'.val = block p) => ?_
    have b2 : (t.val + 1) * block p ≤ 1536 := bl.1 ▸ Nat.mul_le_mul_right _ ht
    have b3 : t.val * n'.val ≤ 1536 := by rw [hn']; rw [Nat.succ_mul] at b2; omega
    step as ⟨j, hj⟩
    rw [hn'] at hj
    refine spec_bind (read_vec _ _ (by rw [(h.upper hs).w.1]; exact he)) fun w hw => ?_
    have e1 := r1 a hs
    rw [nats_get, ← hw] at e1
    refine spec_bind (planes_spec' L w e1) fun part hpart => spec_bind (read_two _ _ (by simp)) fun u hu => ?_
    rw [show (1#usize).val = 1 from rfl] at hu
    rw [← hu, sz] at ru
    rw [h.deg_eq, ← hm] at hpart
    have la : lanes p y.order 1 a = attempts y.order * p.stages.val * placesIn p 1 a := by simp [lanes]
    have pi : placesIn p 1 a = (inSlot p (block p) a).length := by rw [placesIn, sz]
    have b4 : lanes p y.order 1 a ≤ 64 * 6 * 1536 := la ▸ Nat.mul_le_mul (Nat.mul_le_mul fl.2.2.1 bl.2.2.2.2.2) pl
    refine spec_bind (fill_slot (t := t.val) L.W row (.inr rfl) hs z.slice part j from' m u hm ru hz hpart le_rfl
      (by omega) hj b2 (by rw [la, hf, h2, h1, co, ← pi]; exact room_lanes hk ht)
      (fun l hl => ?_) fun l hl => ?_) fun c' hc' => (spec_ok _).2 ⟨_, rfl, hc'.congr fun g hg => ?_⟩
    · have := mem_inSlot.1 hl
      rw [hj, (div_at this.1).1, (div_at this.1).2, this.2, ei]; exact lt_irrefl _
    · rw [hj, r3 t.val ht a l hl, hf, h2, h1, co, nats_get, ← hw]
    · rw [← ei, hj]; exact next_lanes p ht (by omega)
  · intro it it' z en hz
    unfold batch.Batch.attempt_loop0_loop0.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, (hm ▸ hz).planes (by omega) fun g hg => ?_⟩
    rw [hn]; exact all_lanes (row.slotOf_lt (.inr rfl) _) (by omega)

theorem digits_spec (L : Live r y.x) (h : Lays p y.order A y.layout y.x.plan) (k m : Usize) (hk : k.val < attempts y.order) (hm : m.val = deg p)
    {w : List (List K)} (ew : (List.range 4).mapM (fun e => byPlaces p y 1 p.stages.val (k.val * p.stages.val) (lanes p y.order 1)
      fun s => (nats (slot y.layout s).w.val)[e]!) = .ok w) :
    batch.Batch.attempt_loop0 ⟨0#usize, 4#usize⟩ p k y.layout m r (alloc.vec.Vec.new _) ⦃ a =>
      a.1 = p ∧ a.2.1 = y.layout ∧ HoldPlanes (deg p) a.2.2.val w ⦄ := by
  have row := h.row
  have bl := row.block_eq
  have d : deg p ≤ 8 := by have := row.degree.1; unfold Degree at this; omega
  have C := core_val
  have sl := row.slots_le
  have fl := row.f_le
  obtain ⟨lw, ew⟩ := mapM_range ew
  unfold batch.Batch.attempt_loop0
  refine index_loop _ (fun e (a : Layout × alloc.vec.Vec (alloc.vec.Vec U64)) => a.1 = y.layout ∧ HoldPlanes (deg p) a.2.val (w.take e)) _ _ _ _ (by simp) ⟨rfl, .nil⟩ ?_ ?_
  · rintro e it it' ⟨l, z⟩ he en ⟨rfl, hz⟩
    have he : e.val < 4 := he
    unfold batch.Batch.attempt_loop0.body
    simp only [en, bind_tc_ok]
    have : m.val * profile.CORE.val ≤ 8 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl i1) fun zero hzero => ?_
    have : p.slots.val * p.stages.val ≤ 9 * 6 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨n, hn⟩
    refine spec_bind (digit_spec L h k m e n hk hm he hn (ew e.val he) zero (by rw [hzero, h1, hi, C]; congr 1; omega)) ?_
    rintro ⟨l, pl⟩ ⟨rfl, hp⟩
    have lz := hz.length_eq
    simp only [List.length_take] at lz
    step as ⟨z', hz'⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hz', take_succ' w _ (by omega)]
    exact List.rel_append hz (.cons hp .nil)
  · rintro it it' ⟨l, z⟩ en ⟨rfl, hz⟩
    unfold batch.Batch.attempt_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rwa [List.take_of_length_le (by simp [lw])] at hz⟩

theorem length_f {m k c : ℕ} {ring d v} (h : IsVec m k ring c d v) (e : ring = .F) (t : v.There) : v.fs.length = c := by
  subst e
  cases d <;> cases v <;> simp_all [IsVec, Vec.There, Vec.fs]
  obtain ⟨a, -, b⟩ := h
  rw [← b, elsF, List.length_map, a]
theorem length_k {m k c : ℕ} {ring d v} (h : IsVec m k ring c d v) (e : ring = .K) (t : v.There) : v.ks.length = c := by
  subst e
  cases d <;> cases v <;> simp_all [IsVec, Vec.There, Vec.ks]
  obtain ⟨a, b⟩ := h
  rw [← b, elsK, List.length_map, a]
theorem there_f (L : Live r y.x) {w c : ℕ} (h : IsWire y.x.plan w .F c) (t : (y.x.mem.points w).There) : (y.x.mem.points w).fs.length = c :=
  (length_f (L.runs.store.points.2 w (L.runs.store.points.1 ▸ h.1)) h.2.1 t).trans h.2.2
theorem there_k (L : Live r y.x) {w c : ℕ} (h : IsWire y.x.plan w .K c) (t : (y.x.mem.points w).There) : (y.x.mem.points w).ks.length = c :=
  (length_k (L.runs.store.points.2 w (L.runs.store.points.1 ▸ h.1)) h.2.1 t).trans h.2.2
theorem read_f (s : Slice seed_engine.fq.F) (k : Usize) {v : Vec} (h : AsF v s) (hk : k.val < v.fs.length) :
    Slice.index_usize s k ⦃ f => IsF f v.fs[k.val]! ⦄ := by
  have l : k.val < s.val.length := by rw [← h.2] at hk; simpa [elsF] using hk
  step as ⟨f, hf⟩
  exact ⟨hf ▸ h.1 _ (List.getElem_mem l), by rw [hf, ← h.2, getElem!_pos _ _ (by simpa [elsF] using l)]; simp [elsF]⟩
theorem read_k (s : Slice seed_engine.k.K) (k : Usize) {v : List K} (h : elsK s.val = v) (hk : k.val < v.length) :
    Slice.index_usize s k ⦃ f => elK f = v[k.val]! ⦄ := by
  have l : k.val < s.val.length := by rw [← h] at hk; simpa [elsK] using hk
  step as ⟨f, hf⟩
  rw [hf, ← h, getElem!_pos _ _ (by simpa [elsK] using l)]; simp [elsK]

theorem zetas_spec (L : Live r y.x) (h : Lays p y.order A y.layout y.x.plan) (k n : Usize) (hk : k.val < attempts y.order) (hn : n.val = T p)
    (t : ∀ t ∈ y.layout.tags.val, (y.x.mem.points t.residues.2.val).There ∧ (y.x.mem.points t.bits.2.val).There) (u v) (hu : u.val = []) (hv : v.val = []) :
    batch.Batch.attempt_loop1 ⟨0#usize, n⟩ k y.layout r u v ⦃ a => a.1 = y.layout ∧ RedF a.2.1.val ∧
      elsF a.2.1.val = y.layout.tags.val.map (fun t => (y.x.mem.points t.residues.2.val).fs[k.val]!) ∧
      elsK a.2.2.val = y.layout.tags.val.map fun t => (y.x.mem.points t.bits.2.val).ks[k.val]! ⦄ := by
  have lt := h.tags.1
  have := h.row.f_le
  have : T p ≤ 9 := by unfold T; omega
  unfold batch.Batch.attempt_loop1
  refine index_loop _ (fun i (a : alloc.vec.Vec seed_engine.fq.F × alloc.vec.Vec seed_engine.k.K) => a.1.val.length = i ∧ a.2.val.length = i ∧ RedF a.1.val ∧
      elsF a.1.val = (y.layout.tags.val.take i).map (fun t => (y.x.mem.points t.residues.2.val).fs[k.val]!) ∧
      elsK a.2.val = (y.layout.tags.val.take i).map fun t => (y.x.mem.points t.bits.2.val).ks[k.val]!) _ _ _ _ (by simp)
    (by simp [hu, hv, RedF, elsF, elsK]) ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi en ⟨l1, l2, r1, e1, e2⟩
    dsimp only at l1 l2 r1 e1 e2
    have hi' : i.val < y.layout.tags.val.length := by omega
    obtain ⟨a, c⟩ := h.tags.2 i.val hi'
    obtain ⟨t1, t2⟩ := t _ (List.getElem_mem hi')
    rw [← getElem!_pos y.layout.tags.val i.val hi'] at a c t1 t2
    unfold batch.Batch.attempt_loop1.body
    simp only [en, bind_tc_ok]
    refine spec_bind (read_vec _ _ hi') fun g hg => ?_
    rw [← hg] at a c t1 t2
    refine spec_bind (((tells L.W r _ L.ok L.runs).2.2.2.2 g.residues.2).1 a.2.2.1).2.2.2.2.2.2.1 fun s hs => ?_
    refine spec_bind (read_f s k hs (by rw [there_f L a.2.2 t1]; exact hk)) fun f hf => ?_
    step as ⟨u', hu'⟩
    refine spec_bind (read_vec _ _ hi') fun g' hg' => ?_
    obtain rfl : g' = g := hg'.trans hg.symm
    refine spec_bind (((tells L.W r _ L.ok L.runs).2.2.2.2 g'.bits.2).1 c.2.2.1).2.2.2.2.1 fun s' hs' => ?_
    rw [AsK, if_pos c.2.2.2.1] at hs'
    refine spec_bind (read_k s' k hs' (by rw [there_k L c.2.2 t2]; exact hk)) fun f' hf' => ?_
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hu', l1], by simp [hv', l2], fun x hx => ?_, ?_, ?_⟩
    · rw [hu'] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact r1 x hx
      · rw [List.mem_singleton.1 hx]; exact hf.1
    · rw [hu', take_succ' _ _ hi', List.map_append, ← e1, ← hg, List.map_singleton, ← hf.2]; simp [elsF]
    · rw [hv', take_succ' _ _ hi', List.map_append, ← e2, ← hg, List.map_singleton, ← hf']; simp [elsK]
  · rintro it it' ⟨u, v⟩ en ⟨-, -, r1, e1, e2⟩
    unfold batch.Batch.attempt_loop1.body
    simp only [en, bind_tc_ok]
    rw [List.take_of_length_le (by omega)] at e1 e2
    exact (spec_ok _).2 ⟨_, rfl, rfl, r1, e1, e2⟩

theorem own_mask_spec (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (k : Usize) {m : List ℕ} (h : HoldsN z.val.val m) (hk : k.val < 64)
    (hl : (k.val + 1) * 1280 ≤ m.length) (u) (hu : u.val = []) :
    batch.Batch.attempt_loop2 ⟨0#usize, profile.NONCE⟩ z k u ⦃ a => a.val.map (·.val) = (chunk m 1280 k.val).map fun a : ℕ => Fips204.modpm a q ⦄ := by
  have N := nonce_val
  have lz : z.val.val.length = m.length := by rw [← h.2, nats, List.length_map]
  have lc : (chunk m 1280 k.val).length = 1280 := chunk_length (by omega)
  unfold batch.Batch.attempt_loop2
  refine index_loop _ (fun i (a : alloc.vec.Vec I32) => a.val.length = i ∧
    a.val.map (·.val) = ((chunk m 1280 k.val).take i).map fun a : ℕ => Fips204.modpm a q) _ _ _ _ (by simp) (by simp [hu]) ?_ ?_
  · rintro i it it' a hi en ⟨l1, e1⟩
    unfold batch.Batch.attempt_loop2.body
    simp only [en, bind_tc_ok]
    refine spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
    step as ⟨j, hj⟩
    rw [N] at hj hi
    step as ⟨j', hj'⟩
    refine spec_bind (read_vec _ _ (by rw [hc]; omega)) fun x hx => ?_
    refine spec_bind (Mldsa.centre_spec x (by rw [hx, hc]; exact red_get h.1 _)) fun g hg => ?_
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by simp [ha', l1], ?_⟩
    rw [ha', take_succ' _ _ (by omega), List.map_append, List.map_append, e1, List.map_singleton, List.map_singleton, hg, hx, hc, ← nats_get, h.2,
      hj', hj, chunk, getElem!_pos (List.take _ _) _ (by simp; omega), List.getElem_take, List.getElem_drop, getElem!_pos m _ (by omega)]
  · rintro it it' a en ⟨-, e1⟩
    unfold batch.Batch.attempt_loop2.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at e1⟩

theorem holdsBits_nil (m : ℕ) : HoldsBits m [] [] := ⟨[], ⟨rfl, fun _ _ _ _ h => by simp at h, rfl⟩, rfl⟩

theorem attempt_spec (W : Words64) (h : Prepares sh b y) (k j : Usize) (hk : k.val < attempts y.order) (hj : y.rank = some j.val)
    {v : Attempt} (e : attempt sh.group.profile y j.val k.val = .ok v) :
    batch.Batch.attempt b sh.group.profile k j ⦃ z => IsAttempt (deg sh.group.profile) z v ⦄ := by
  have lays := h.layout.2
  have L := h.live W
  have row := lays.row
  have fl := lays.from_length
  have N := nonce_val
  have C := core_val
  obtain ⟨jt, me⟩ := h.rank_lt hj
  have tl : T sh.group.profile ≤ 9 := by have := row.f_le; unfold T; omega
  simp only [attempt, bind_ok, pure_ok, need_ok] at e
  obtain ⟨w, ew, -, ⟨t, tf, tk, td, lm, ld, lj⟩, listed, el, rfl⟩ := e
  unfold batch.Batch.attempt
  refine spec_bind (small_spec row) fun sm hsm => spec_bind (t_spec row) fun _ _ => spec_bind (t_spec row) fun _ _ => ?_
  rw [h.layout.1]
  refine spec_bind (digits_spec L lays k sm.m hk hsm.2.1 ew) ?_
  rintro ⟨p1, l, z⟩ ⟨rfl, rfl, hz⟩
  refine spec_bind (t_spec row) fun n hn => spec_bind (zetas_spec L lays k n hk hn t _ _ rfl rfl) ?_
  rintro ⟨l, zeta, bz⟩ ⟨rfl, z1, z2, z3⟩
  refine spec_bind (own_mask_spec b.mask k h.masks.1 (by omega) (by rw [lm]; omega) _ rfl) fun mask hmask => ?_
  refine spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
  have lj' := h.joint.1.length
  step as ⟨emp, hemp⟩
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U32 => HoldsQ z.val (chunk y.joint 1280 k.val)) ?_ fun joint hjoint => ?_
  · split
    · have : y.joint = [] := List.eq_nil_of_length_eq_zero (by rw [← lj', ← hc]; simp_all)
      exact (spec_ok _).2 (by simp [this, chunk, HoldsQ, Red])
    · have : y.joint.length = attempts y.order * 1280 := by
        split at lj
        · exact lj
        · rw [← hc, lj] at lj'; simp_all
      refine spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
      exact spec_mono (last_run _ (fun _ => rfl) c _ k N (by omega) (by omega) (by rw [hc]; omega)) fun w hw => by
        rw [hw, hc]; exact h.joint.1.chunk ..
  refine spec_bind (Pₘ := fun s : Slice U64 => HoldsBits (Batch.deg y.x.plan) s.val listed ∧
    (listed = [] ∨ listed.length = attempts y.order * T sh.group.profile)) ?_ fun s hs => ?_
  · unfold voids at el
    cases ev : y.layout.voids with
    | none => rw [ev] at el; cases el; exact (spec_ok _).2 ⟨holdsBits_nil _, .inl rfl⟩
    | some u => rw [ev] at el; exact spec_mono (shown_bits_spec L u el) fun s h => ⟨h.1, .inr h.2⟩
  refine spec_bind (t_spec row) fun n' hn' => ?_
  have lc : y.layout.from.len.val = attempts y.order := fl.1
  refine spec_bind (void_spec s n' y.layout.from.len k hs.1 (by rw [lc, hn']; exact hs.2) (by omega) (by omega) (by omega)) fun void hvoid => ?_
  have ld' : b.difference.val.length = attempts y.order * 1536 := by rw [← ld, ← h.difference, nats, List.length_map]
  refine copy_run _ (fun _ => rfl) b.difference _ k C (by omega) (by omega) (by omega) fun d hd => ?_
  have hj' : j.val < y.layout.tags.val.length := by rw [lays.tags.1]; exact jt
  obtain ⟨a, c'⟩ := lays.tags.2 j.val hj'
  rw [← getElem!_pos y.layout.tags.val j.val hj', me] at a c'
  have own : SeedEngine.Batch.Build.word sh.me.val = b.run.me := UScalar.eq_of_val_eq (by
    rw [h.run.1.fixed.2.1, h.run.2.2]; exact usize_mk_val _ (by scalar_tac))
  refine spec_bind (read_vec _ _ hj') fun g hg => ?_
  rw [← hg] at a c' tf tk
  have pf := (((tells W b.run _ L.ok L.runs).2.2.2.2 g.residues.1).2.2.1 a.1.1).2.1
  have pk := (((tells W b.run _ L.ok L.runs).2.2.2.2 g.bits.1).2.2.1 c'.1.1).1
  rw [if_pos ⟨own ▸ a.1.2.1, a.1.2.2.2.2.2 ▸ td⟩] at pf
  rw [if_pos ⟨own ▸ c'.1.2.1, c'.1.2.2.2.2.2 ▸ td⟩] at pk
  have lf := (length_f (L.runs.store.handed.2 _ (L.runs.store.handed.1 ▸ a.1.1)) a.1.2.2.1 tf).trans a.1.2.2.2.1
  have lk := (length_k (L.runs.store.handed.2 _ (L.runs.store.handed.1 ▸ c'.1.1)) c'.1.2.2.1 tk).trans c'.1.2.2.2.1
  refine spec_bind pf fun s2 h2 => spec_bind (read_f s2 k h2 (by omega)) fun f hf => spec_bind (read_vec _ _ hj') fun g' hg' => ?_
  obtain rfl : g' = g := hg'.trans hg.symm
  refine spec_bind pk fun s3 h3 => ?_
  rw [AsK, if_pos c'.1.2.2.1] at h3
  refine spec_bind (read_k s3 k h3 (by omega)) fun f' hf' => (spec_ok _).2 ?_
  rw [hn', lc] at hvoid
  exact ⟨hvoid, by rw [hd, nats_chunk, h.difference], hz, ⟨z1, z2⟩, z3, ⟨hg ▸ hf, hg ▸ hf'⟩, hmask, hjoint⟩

end Refine.NunatakCores.Prep
