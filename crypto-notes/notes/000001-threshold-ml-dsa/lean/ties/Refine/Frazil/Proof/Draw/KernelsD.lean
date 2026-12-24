import Refine.Frazil.Proof.Draw.KernelsB
/-! # Planes, and the runs of blocks that a set gives -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop)

theorem lacks_spec (U : U32) (j : Usize) (h : j.val < 32) : draw.lacks U j ⦃ r => r = !U.val.testBit j.val ⦄ := by
  unfold draw.lacks
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok, spec_ok]
  have e : (i &&& 1#u32).val = (U.val.testBit j.val).toNat := by
    rw [UScalar.val_and, hi]; exact Refine.SeedEngine.Proof.Gr.bit_val ..
  simp only [Refine.SeedEngine.Proof.Roots.eq_val, e]
  cases U.val.testBit j.val <;> simp
theorem label_spec (W : Words64) (first g : Usize) (y : ℕ) (hy : y < 2 ^ 20) (hf : first.val = attemptAt y) (hg : g.val < 32) :
    draw.label first g ⦃ r => r.val = labelAt y g.val ⦄ := by
  have top := Refine.SeedEngine.Proof.usize_max W
  have h1 : sources.LABELS.val = 576 := by simp [sources.LABELS]
  have h2 : sources.LABEL_BLOCKS.val = 26 := by simp [sources.LABEL_BLOCKS]
  unfold draw.label
  unfold attemptAt at hf
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [h2] at hb
  step as ⟨c, hc⟩
  unfold labelAt attemptAt
  omega
theorem has_spec (s : draw.Sums) (j : Usize) : draw.Sums.has s j ⦃ r => (r = true ↔ j.val ∈ nats s.garblers.val) ⦄ := by
  unfold draw.Sums.has draw.Sums.has_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ ∃ g < k, (s.garblers.val[g]!).val = j.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' y hg nx p
    have hg : g.val < s.garblers.val.length := by simpa using hg
    simp only [draw.Sums.has_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget _ g hg]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Refine.SeedEngine.Proof.Roots.upto_succ, ← p, Bool.or_eq_true, decide_eq_true_eq, Refine.SeedEngine.Proof.Roots.eq_val]
  · rintro it it' y nx p
    simp only [draw.Sums.has_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p.trans ?_⟩
    have := Refine.SeedEngine.Proof.Roots.mem_nats s.garblers.val (· = j.val)
    simpa using this.symm

/-- Rows of one length, end to end. -/
theorem grid_eq (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range m).flatMap fun c => (List.range n).map (f c)) = (List.range (m * n)).map fun k => f (k / n) (k % n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    show _ = f ((m * n + i) / n) ((m * n + i) % n)
    rw [Nat.mul_comm m, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
theorem range_at (n : ℕ) (f : ℕ → ℕ) {i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_map, List.getElem_range]

theorem kit_planes_words (W : Words64) (k : draw.Kits) (m : Usize) (hm : m.val ≤ 8) (h : k.scaled.val.length < 2 ^ 32) : draw.Kits.planes k m ⦃ r =>
    nats r.val = (List.range m.val).flatMap fun c => (List.range k.scaled.val.length).map fun i => nth (k.scaled.val[i]!).val c ⦄ := by
  have top := Refine.SeedEngine.Proof.usize_max W
  have small : m.val * k.scaled.val.length ≤ 8 * 2 ^ 32 := Nat.mul_le_mul hm h.le
  unfold draw.Kits.planes draw.Kits.planes_loop
  step as ⟨n, hn⟩
  have hn : n.val = m.val * k.scaled.val.length := by simpa using hn
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  have ol : out.val.length = n.val := ol
  refine spec_mono (rewrite_loop _ (fun j v => v.val = nth (k.scaled.val[j % k.scaled.val.length]!).val (j / k.scaled.val.length)) _ out
    (by simp) ?_ ?_) fun r ⟨l, p⟩ => ?_
  · rintro i it it' y hi nx l -
    have hi : i.val < m.val * k.scaled.val.length := by simpa [ol, hn] using hi
    have l : y.val.length = m.val * k.scaled.val.length := by simpa [ol, hn] using l
    have pos : 0 < k.scaled.val.length := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have row : i.val / k.scaled.val.length < m.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have col := Nat.mod_lt i.val pos
    simp only [draw.Kits.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ha : a.val = i.val % k.scaled.val.length := by simpa using ha
    rw [vget' _ a (by omega)]
    simp only [bind_tc_ok]
    step as ⟨b, hb⟩
    have hb : b.val = i.val / k.scaled.val.length := by simpa using hb
    rw [aget _ b (by simp; omega)]
    simp only [bind_tc_ok]
    rw [vmut' y i (by omega)]
    simp only [bind_tc_ok, lift, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, by rw [U32.cast_U64_val_eq, nth, nats_at, ha, hb], rfl⟩
  · rintro it it' y nx
    simp only [draw.Kits.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have l : r.val.length = m.val * k.scaled.val.length := by simpa [ol, hn] using l
    rw [grid_eq]
    refine nats_ext (by simpa using l) fun j hj => ?_
    rw [nth, nats_at, p j (by simpa [ol, hn, l] using hj), range_at _ _ (by omega)]

theorem slot_planes_words (W : Words64) (x : draw.Slot) (m : Usize) (hm : m.val ≤ 8) (h : x.sums.val.length < 2 ^ 32)
    (hr : ∀ s ∈ x.sums.val, s.ring.val.length = m.val * 256) : draw.Slot.planes x m ⦃ r => nats r.val = (List.range m.val).flatMap fun c =>
      (List.range (256 * x.sums.val.length)).map fun k => nth ((x.sums.val.map (·.ring.val))[k / 256]!) (256 * c + k % 256) ⦄ := by
  have top := Refine.SeedEngine.Proof.usize_max W
  have hN := N_val
  have small : m.val * 256 * x.sums.val.length ≤ 8 * 256 * 2 ^ 32 := Nat.mul_le_mul (by omega) h.le
  unfold draw.Slot.planes draw.Slot.planes_loop
  step as ⟨n0, hn0⟩
  rw [hN] at hn0
  have : n0.val * (alloc.vec.Vec.len x.sums).val ≤ Usize.max := by simp only [vec_len_val, hn0]; omega
  step as ⟨n, hn⟩
  have hn : n.val = m.val * (256 * x.sums.val.length) := by rw [hn, hn0, vec_len_val, Nat.mul_assoc]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  have ol : out.val.length = n.val := ol
  refine spec_mono (rewrite_loop _ (fun j v => v.val = nth ((x.sums.val.map (·.ring.val))[j / 256 % x.sums.val.length]!)
    (256 * (j / 256 / x.sums.val.length) + j % 256)) _ out (by simp) ?_ ?_) fun r ⟨l, p⟩ => ?_
  · rintro i it it' y hi nx l -
    have hi : i.val < m.val * (256 * x.sums.val.length) := by simpa [ol, hn] using hi
    have l : y.val.length = m.val * (256 * x.sums.val.length) := by simpa [ol, hn] using l
    have pos : 0 < x.sums.val.length := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have row : i.val / 256 / x.sums.val.length < m.val := by
      rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have col := Nat.mod_lt (i.val / 256) pos
    simp only [draw.Slot.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = i.val / 256 % x.sums.val.length := by rw [hb, ha, hN, vec_len_val]
    step as ⟨s, hs⟩
    have sl := hr s (hs ▸ List.getElem_mem _)
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have hd : d.val = i.val / 256 / x.sums.val.length := by rw [hd, hc, hN, vec_len_val]
    step as ⟨e, he⟩
    step as ⟨f, hf⟩
    rw [hN] at he hf
    step as ⟨g, hg⟩
    rw [vget' _ g (by omega)]
    simp only [bind_tc_ok]
    rw [vmut' y i (by omega)]
    simp only [bind_tc_ok, lift, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, ?_, rfl⟩
    rw [U32.cast_U64_val_eq, nth, nats_at, hg, he, hf, hd, ← hb, getElem!_pos (x.sums.val.map _) b.val (by simp; omega), List.getElem_map, hs]
  · rintro it it' y nx
    simp only [draw.Slot.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have l : r.val.length = m.val * (256 * x.sums.val.length) := by simpa [ol, hn] using l
    rw [grid_eq]
    refine nats_ext (by simpa using l) fun j hj => ?_
    rw [nth, nats_at, p j (by simpa [ol, hn, l] using hj), range_at _ _ (by omega), Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul]

theorem labelRuns_last (block owner : ℕ → ℕ) (U n : ℕ) : labelRuns block owner U 0 (n + 1) =
    labelRuns block owner U 0 n ++ if U.testBit (owner n) then [] else [(block n, 26)] := by
  unfold labelRuns
  rw [List.range'_concat, List.filter_append, List.map_append]
  cases h : U.testBit (owner n) <;> simp [h]
theorem runsOf_push (v : List (Usize × Usize)) (a b : Usize) : runsOf (v ++ [(a, b)]) = runsOf v ++ [(a.val, b.val)] := by simp [runsOf]
theorem blocks_val : sources.LABEL_BLOCKS.val = 26 := by simp [sources.LABEL_BLOCKS]

theorem runs_spec (W : Words64) {p : Profile} {τ y : ℕ} (hy : y < 2 ^ 20) (s : draw.Sums) (hs : Named p τ y s)
    (ho : (owners p τ y).length ≤ 11 ∧ ∀ j ∈ owners p τ y, j < 32) (U : U32) (blocks : Usize) (hb : blocks.val = blocksOf p)
    (runs : alloc.vec.Vec (Usize × Usize)) (hr : runs.val.length < 2 ^ 30) : draw.Sums.runs s U blocks runs ⦃ r =>
      r.val.length ≤ runs.val.length + 12 ∧ runsOf r.val = runsOf runs.val ++ attemptRuns p τ y U.val ⦄ := by
  have big := usize_big
  have gl : s.garblers.val.length = (owners p τ y).length := by rw [← hs.garblers, nats_length]
  unfold draw.Sums.runs draw.Sums.runs_loop
  step as ⟨v, hv⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec (Usize × Usize)) => r.val.length ≤ runs.val.length + 1 + k ∧ runsOf r.val =
    runsOf runs.val ++ (attemptAt y, blocksOf p) :: labelRuns (labelAt y) ((owners p τ y)[·]!) U.val 0 k) _ _ _ _ (by simp)
    ⟨by simp [hv], by rw [hv, runsOf_push, hs.first, hb]; simp [labelRuns]⟩ ?_ ?_
  · rintro g it it' z hg nx ⟨l, e⟩
    have hg : g.val < s.garblers.val.length := by simpa using hg
    have own : (s.garblers.val[g.val]!).val = (owners p τ y)[g.val]! := by rw [← hs.garblers, nats_at]
    have lt : (s.garblers.val[g.val]!).val < 32 := by
      rw [own, getElem!_pos (owners p τ y) g.val (by omega)]; exact ho.2 _ (List.getElem_mem _)
    simp only [draw.Sums.runs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget _ g hg]
    refine spec_bind (lacks_spec U _ lt) fun b hb' => ?_
    rw [own] at hb'
    split
    · rename_i c
      refine spec_bind (label_spec W _ g y hy hs.first (by omega)) fun a ha => ?_
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw]; omega, ?_⟩
      rw [hw, runsOf_push, e, labelRuns_last, if_neg (by simpa [hb'] using c), ha, blocks_val, List.append_assoc, List.cons_append]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [e, labelRuns_last, if_pos (by simpa [hb'] using c), List.append_nil]
  · rintro it it' z nx ⟨l, e⟩
    simp only [draw.Sums.runs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_len_val, gl] at l e
    exact (spec_ok _).2 ⟨_, rfl, by omega, e⟩

theorem slot_items (p : Profile) (count s : ℕ) (h : 1 ≤ p.slots.val) : inSlot p count s ≤ count ∧
    ∀ i < inSlot p count s, p.slots.val * i + s < count := by
  have key : ∀ i < inSlot p count s, p.slots.val * i + s < count := fun i hi => by
    rw [inSlot, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le h, Nat.succ_mul, Nat.mul_comm] at hi; omega
  refine ⟨?_, key⟩
  by_contra c
  have := key count (by omega)
  have := Nat.le_mul_of_pos_left count h
  omega

theorem list_spec {σ : Source} {p : Profile} (G : Good σ p) (o : Order) (ho : Admits p o) (s a : ℕ) (hs : s < p.slots.val) (x : draw.Slot)
    (hx : InSlot σ p o s a x) (U : U32) (blocks : Usize) (hb : blocks.val = blocksOf p) :
    draw.Slot.list x U blocks ⦃ r => r = { x with runs := r.runs } ∧ runsOf r.runs.val = slotRuns p o s U.val ⦄ := by
  have big := usize_big
  obtain ⟨-, -, n25, -, f8, -, s1, -, -, -, -, -, -, -, -, -, -, gs⟩ := G.sizes
  obtain ⟨a128, k512, -⟩ := id ho
  obtain ⟨al, ai⟩ := slot_items p o.attempts.val s s1
  obtain ⟨kl, -⟩ := slot_items p (madeKits p o) s s1
  have mk : madeKits p o ≤ 512 := by unfold madeKits; split <;> omega
  have ow : stepOwners p s ≤ 25 := by unfold stepOwners ifTwo; split_ifs <;> omega
  have fl : x.kits.firsts.val.length = inSlot p (madeKits p o) s := by rw [← nats_length, hx.kits.firsts]; simp
  have sl := hx.sums.1
  unfold draw.Slot.list
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Usize × Usize) => v.val.length ≤ 1536 ∧ runsOf v.val =
    (List.range (inSlot p o.attempts.val s)).flatMap fun i => attemptRuns p o.turn.val (p.slots.val * i + s) U.val) ?_ fun v1 ⟨l1, e1⟩ => ?_
  · unfold draw.Slot.list_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => v.val.length ≤ 12 * k ∧ runsOf v.val =
      (List.range k).flatMap fun i => attemptRuns p o.turn.val (p.slots.val * i + s) U.val) _ _ _ _ (by simp) ⟨by simp, by simp [runsOf]⟩ ?_ ?_
    · rintro i it it' z hi nx ⟨l, e⟩
      have hi : i.val < x.sums.val.length := by simpa using hi
      simp only [draw.Slot.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨t, ht⟩
      have named := (hx.sums.2 i.val hi).named
      have := ai i.val (by omega)
      refine spec_bind (runs_spec G.words (by omega) t (ht ▸ named) ?_ U blocks hb z (by omega)) fun r ⟨rl, re⟩ =>
        (spec_ok _).2 ⟨_, rfl, by omega, by rw [re, e, List.range_succ, List.flatMap_append, List.flatMap_singleton]⟩
      unfold owners
      split
      · simp
      · obtain ⟨g1, -, g3⟩ := gs o.turn.val (p.slots.val * i.val + s)
        exact ⟨by omega, fun j hj => by have := g3 j hj; omega⟩
    · rintro it it' z nx ⟨l, e⟩
      simp only [draw.Slot.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, sl] at l e
      exact (spec_ok _).2 ⟨_, rfl, by omega, e⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Usize × Usize) => v.val.length ≤ 2048 ∧ runsOf v.val = runsOf v1.val ++
    (List.range (inSlot p (madeKits p o) s)).map fun i => (kitAt (p.slots.val * i + s), 1)) ?_ fun v2 ⟨l2, e2⟩ => ?_
  · unfold draw.Slot.list_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => v.val.length ≤ 1536 + k ∧ runsOf v.val = runsOf v1.val ++
      (List.range k).map fun i => (kitAt (p.slots.val * i + s), 1)) _ _ _ _ (by simp) ⟨l1, by simp⟩ ?_ ?_
    · rintro i it it' z hi nx ⟨l, e⟩
      have hi : i.val < x.kits.firsts.val.length := by simpa using hi
      simp only [draw.Slot.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget _ i hi]
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw]; omega, ?_⟩
      rw [hw, runsOf_push, e, List.range_succ, List.map_append, List.append_assoc, ← nats_at, hx.kits.firsts, range_at _ _ (by omega)]
      rfl
    · rintro it it' z nx ⟨l, e⟩
      simp only [draw.Slot.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, fl] at l e
      exact (spec_ok _).2 ⟨_, rfl, by omega, e⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Usize × Usize) => runsOf v.val = runsOf v2.val ++ labelRuns stepAt id U.val 0 (stepOwners p s))
    ?_ fun v3 e3 => (spec_ok _).2 ⟨rfl, by rw [e3, e2, e1, slotRuns]⟩
  unfold draw.Slot.list_loop2
  have ov := hx.owners
  refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => v.val.length ≤ 2048 + k ∧ runsOf v.val = runsOf v2.val ++
    labelRuns stepAt id U.val 0 k) _ _ _ _ (by simp) ⟨l2, by simp [labelRuns]⟩ ?_ ?_
  · rintro j it it' z hj nx ⟨l, e⟩
    simp only [draw.Slot.list_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (lacks_spec U j (by omega)) fun b hb' => ?_
    split
    · rename_i c
      refine spec_bind (Sources.step_spec G.words j (by omega)) fun t ht => ?_
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw]; omega, ?_⟩
      rw [hw, runsOf_push, e, labelRuns_last, if_neg (by simpa [hb'] using c), ht, blocks_val, List.append_assoc]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [e, labelRuns_last, if_pos (by simpa [hb'] using c), List.append_nil]
  · rintro it it' z nx ⟨l, e⟩
    simp only [draw.Slot.list_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ov ▸ e⟩

end Refine.Frazil.Draw
