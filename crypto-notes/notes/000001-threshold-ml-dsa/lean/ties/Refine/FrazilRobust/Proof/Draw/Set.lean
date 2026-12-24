import Refine.FrazilRobust.Proof.Draw.Adds
/-! # All pieces of one set, and the points at the end -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
/-- Runs of one length lie one after another. -/
theorem ahead_map {t : Tape} {l : List U64} {f : ℕ → ℕ} {c : ℕ} {rest : List (ℕ × ℕ)} (L : List ℕ) (n : ℕ) (h : Ahead t l n (L.map (f ·, c) ++ rest)) :
    (∀ i < L.length, WordsAt t l (n + 2 * c * i) (f L[i]!) c) ∧ Ahead t l (n + 2 * c * L.length) rest := by
  induction L generalizing n with
  | nil => exact ⟨by simp, h⟩
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨fun i hi => ?_, by rwa [List.length_cons, Nat.mul_succ, Nat.add_comm (2 * c * _), ← Nat.add_assoc]⟩
    rcases i with _ | i
    · exact h.1
    · have := h1 i (by simpa using hi)
      rwa [Nat.add_assoc, Nat.add_comm (2 * c), ← Nat.mul_succ] at this
omit X in
theorem blocks_runs (A B : List ℕ) : blocksIn (slotRuns A B) = 384 * A.length + B.length := by
  simp [slotRuns, blocksIn, Function.comp_def, Nat.mul_comm]
omit X in
theorem short_runs {A B : List ℕ} (h : Few A B) : Short (slotRuns A B) := by
  refine ⟨fun r hr => ?_, by have := h.1; rw [blocks_runs]; omega⟩
  simp only [slotRuns, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  · have := h.2.1 i hi
    rw [getElem!_pos A i hi] at this
    simp only [attemptAt]; omega
  · have := h.2.2 i hi
    rw [getElem!_pos B i hi] at this
    simp only [kitAt]; omega
omit X in
theorem run_spec {A B : List ℕ} (v : alloc.vec.Vec (Usize × Usize)) (hv : runsOf v.val = slotRuns A B) (i : Usize) (hi : i.val < A.length + B.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ r =>
      r.1.val = if i.val < A.length then attemptAt A[i.val]! else kitAt B[i.val - A.length]! ⦄ := by
  have l : v.val.length = A.length + B.length := by simpa [runsOf, slotRuns] using congrArg List.length hv
  step as ⟨r, hr⟩
  have := congrArg (·[i.val]?) hv
  simp only [runsOf, slotRuns, List.getElem?_map, List.getElem?_eq_getElem (l ▸ hi), ← hr, List.getElem?_append, List.length_map] at this
  split <;> rename_i c
  · rw [if_pos c, List.getElem?_eq_getElem c] at this
    rw [getElem!_pos A _ c]; simpa using congrArg (·.map (·.1)) this
  · rw [if_neg c, List.getElem?_eq_getElem (by omega)] at this
    rw [getElem!_pos B _ (by omega)]; simpa using congrArg (·.map (·.1)) this

theorem add_set_spec (R : Sound aes) (ha : σ.aes = aes) (G : Good σ p) {s : ℕ} {T A U B : List ℕ} (few : Few A B) (t : draw.Task) (ht : Ready σ p t)
    (a : Usize) (h : a.val < σ.keys.sets.val.length) (x : draw.Slot) (hx : InSlot σ p s T A U B a.val x) :
    draw.Task.add_set t a x ⦃ t' x' => Ready σ p t' ∧ InSlot σ p s T A U B (a.val + 1) x' ⦄ := by
  obtain ⟨hsets, -, hread⟩ := (Sources.hands G.words X.toSeedEngine aes R.cipher σ.keys G.fit).2 t.pieces σ.title ht.pieces
  have l9 := G.sizes.2.1
  have big := usize_big
  have f1 := few.1
  have eR : frazil.sources.R_COIN.val = 384 := by simp [frazil.sources.R_COIN]
  unfold draw.Task.add_set
  refine spec_bind hsets fun sets e => ?_
  have : a.val < sets.val.length := e ▸ h
  step as ⟨V, hV⟩
  have hV : V.val = σ.set a.val := by rw [Source.set, nats_at, ← e, hV, getElem!_pos]
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val ≤ lanes p + 1 ∧ (0 < x.sums.val.length → n.val = lanes p + 1)) ?_ fun n ⟨n1, n2⟩ => ?_
  · split
    · refine (spec_ok _).2 ⟨by simp, fun g => ?_⟩
      have : x.sums.val = [] := by simp_all
      simp [this] at g
    · have := ht.lanes
      step as ⟨j, hj⟩
      omega
  refine spec_bind (weights_spec G t ht x.«over» s a.val hx.weights h V hV n n1) fun w hw => ?_
  step as ⟨each, he⟩
  rw [eR] at he
  refine spec_bind ((hread a h).1 (alloc.vec.Vec.deref x.runs) x.words (by rw [deref_val, hx.runs]; exact short_runs few)
    (by rw [deref_val, hx.runs, hx.words, blocks_runs])) fun ⟨pc, words⟩ ⟨hp, hwords⟩ => ?_
  rw [deref_val, hx.runs, ← ha] at hwords
  have ahead : Ahead (σ.tape a.val) words.val 0 (slotRuns A B) := ahead_of_words [] _ hwords
  have lw : words.val.length = 2 * (384 * A.length + B.length) := by
    have := congrArg List.length hwords
    have rb : ∀ (t : Tape) (r : List (ℕ × ℕ)), (runBytes t r).length = 16 * blocksIn r := fun t r => by
      induction r with
      | nil => rfl
      | cons y r ih =>
        simp only [runBytes, blocksIn, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, Mldsa.read, List.length_ofFn]; omega
    simp only [nats_length, List.length_append, wordsOf, List.length_map, List.length_range, List.length_drop, rb, blocks_runs, hx.words] at this
    omega
  obtain ⟨atA, rest⟩ := ahead_map A 0 ahead
  obtain ⟨atB, -⟩ := ahead_map (rest := []) B _ (by rwa [List.append_nil])
  have sl := hx.sums.1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun z : draw.Task × alloc.vec.Vec draw.Sums => Ready σ p z.1 ∧ z.2.val.length = A.length ∧
    ∀ i (h : i < z.2.val.length), Summed σ p s A[i]! (a.val + 1) ((a.val + 1) % 2 ^ 14) z.2.val[i]) ?_ fun ⟨t1, v1⟩ ⟨k0, k1⟩ => ?_
  · unfold draw.Task.add_set_loop0
    refine index_loop _ (fun g (z : draw.Task × alloc.vec.Vec draw.Sums) => Ready σ p z.1 ∧ z.2.val.length = A.length ∧
      ∀ i (h : i < z.2.val.length), Summed σ p s A[i]! (upTo a.val g i) (upTo a.val g i % 2 ^ 14) z.2.val[i]) _ _ _ _ (by simp)
      ⟨⟨ht.lanes, hp, ht.m, ht.q, ht.large, ht.x⟩, hx.sums⟩ ?_ ?_
    · rintro g it it' ⟨t1, v1⟩ hg nx ⟨h0, h1, h2⟩
      have hg : g.val < A.length := by simpa [sl] using hg
      simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      rw [he] at e1 e3
      step as ⟨u, hu, _⟩
      refine spec_bind (run_spec _ hx.runs g (by omega)) fun ⟨b, _⟩ hb => ?_
      rw [if_pos hg] at hb
      step as ⟨z, back, hz, hback⟩
      have := h2 g.val (by omega)
      rw [show upTo a.val g.val g.val = a.val by simp [upTo], ← hz] at this
      refine spec_bind (add_attempt_spec R ha G t1 h0 a b h (few.2.1 _ hg) hb u w z (n2 (by omega) ▸ hw) this
        (hu ▸ (atA _ hg).holds 0 384 le_rfl (by omega) (by omega))) fun ⟨t2, z'⟩ ⟨k0, k1⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, k0, by simp [hback, h1], fun i hi => ?_⟩
      simp only [hback, alloc.vec.Vec.set_val_eq, List.length_set] at hi ⊢
      rw [List.getElem_set, upTo_update]
      split
      · subst ‹g.val = i›; simpa using k1
      · rw [Function.update_of_ne (Ne.symm ‹_›)]; exact h2 i hi
    · rintro it it' ⟨t1, v1⟩ nx ⟨h0, h1, h2⟩
      simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, h0, h1, fun i hi => ?_⟩
      have := h2 i hi
      rwa [show upTo a.val (alloc.vec.Vec.len x.sums).val i = a.val + 1 from if_pos (by rw [vec_len_val, sl, ← h1]; exact hi)] at this
  have e : (alloc.vec.Vec.len x.those).val = B.length := by rw [vec_len_val, ← nats_length, hx.places.2.1, hx.places.2.2.2]
  refine spec_bind (Pₘ := fun z : draw.Kits × alloc.vec.Vec U64 => Kitted σ s B (fun _ => a.val + 1) z.1 ∧ z.2.val.length = words.val.length) ?_
    fun ⟨k', w2⟩ ⟨m1, m2⟩ => (spec_ok _).2 ⟨k0, hx.weights, hx.places, k1, m1, hx.runs, m2.trans lw⟩
  unfold draw.Task.add_set_loop1
  refine index_loop _ (fun g (z : draw.Kits × alloc.vec.Vec U64) => Kitted σ s B (upTo a.val g) z.1 ∧
    Draw.Keeps (768 * A.length + 2 * g) z.2.val words.val) _ _ _ _ (by simp) ⟨hx.kits.congr fun i _ => by simp [upTo], rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro g it it' ⟨k1, y⟩ hg nx ⟨h1, h2, h3⟩
    rw [e] at hg
    have fl : (alloc.vec.Vec.len x.sums).val = A.length := by rw [vec_len_val, sl]
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨i1, e1⟩
    refine spec_bind (run_spec _ hx.runs i1 (by omega)) fun ⟨b, _⟩ hb => ?_
    rw [if_neg (by omega), show i1.val - A.length = g.val by omega] at hb
    step as ⟨i2, e2⟩
    rw [he, fl] at e2
    step as ⟨i3, e3⟩
    step as ⟨m, em⟩
    step as ⟨m', em'⟩
    refine spec_bind (vec_range y m m' (by omega) (by omega)) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
    have now : WordsAt (σ.tape a.val) y.val m.val (kitAt B[g.val]!) 1 := ⟨by omega, fun j hj => by
      rw [← (atB _ hg).2 j hj, nth_eq, nth_eq, h3 _ (by omega)]; congr 2; omega⟩
    refine spec_bind (add_kit_spec R ha G t1 k0 a b h u w k1 g ⟨hg, few.2.2 _ hg⟩ hb hw h1 (by simp [upTo])
      ((show u.val = _ from hu) ▸ now.holds 0 1 le_rfl (by omega) (by omega))) fun ⟨u', k2⟩ ⟨lu, hk2⟩ => ?_
    have put := Keeps.put y.val u'.val m.val
    refine (spec_ok _).2 ⟨_, rfl, hk2.congr fun i _ => upTo_update .., by rw [hback, put.1, h2], fun j hj => ?_⟩
    rw [hback, put.2 j (by have : u'.val.length = 2 := lu; omega), h3 j (by omega)]
  · rintro it it' ⟨k1, y⟩ nx ⟨h1, h2⟩
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => by simp [upTo, e, hi], h2.1⟩

omit X in
theorem finish_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {κ y c : ℕ} (s : draw.Sums)
    (hs : Summed σ p (y % κ) y σ.keys.sets.val.length c s) : draw.Task.finish t s ⦃ x _ => DrewAttempt σ p κ y x ⦄ := by
  obtain ⟨l2, l9, -, dg, -⟩ := G.sizes
  have hq : q < 2 ^ 32 := by decide
  have hL := ht.lanes
  unfold draw.Task.finish
  simp only [by_place_eq]
  refine spec_bind (fold_spec t ht G s hs) fun u ⟨hu, red, low⟩ => ?_
  refine spec_bind (by_place_spec _ _ (by omega) (by rw [deref_val]; exact ⟨hu.mu.mask.1, fun i hi => (red i hi).1.trans hq⟩)) fun v1 h1 => ?_
  refine spec_bind (by_place_spec _ _ (by omega) (by rw [deref_val]; exact ⟨hu.mu.lane.1, fun i hi => (red i hi).2.trans hq⟩)) fun v2 h2 => ?_
  refine spec_bind (cut_spec _) fun v4 h4 => ?_
  refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 _ fun _ _ => rfl) fun v3 h3 => (spec_ok _).2 ?_
  rw [deref_val, hL] at h1 h2
  rw [deref_val] at h4
  refine ⟨h1.trans (eq_residues (by simp) fun i hi => ?_), h2.trans (eq_residues (by simp) fun i hi => ?_), h4.trans ?_, ?_⟩
  · have lt := lane_place (lanes p) i (by omega) hi
    rw [range_at _ _ hi, ← Nat.mod_eq_of_lt (red _ lt).1, ← ZMod.val_natCast, (hu.mu.mask.2 _ lt).1]
    simp only [muAt, muString, laneStart, Nat.add_assoc]
    rfl
  · have lt := lane_place (lanes p) i (by omega) hi
    have m := Nat.mod_lt i (show 0 < lanes p by omega)
    rw [range_at _ _ hi, ← Nat.mod_eq_of_lt (red _ lt).2, ← ZMod.val_natCast,
      (hu.mu.lane.2 _ m _ ((in_lane (by omega) (by omega)).2 (by rw [Nat.div_add_mod]; exact hi))).1]
    simp only [muLane, muString, laneStart, Nat.add_assoc]
    rfl
  · rw [planes, grid_eq]
    refine List.ext_getElem (by simp [hu.r.ring.1]) fun k k1 k2 => ?_
    have k3 : k < σ.deg * 256 := by simpa using k2
    have e : along (genG σ.deg 17) σ.deg _ = rAt σ (y % κ) y (k % 256) := hu.r.ring.2 (k % 256) (by omega)
    simp only [List.getElem_map, List.getElem_range]
    rw [← e, coordsG, genG, SeedEngine.Proof.coordsOn_get (SeedEngine.Proof.monic_G dg 17) (SeedEngine.Proof.degree_G dg (by norm_num)) _ (by omega),
      Nat.div_add_mod, Draw.nth, getElem!_pos]
  · show nats v3.val = _
    rw [show v3.val = u.low.val from (congrArg (·.val) h3).symm.trans (deref_val _)]
    refine eq_residues (by simp [hu.r.halves.1]) fun i hi => ?_
    have := (hu.r.halves.2.2 i hi).1
    rw [(low i hi).2, Nat.mul_zero, Nat.add_zero] at this
    show nth u.low.val i = _
    rw [← Nat.mod_eq_of_lt (low i hi).1, ← ZMod.val_natCast, this]; rfl

end Refine.FrazilRobust.Proof.Values
