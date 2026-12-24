import Refine.Frazil.Proof.Draw.Attempt
import Refine.Frazil.Proof.Draw.Weights
/-! # All pieces of one slot from one set -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Gr (nats_at)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem inSlot_iff {count s i : ℕ} (hs : s < p.slots.val) : i < inSlot p count s ↔ p.slots.val * i + s < count := by
  unfold inSlot
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul, Nat.mul_comm i]
  omega
omit X in
theorem mut_eq {T : Type} (v : alloc.vec.Vec T) : Std.lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, fun s => (⟨s⟩ : alloc.vec.Vec T)) := rfl
omit X in
theorem made_le {o : Order} (ho : Admits p o) : madeKits p o ≤ 512 := by
  have := ho.1; have := ho.2.1; unfold madeKits; split <;> omega
omit X in
theorem stepOwners_le (G : Good σ p) (s : ℕ) : stepOwners p s ≤ 25 := by
  have := G.sizes.2.2.1; unfold stepOwners ifTwo; split <;> [split; skip] <;> omega
omit X in
theorem blocks_flat (l : List ℕ) (f : ℕ → List (ℕ × ℕ)) (b : ℕ) (h : ∀ i, blocksIn (f i) ≤ b) : blocksIn (l.flatMap f) ≤ l.length * b := by
  induction l with
  | nil => simp [blocksIn]
  | cons x l ih =>
    have := h x
    simp only [blocksIn, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul] at *
    omega
omit X in
theorem slotRuns_fit (G : Good σ p) {o : Order} (ho : Admits p o) {s : ℕ} (hs : s < p.slots.val) (U : ℕ) : Short (slotRuns p o s U) ∧
    2 * blocksIn (slotRuns p o s U) ≤ inSlot p o.attempts.val s * (2 * blocksOf p + 52 * (late p + 1)) + 2 * inSlot p (madeKits p o) s +
      52 * stepOwners p s := by
  have f8 := G.sizes.2.2.2.2.1
  have one := G.sizes.2.2.2.2.2.2.1
  have b576 : blocksOf p ≤ 576 := by unfold blocksOf; split <;> omega
  have so := stepOwners_le G s
  have mk := made_le ho
  have a128 := ho.1
  have each (i : ℕ) : blocksIn (attemptRuns p o.turn.val (p.slots.val * i + s) U) ≤ blocksOf p + 26 * (late p + 1) := by
    have := labelRuns_blocks (labelAt (p.slots.val * i + s)) ((owners p o.turn.val (p.slots.val * i + s))[·]!) U 0
      (owners p o.turn.val (p.slots.val * i + s)).length
    have := (owners_facts G o.turn.val (p.slots.val * i + s)).1
    simp only [attemptRuns, blocksIn, List.map_cons, List.sum_cons] at *
    omega
  have h1 := blocks_flat (List.range (inSlot p o.attempts.val s)) _ _ each
  have h3 := labelRuns_blocks stepAt id U 0 (stepOwners p s)
  have le (c : ℕ) : inSlot p c s ≤ c := by
    by_contra g
    have := (inSlot_iff (count := c) hs).1 (show c < _ by omega)
    have := Nat.le_mul_of_pos_left c one
    omega
  have l1 := le o.attempts.val
  have l2 := le (madeKits p o)
  have all : blocksIn (slotRuns p o s U) ≤ inSlot p o.attempts.val s * (blocksOf p + 26 * (late p + 1)) + inSlot p (madeKits p o) s +
      26 * stepOwners p s := by
    simp only [slotRuns, blocksIn, List.map_append, List.sum_append, List.map_map, List.length_range] at *
    have : ((List.range (inSlot p (madeKits p o) s)).map ((fun x : ℕ × ℕ => x.2) ∘ fun i => (kitAt (p.slots.val * i + s), 1))).sum =
        inSlot p (madeKits p o) s := by simp [Function.comp_def]
    omega
  have : inSlot p o.attempts.val s * (blocksOf p + 26 * (late p + 1)) ≤ 128 * 1000 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨⟨fun r hr => ?_, by omega⟩, by nlinarith⟩
  simp only [slotRuns, attemptRuns, labelRuns, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.mem_filter,
    List.mem_range'_1] at hr
  rcases hr with (⟨i, hi, rfl | ⟨g, ⟨hg, -⟩, rfl⟩⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, -⟩, rfl⟩
  · have := (inSlot_iff hs).1 hi; simp only [attemptAt]; omega
  · have := (inSlot_iff hs).1 hi
    have := (owners_facts G o.turn.val (p.slots.val * i + s)).1
    simp only [labelAt, attemptAt]; omega
  · have := (inSlot_iff hs).1 hi; simp only [kitAt]; omega
  · simp only [stepAt]; omega

theorem attempts_loop (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a.val) {τ s count : ℕ} (hs : s < p.slots.val) (v : alloc.vec.Vec draw.Sums)
    (hy : ∀ i < v.val.length, p.slots.val * i + s < 2 ^ 20) (words : alloc.vec.Vec U64) (w : draw.Weights) (hw : IsWeights σ p s a.val count w)
    (hc : 0 < v.val.length → count = lanes p + 1)
    (hv : ∀ i (h : i < v.val.length), Summed σ p τ (p.slots.val * i + s) a.val (a.val % 2 ^ 14) v.val[i]) {rest : List (ℕ × ℕ)}
    (hx : Ahead (σ.tape a.val) words.val 0 (((List.range v.val.length).flatMap fun i => attemptRuns p τ (p.slots.val * i + s) U.val) ++ rest)) :
    draw.Task.add_set_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ t a v words U w 0#usize ⦃ t' v' x next => Ready σ p t' ∧ v'.val.length = v.val.length ∧
      (∀ i (h : i < v'.val.length), Summed σ p τ (p.slots.val * i + s) (a.val + 1) ((a.val + 1) % 2 ^ 14) v'.val[i]) ∧
      x.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.val next.val rest ⦄ := by
  unfold draw.Task.add_set_loop0
  refine index_loop _ (fun g (x : draw.Task × alloc.vec.Vec draw.Sums × alloc.vec.Vec U64 × Usize) => Ready σ p x.1 ∧
      x.2.1.val.length = v.val.length ∧
      (∀ i (h : i < x.2.1.val.length), Summed σ p τ (p.slots.val * i + s) (upTo a.val g i) (upTo a.val g i % 2 ^ 14) x.2.1.val[i]) ∧
      x.2.2.1.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.2.2.1.val x.2.2.2.val
        (((List.range' g (v.val.length - g)).flatMap fun i => attemptRuns p τ (p.slots.val * i + s) U.val) ++ rest)) _ _ _ _ (by simp)
    ⟨ht, rfl, hv, rfl, by rw [List.range_eq_range'] at hx; exact hx⟩ ?_ ?_
  · rintro g it it' ⟨t1, v1, x, n⟩ hg nx ⟨h0, h1, h2, h3, h4⟩
    have hg : g.val < v.val.length := by simpa using hg
    simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, mut_eq] at *
    step as ⟨u, back, hu, hback⟩
    rw [show v.val.length - g.val = v.val.length - (g.val + 1) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc] at h4
    have := h2 g.val (by omega)
    rw [show upTo a.val g.val g.val = a.val by simp [upTo], ← hu] at this
    refine spec_bind (add_attempt_spec R ha G t1 h0 a h U hU (hy _ hg) x.slice n w u
      (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, ← hc (by omega)]; exact hw) this h4) fun ⟨n', t2, x', u'⟩ ⟨k0, k1, k2, k3⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, k0, by simp [hback, h1], fun i hi => ?_, k2.trans h3, k3⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, List.length_set] at hi ⊢
    rw [List.getElem_set, upTo_update]
    split
    · subst ‹g.val = i›; simpa using k1
    · rw [Function.update_of_ne (Ne.symm ‹_›)]; exact h2 i hi
  · rintro it it' ⟨t1, v1, x, n⟩ nx ⟨h0, h1, h2, h3, h4⟩
    simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : (alloc.vec.Vec.len v).val = v.val.length := by simp
    rw [e] at h2 h4
    refine (spec_ok _).2 ⟨_, rfl, h0, h1, fun i hi => ?_, h3, by simpa using h4⟩
    have := h2 i hi
    rwa [show upTo a.val v.val.length i = a.val + 1 from if_pos (h1 ▸ hi)] at this

theorem kits_loop (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) {s n count : ℕ} (k : draw.Kits) (hy : ∀ i < n, p.slots.val * i + s < 2 ^ 20) (words : alloc.vec.Vec U64)
    (w : draw.Weights) («from» : Usize) (hw : IsWeights σ p s a.val count w) (hk : Kitted σ p s n (fun _ => a.val) k) {rest : List (ℕ × ℕ)}
    (hx : Ahead (σ.tape a.val) words.val «from».val (((List.range n).map fun i => (kitAt (p.slots.val * i + s), 1)) ++ rest)) :
    draw.Task.add_set_loop1 ⟨0#usize, alloc.vec.Vec.len k.firsts⟩ t a k words w «from» ⦃ k' x next => Kitted σ p s n (fun _ => a.val + 1) k' ∧
      x.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.val next.val rest ⦄ := by
  have e : (alloc.vec.Vec.len k.firsts).val = n := by simpa using congrArg List.length hk.firsts
  unfold draw.Task.add_set_loop1
  refine index_loop _ (fun g (x : draw.Kits × alloc.vec.Vec U64 × Usize) => Kitted σ p s n (upTo a.val g) x.1 ∧
      x.2.1.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.2.1.val x.2.2.val
        (((List.range' g (n - g)).map fun i => (kitAt (p.slots.val * i + s), 1)) ++ rest)) _ _ _ _ (by simp)
    ⟨hk.congr fun i _ => by simp [upTo], rfl, by rw [List.range_eq_range'] at hx; exact hx⟩ ?_ ?_
  · rintro g it it' ⟨k1, x, m⟩ hg nx ⟨h1, h2, h3⟩
    rw [e] at hg
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    rw [show n - g.val = n - (g.val + 1) + 1 by omega, List.range'_succ, List.map_cons, List.cons_append] at h3
    have w1 := h3.1.1
    have big := x.property
    simp only at w1
    step as ⟨m', hm'⟩
    refine spec_bind (vec_range x m m' (by omega) (by omega)) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
    have hold := h3.1.holds 0 1 le_rfl (x := m.val) (y := m'.val) (by omega) (by omega)
    refine spec_bind (add_kit_spec R ha G t ht a h u w k1 g ⟨hg, hy _ hg⟩ hw h1 (by simp [upTo]) ((show u.val = _ from hu) ▸ hold))
      fun ⟨u', k2⟩ ⟨lu, hk2⟩ => ?_
    step as ⟨n', hn'⟩
    refine ⟨_, rfl, hk2.congr fun i _ => upTo_update .., by rw [hback, List.length_setSlice!, h2], ?_⟩
    rw [hback, show n'.val = m.val + 2 * 1 by omega]
    exact h3.2.keeps (Keeps.put _ _ _) (by have : u'.val.length = 2 := lu; omega)
  · rintro it it' ⟨k1, x, m⟩ nx ⟨h1, h2, h3⟩
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [e] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => by simp [upTo, hi], h2, by simpa using h3⟩

theorem steps_loop (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a.val) {s b count : ℕ} (n : Usize) (hn : n.val = stepOwners p s)
    (words : alloc.vec.Vec U64) (w : draw.Weights) («from» : Usize) (hw : IsWeights σ p s a.val count w) (l : draw.Labels)
    (hl : Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => b) l) (hb : s = 0 → b = a.val)
    (hx : Ahead (σ.tape a.val) words.val «from».val (labelRuns stepAt id U.val 0 (stepOwners p s))) :
    draw.Task.add_set_loop2 ⟨0#usize, n⟩ t a words l U w «from» ⦃ x l' => x.val.length = words.val.length ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then a.val + 1 else b) l' ⦄ := by
  have so := stepOwners_le G s
  have hL := label_len
  unfold draw.Task.add_set_loop2
  refine index_loop _ (fun g (x : alloc.vec.Vec U64 × draw.Labels × Usize) => x.1.val.length = words.val.length ∧
      Ahead (σ.tape a.val) x.1.val x.2.2.val (labelRuns stepAt id U.val g (stepOwners p s - g)) ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (upTo b g) x.2.1) _ _ _ _ (by simp) ⟨rfl, hx, hl.congr fun g _ => by simp [upTo]⟩ ?_ ?_
  · rintro g it it' ⟨x, l1, m⟩ hg nx ⟨h1, h2, h3⟩
    rw [hn] at hg
    have s0 : s = 0 := by by_contra c; simp [stepOwners, c] at hg
    have hg' : g.val < ifTwo p p.n.val := by simpa [stepOwners, s0] using hg
    have two : ¬ Three p := fun c => by simp [ifTwo, c] at hg'
    obtain rfl := hb s0
    simp only [draw.Task.add_set_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    refine spec_bind (lacks_spec U g (by omega)) fun c hc => ?_
    rw [show stepOwners p s - g.val = stepOwners p s - (g.val + 1) + 1 by omega, labelRuns_succ] at h2
    rw [hc]
    cases c : U.val.testBit g.val
    · simp only [id, c, Bool.false_eq_true, if_false, List.singleton_append] at h2
      have w1 := h2.1.1
      have big := x.property
      simp only [Bool.not_false, if_true] at w1 ⊢
      refine spec_bind (step_spec G.words g (by omega)) fun i hi => ?_
      step as ⟨e, he⟩
      refine spec_bind (vec_range x m e (by omega) (by omega)) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
      have hold := h2.1.holds 0 26 le_rfl (x := m.val) (y := e.val) (by omega) (by omega)
      rw [Nat.add_zero] at hold
      refine spec_bind (add_label_spec R ha G two t ht a h i g g u w.m l1 ⟨hg', by simp only [stepOwners, s0, if_true] at so; omega⟩
        ⟨hi, by rw [hi]; unfold stepAt; omega⟩ rfl (fun _ _ e => e) (hU ▸ c) (hw.small two) h3 (by simp [upTo])
        (by rw [hi]; exact (show u.val = _ from hu) ▸ hold)) fun ⟨u', l'⟩ ⟨lu, hl'⟩ => ?_
      step as ⟨n', hn'⟩
      refine ⟨_, rfl, by rw [hback, List.length_setSlice!, h1], ?_, hl'.congr fun i _ => upTo_update ..⟩
      rw [hback, show n'.val = m.val + 2 * 26 by omega]
      exact h2.2.keeps (Keeps.put _ _ _) (by have : u'.val.length = 52 := lu; omega)
    · simp only [id, c, if_true, List.nil_append] at h2
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, (h3.skip G h (hU ▸ c) (by simp [upTo])).congr fun i _ => upTo_update ..⟩
  · rintro it it' ⟨x, l1, m⟩ nx ⟨h1, h2, h3⟩
    simp only [draw.Task.add_set_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h3.congr fun g hg => ?_⟩
    rw [hn]
    by_cases s0 : s = 0
    · simp [upTo, stepOwners, s0, hg, hb s0]
    · simp [upTo, stepOwners, s0]

theorem add_set_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) {o : Order} (ho : Admits p o) {s b : ℕ} (hs : s < p.slots.val)
    (t : draw.Task) (ht : Ready σ p t) (a : Usize) (h : a.val < σ.keys.sets.val.length) (x : draw.Slot) (hx : InSlot σ p o s a.val x)
    (l : draw.Labels) (hl : Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => b) l) (hb : s = 0 → b = a.val) :
    draw.Task.add_set t (σ.keys, a) x l ⦃ t' x' l' => Ready σ p t' ∧ InSlot σ p o s (a.val + 1) x' ∧
      Labelled σ p stepAt id (ifTwo p p.n.val) (fun _ => if s = 0 then a.val + 1 else b) l' ⦄ := by
  obtain ⟨hsets, -, hread⟩ := (Sources.hands G.words X.toSeedEngine aes R.cipher σ.keys G.fit).2 t.pieces σ.title ht.pieces
  have l9 := G.sizes.2.1
  have a128 := ho.1
  have mk := made_le ho
  unfold draw.Task.add_set
  simp only [Std.uncurry_apply_pair]
  refine spec_bind hsets fun sets e => ?_
  have : a.val < sets.val.length := e ▸ h
  step as ⟨U, hU⟩
  have hU : U.val = σ.set a.val := by rw [Source.set, nats_at, ← e, hU, getElem!_pos]
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val ≤ lanes p + 1 ∧ (0 < x.sums.val.length → n.val = lanes p + 1)) ?_ fun n ⟨n1, n2⟩ => ?_
  · split
    · refine (spec_ok _).2 ⟨by simp, fun g => ?_⟩
      have : x.sums.val = [] := by simp_all
      simp [this] at g
    · rw [ht.fixed.1]
      refine spec_bind (Proof.lanes_on G.listed) fun i hi => ?_
      step as ⟨j, hj⟩
      omega
  refine spec_bind (Sources.form_spec σ a U G.fit h hU) fun V hV => ?_
  refine spec_bind (weights_spec G t ht x.«over» s a.val hx.weights h U hU V hV n n1) fun w hw => ?_
  refine spec_bind (list_spec G o ho s a.val hs x hx U t.blocks ht.fixed.2.2.2.2) fun x1 ⟨e1, runs⟩ => ?_
  obtain ⟨short, room⟩ := slotRuns_fit G ho hs U.val
  have ew : x1.words = x.words := by rw [e1]
  have es : x1.sums = x.sums := by rw [e1]
  have ek : x1.kits = x.kits := by rw [e1]
  have eo : x1.owners = x.owners := by rw [e1]
  have ev : x1.«over» = x.«over» := by rw [e1]
  refine spec_bind ((hread a h).1 (alloc.vec.Vec.deref x1.runs) x1.words (by rw [deref_val, runs]; exact short)
    (by rw [deref_val, runs, ew, hx.words]; exact room)) fun ⟨pc, words⟩ ⟨hp, hwords⟩ => ?_
  rw [deref_val, runs, ← ha] at hwords
  have ahead : Ahead (σ.tape a.val) words.val 0 (slotRuns p o s U.val) := ahead_of_words [] _ hwords
  have lw : words.val.length = x.words.val.length := by
    have := congrArg List.length hwords
    have le := ahead.le
    have rb : ∀ (t : Tape) (r : List (ℕ × ℕ)), (runBytes t r).length = 16 * blocksIn r := fun t r => by
      induction r with
      | nil => rfl
      | cons y r ih =>
        simp only [runBytes, blocksIn, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, Mldsa.read, List.length_ofFn]; omega
    rw [← hx.words] at room
    simp only [nats_length, List.length_append, wordsOf, List.length_map, List.length_range, List.length_drop, rb, ew] at this
    omega
  simp only [Std.uncurry_apply_pair]
  rw [slotRuns, List.append_assoc, ← hx.sums.1] at ahead
  rw [es, ek, eo, ev]
  refine spec_bind (attempts_loop R ha G { t with pieces := pc } ⟨ht.fixed, hp, ht.m, ht.large, ht.weights, ht.x⟩ a h U hU hs x.sums
    (fun i hi => by have := (inSlot_iff hs).1 (hx.sums.1 ▸ hi); omega) words w hw n2 hx.sums.2 ahead) fun ⟨t1, v1, w1, f1⟩ ⟨k0, k1, k2, k3, k4⟩ => ?_
  refine spec_bind (kits_loop R ha G t1 k0 a h x.kits (fun i hi => by have := (inSlot_iff hs).1 hi; omega) w1 w f1 hw hx.kits k4)
    fun ⟨k', w2, f2⟩ ⟨m1, m2, m3⟩ => ?_
  refine spec_bind (steps_loop R ha G t1 k0 a h U hU x.owners hx.owners w2 w f2 hw l hl hb m3) fun ⟨w3, l'⟩ ⟨q1, q2⟩ => ?_
  exact (spec_ok _).2 ⟨k0, ⟨hx.weights, ⟨k1.trans hx.sums.1, k2⟩, m1, hx.owners, q1.trans (m2.trans (k3.trans (lw.trans hx.words)))⟩, q2⟩

end Refine.Frazil.Draw
