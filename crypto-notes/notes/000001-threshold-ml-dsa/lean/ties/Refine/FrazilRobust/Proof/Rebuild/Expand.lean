import Refine.FrazilRobust.Proof.Rebuild.Forms
import Refine.Frazil.Proof.Sources.Gather
/-! # Whole values and numbers, source by source -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open frazil.sources (Want)
open _root_.MoulinTables.Two (weigh)
variable {T U β : Type}

/-! ## The items of one source -/
/-- The items of source b, each with its place. -/
def picked (l : List (Usize × T)) (b : ℕ) : List ((Usize × T) × ℕ) := l.zipIdx.filter (·.1.1.val = b)
theorem picked_at {l : List (Usize × T)} {b x} (h : x ∈ picked l b) : l[x.2]? = some x.1 ∧ x.1.1.val = b := by
  simpa [picked, List.mem_zipIdx_iff_getElem?] using h
theorem mem_picked {l : List (Usize × T)} {b j} : j ∈ (picked l b).map (·.2) ↔ ∃ h : j < l.length, l[j].1.val = b := by
  simp only [List.mem_map]
  refine ⟨fun ⟨x, h, e⟩ => ?_, fun ⟨h, e⟩ => ⟨(l[j], j), by simp [picked, List.mem_zipIdx_iff_getElem?, e], rfl⟩⟩
  obtain ⟨h1, h2⟩ := picked_at h
  obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 (e ▸ h1)
  exact ⟨lt, e' ▸ h2⟩
theorem picked_nodup (l : List (Usize × T)) (b) : ((picked l b).map (·.2)).Nodup :=
  (List.filter_sublist.map _).nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..)
theorem picked_le (l : List (Usize × T)) (b) : (picked l b).length ≤ l.length := (List.length_filter_le ..).trans (by simp)
/-- A loop that notes the places and the contents of the items of source b. -/
theorem pick_loop (l : Slice (Usize × T)) (b : Usize) {body}
    (hs : ∀ (i : Usize) it it' (u : alloc.vec.Vec Usize) (v : alloc.vec.Vec T) (h : i.val < l.val.length), nextOf it = ok (some i, it') →
      body (it, u, v) = if l.val[i.val].1 = b then u.push i >>= fun u' => v.push l.val[i.val].2 >>= fun v' => ok (cont (it', u', v')) else ok (cont (it', u, v)))
    (hd : ∀ it it' u v, nextOf it = ok (none, it') → body (it, u, v) = ok (done (u, v))) :
    loop body (⟨0#usize, l.len⟩, .new _, .new _) ⦃ (r : alloc.vec.Vec Usize × alloc.vec.Vec T) =>
      nats r.1.val = (picked l.val b.val).map (·.2) ∧ r.2.val = (picked l.val b.val).map (·.1.2) ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize × alloc.vec.Vec T) => nats r.1.val = (picked (l.val.take k) b.val).map (·.2) ∧
    r.2.val = (picked (l.val.take k) b.val).map (·.1.2)) _ _ _ _ (by simp) (by simp [picked, nats]) ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have := l.property
    have := picked_le (l.val.take i.val) b.val
    have l1 := congrArg List.length h1
    have l2 := congrArg List.length h2
    simp only [nats_length, List.length_map, List.length_take] at l1 l2 this
    have nx : picked (l.val.take (i.val + 1)) b.val = picked (l.val.take i.val) b.val ++ if l.val[i.val].1 = b then [(l.val[i.val], i.val)] else [] := by
      rw [List.take_succ_eq_append_getElem hi, picked, List.zipIdx_append, List.filter_append]
      simp [picked, List.filter_cons, hi.le, UScalar.eq_equiv]
    rw [hs i it it' u v hi e, nx]
    split
    · step as ⟨u', hu⟩
      step as ⟨v', hv⟩
      exact ⟨_, rfl, by simp [hu, ← h1, nats], by simp [hv, ← h2]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' ⟨u, v⟩ e h
    rw [hd it it' u v e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem among_spec (l : Slice (Usize × Usize)) (b : Usize) : rebuild.among l b ⦃ r =>
    nats r.1.val = (picked l.val b.val).map (·.2) ∧ r.2.val = (picked l.val b.val).map (·.1.2) ⦄ :=
  pick_loop l b (fun i _ _ _ _ h e => by
    simp only [rebuild.among_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i h]; rfl) fun _ _ _ _ e => by simp [rebuild.among_loop.body, e]
theorem of_spec (l : Slice (Usize × Want)) (b : Usize) : rebuild.of l b ⦃ r =>
    nats r.1.val = (picked l.val b.val).map (·.2) ∧ r.2.val = (picked l.val b.val).map (·.1.2) ⦄ :=
  pick_loop l b (fun i _ _ _ _ h e => by
    simp only [rebuild.of_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i h]; rfl) fun _ _ _ _ e => by simp [rebuild.of_loop.body, e]
/-- A loop that writes at the places of these items. Q x old new holds of the cell of item x. -/
theorem scatter_loop [Inhabited U] (l : List (Usize × T)) (b : ℕ) (v : alloc.vec.Vec Usize) (hv : nats v.val = (picked l b).map (·.2)) (s : Slice U)
    (hl : s.val.length = l.length) (Q : ℕ → Usize × T → U → U → Prop) (fin : Slice U → β) {body}
    (hs : ∀ (i : Usize) it it' (x : Slice U) (h : i.val < v.val.length) (h' : i.val < (picked l b).length) (h'' : v.val[i.val].val < x.val.length),
      nextOf it = ok (some i, it') → x.val[v.val[i.val].val] = s.val[v.val[i.val].val]! → l[v.val[i.val].val]? = some (picked l b)[i.val].1 →
      body (it, x) ⦃ r => ∃ y, r = cont (it', x.set v.val[i.val] y) ∧ Q v.val[i.val].val (picked l b)[i.val].1 x.val[v.val[i.val].val] y ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done (fin x))) :
    loop body (⟨0#usize, v.len⟩, s) ⦃ r => ∃ x, r = fin x ∧ x.val.length = l.length ∧ ∀ j (h : j < l.length),
      if l[j].1.val = b then Q j l[j] s.val[j]! x.val[j]! else x.val[j]! = s.val[j]! ⦄ := by
  have lv : v.val.length = (picked l b).length := by simpa using congrArg List.length hv
  have nd := hv ▸ picked_nodup l b
  refine index_loop _ (fun k (x : Slice U) => x.val.length = l.length ∧ ∀ j (h : j < l.length),
    if j ∈ (nats v.val).take k then Q j l[j] s.val[j]! x.val[j]! else x.val[j]! = s.val[j]!) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    have ej : v.val[i.val].val = (picked l b)[i.val].2 := by simpa [nats, hi, lv ▸ hi] using congrArg (·[i.val]?) hv
    have at' := (picked_at (List.getElem_mem (lv ▸ hi))).1
    rw [← ej] at at'
    obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 at'
    have ni : i.val < (nats v.val).length := by simpa using hi
    have en : (nats v.val)[i.val] = v.val[i.val].val := by simp [nats]
    have new : v.val[i.val].val ∉ (nats v.val).take i.val := fun c => by
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 c
      have := (List.Nodup.getElem_inj_iff nd).1 (e.trans en.symm)
      omega
    have same := h2 _ lt
    rw [if_neg new, getElem!_pos x.val _ (by omega)] at same
    refine spec_mono (hs i it it' x hi (lv ▸ hi) (by omega) e same at') ?_
    rintro _ ⟨y, rfl, q⟩
    refine ⟨_, rfl, by simpa using h1, fun j h => ?_⟩
    simp only [List.take_succ_eq_append_getElem ni, en, List.mem_append, List.mem_singleton, Slice.set_val_eq]
    by_cases c : j = v.val[i.val].val
    · subst c
      rwa [if_pos (.inr rfl), SeedEngine.Proof.Roots.set_same (by omega), ex, ← same]
    · rw [SeedEngine.Proof.Roots.set_other _ (Ne.symm c)]
      simpa [c] using h2 j h
  · rintro it it' x e ⟨h1, h2⟩
    rw [hd it it' x e]
    refine (spec_ok _).2 ⟨_, rfl, x, rfl, h1, fun j h => ?_⟩
    have := h2 j h
    rw [List.take_of_length_le (by simp), hv] at this
    simpa only [mem_picked, h, exists_true_left] using this

variable [X : Ext] {aes : Cipher} {k : Keys}
/-! ## Whole values -/
theorem pass_spec (S : Sound aes) (hk : Seeded k) (w : rebuild.Wants) (b : Usize) (rid : Digest) (x : Slice seed_engine.k.K) (y : Slice seed_engine.large.Six)
    (h1 : Placed (w.k.val.map (·.2))) (h2 : Placed (w.p.val.map (·.2))) (h3 : ∀ x ∈ w.k.val, x.2.slot.val < k.terms.slots.val)
    (lx : x.val.length = w.k.val.length) (ly : y.val.length = w.p.val.length) : let σ := ofBatch aes k (bytes rid.val)
    rebuild.Wants.pass w k (b, rid) x y ⦃ x' y' => x'.val.length = w.k.val.length ∧ (∀ j (h : j < w.k.val.length), if w.k.val[j].1.val = b.val then
      elK x'.val[j]! = σ.pointK w.k.val[j].2.block.val w.k.val[j].2.slot.val w.k.val[j].2.owner.val else x'.val[j]! = x.val[j]!) ∧
      y'.val.length = w.p.val.length ∧ ∀ j (h : j < w.p.val.length), if w.p.val[j].1.val = b.val then
        IsSix y'.val[j]! (σ.pointSix w.p.val[j].2.block.val w.p.val[j].2.owner.val) else y'.val[j]! = y.val[j]! ⦄ := by
  intro σ
  have := huge S.words
  simp only [rebuild.Wants.pass]
  refine spec_bind (of_spec _ b) fun ⟨v, v1⟩ ⟨a1, a2⟩ => spec_bind (of_spec _ b) fun ⟨v2, v3⟩ ⟨b1, b2⟩ => ?_
  simp only [deref_val] at a1 a2 b1 b2
  have placed {l : List (Usize × Want)} (h : Placed (l.map (·.2))) : Placed ((picked l b.val).map (·.1.2)) :=
    ⟨by have := picked_le l b.val; have := h.1; simp at *; omega, fun u hu => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
      exact h.2 _ (List.mem_map_of_mem (List.mem_of_getElem? (picked_at hz).1))⟩
  have la : v.val.length = (picked w.k.val b.val).length := by simpa using congrArg List.length a1
  have lb : v2.val.length = (picked w.p.val b.val).length := by simpa using congrArg List.length b1
  have := (placed h1).1
  have := (placed h2).1
  simp only [List.length_map, uncurry_apply_pair] at *
  step as ⟨n, hn⟩
  split
  swap
  · have no {l : List (Usize × Want)} (h : (picked l b.val).length = 0) (j) (hj : j < l.length) : ¬ l[j].1.val = b.val := fun c => by
      simpa [List.length_eq_zero_iff.1 h] using mem_picked.2 ⟨hj, c⟩
    exact (spec_ok _).2 ⟨lx, fun j h => by rw [if_neg (no (by scalar_tac) j h)], ly, fun j h => by rw [if_neg (no (by scalar_tac) j h)]⟩
  refine spec_bind (Sources.expand_spec S hk rid v1.deref v3.deref (by simpa [a2] using placed h1) (by simpa [b2] using placed h2) fun u hu => ?_) fun d hd => ?_
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (a2 ▸ deref_val v1 ▸ hu)
    exact h3 _ (List.mem_of_getElem? (picked_at hz).1)
  obtain ⟨d1, -, ⟨d2, d3⟩, -⟩ := hd
  simp only [deref_val, a2, b2, List.map_map] at d1 d3
  have ld := congrArg List.length d1
  have le := congrArg List.length d3
  simp only [elsK, elsSix, List.length_map] at ld le
  unfold rebuild.Wants.pass_loop0 rebuild.Wants.pass_loop1
  refine spec_bind (scatter_loop w.k.val b.val v a1 x lx (fun _ u _ z => elK z = σ.pointK u.2.block.val u.2.slot.val u.2.owner.val) (·, d) ?_ ?_) ?_
  · intro i it it' z h h' h'' e _ _
    simp only [rebuild.Wants.pass_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i h, vat d.k i (by omega)]
    step as ⟨z', hz⟩
    exact ⟨_, by rw [hz], by simpa [elsK, h', ld ▸ h'] using congrArg (·[i.val]?) d1⟩
  · intro it it' z e
    simp [rebuild.Wants.pass_loop0.body, e]
  rintro _ ⟨x', rfl, hx⟩
  refine spec_bind (scatter_loop w.p.val b.val v2 b1 y ly (fun _ u _ z => IsSix z (σ.pointSix u.2.block.val u.2.owner.val)) id ?_ ?_) ?_
  · intro i it it' z h h' h'' e _ _
    simp only [rebuild.Wants.pass_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i h, vat d.p i (by omega)]
    step as ⟨z', hz⟩
    exact ⟨_, by rw [hz], d2 _ (List.getElem_mem _), by simpa [elsSix, h', le ▸ h'] using congrArg (·[i.val]?) d3⟩
  · intro it it' z e
    simp [rebuild.Wants.pass_loop1.body, e]
  rintro _ ⟨y', rfl, hy⟩
  exact (spec_ok _).2 ⟨hx.1, hx.2, hy⟩
omit X in
theorem onSource_take {R : Type} [Zero R] {s : List items.Source} {i : ℕ} (hi : i < s.length) (b : ℕ) (f : Streams → R) :
    onSource aes k (s.take (i + 1)) b f = if b = i then f (ofBatch aes k (bytes s[i].rid.val)) else onSource aes k (s.take i) b f := by
  unfold onSource
  split
  · subst b; simp [hi]
  · rw [List.getElem?_take, List.getElem?_take, if_congr (show b < i + 1 ↔ b < i by omega) rfl rfl]
theorem expand_spec (S : Sound aes) (hk : Seeded k) (w : rebuild.Wants) (s : Slice items.Source) (h1 : Placed (w.k.val.map (·.2)))
    (h2 : Placed (w.p.val.map (·.2))) (h3 : ∀ x ∈ w.k.val, x.2.slot.val < k.terms.slots.val) : rebuild.Wants.expand w k s ⦃ a b =>
      elsK a.val.val = (wishes w.k.val).map (wishK aes k s.val) ∧ RedSix b.val.val ∧ elsSix b.val.val = (wishes w.p.val).map (wishSix aes k s.val) ⦄ := by
  unfold rebuild.Wants.expand rebuild.Wants.expand_loop
  refine spec_bind (zeros_spec _ _ rfl _) fun v hv => ?_
  step as ⟨a, ha⟩
  step with Large.defaultSix_spec as ⟨z, hz⟩
  refine spec_bind (zeros_spec _ _ (by simp [seed_engine.large.Six.Insts.CoreCloneClone.clone]) _) fun v1 hv1 => ?_
  step as ⟨b, hb⟩
  refine index_loop _ (fun i (r : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K) × zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) =>
    (r.1.val.val.length = w.k.val.length ∧ ∀ j (h : j < w.k.val.length), elK r.1.val.val[j]! = wishK aes k (s.val.take i) (w.k.val[j].1.val, wish w.k.val[j].2)) ∧
    r.2.val.val.length = w.p.val.length ∧ ∀ j (h : j < w.p.val.length), IsSix r.2.val.val[j]! (wishSix aes k (s.val.take i) (w.p.val[j].1.val, wish w.p.val[j].2)))
    _ _ _ _ (by simp) ⟨⟨by simp [ha, hv], fun j h => by simp [ha, hv, h, wishK, onSource, SeedEngine.Proof.elK_zero]⟩, by simp [hb, hv1],
      fun j h => by simpa [hb, hv1, h, wishSix, onSource] using hz⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨⟨x1, x2⟩, y1, y2⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [rebuild.Wants.expand_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat s i hi, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
      alloc.vec.Vec.deref_mut]
    refine spec_bind (pass_spec S hk w i _ _ _ h1 h2 h3 x1 y1) fun ⟨x', y'⟩ ⟨a1, a2, b1, b2⟩ => (spec_ok _).2 ⟨_, rfl, ⟨a1, fun j h => ?_⟩, b1, fun j h => ?_⟩
    · have := a2 j h
      rw [wishK, onSource_take hi]
      split_ifs at this ⊢
      · exact this
      · exact (congrArg elK this).trans (x2 j h)
    · have := b2 j h
      rw [wishSix, onSource_take hi]
      split_ifs at this ⊢
      · exact this
      · exact this ▸ y2 j h
  · rintro it it' ⟨x, y⟩ e ⟨⟨x1, x2⟩, y1, y2⟩
    simp only [rebuild.Wants.expand_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, List.take_length] at x1 x2 y1 y2
    refine ⟨_, rfl, ?_, fun u hu => ?_, ?_⟩
    · exact List.ext_getElem (by simp [elsK, wishes, x1]) fun j h _ => by
        have h : j < x.val.val.length := by simpa [elsK] using h
        simpa [elsK, wishes, h] using x2 j (x1 ▸ h)
    · obtain ⟨j, h, rfl⟩ := List.getElem_of_mem hu
      simpa [h] using (y2 j (y1 ▸ h)).1
    · exact List.ext_getElem (by simp [elsSix, wishes, y1]) fun j h _ => by
        have h : j < y.val.val.length := by simpa [elsSix] using h
        simpa [elsSix, wishes, h] using (y2 j (y1 ▸ h)).2

/-! ## Numbers -/
theorem add_numbers_spec (D : Draws) (S : Sound aes) {sh} (H : Holds sh k) (i : Usize) (s : items.Source) (hs : IsSource sh.group s)
    (a b : Slice (Usize × Usize)) (hashes : Slice (Array U8 48#usize)) (out : Slice U64) (la : a.val.length ≤ 16) (lb : b.val.length = a.val.length)
    (lh : hashes.val.length = a.val.length) (hx : ∀ x ∈ a.val ++ b.val, x.2.val < 512) (lo : out.val.length = a.val.length) (ro : RedP out.val) :
    let σ := ofBatch aes k (bytes s.rid.val)
    rebuild.add_numbers (sh, k) (i, s) (a, b) hashes out ⦃ r => r.val.length = a.val.length ∧ ∀ j (h : j < a.val.length), IsP r.val[j]! (resP out.val[j]! +
      (if a.val[j].1.val = i.val then formOn (ballOf (bytes hashes.val[j].val)) (rScaled σ a.val[j].2.val) ((nats sh.gamma.val)[·]!) else 0) +
      if b.val[j].1.val = i.val then maskOf σ b.val[j].2.val else 0) ⦄ := by
  intro σ
  have hp := H.share.group.row
  have z := source_sizes hp hs
  simp only [rebuild.add_numbers, frazil.key.Share.impl.group, bind_tc_ok]
  refine spec_bind (among_spec a i) fun ⟨v, v1⟩ ⟨a1, a2⟩ => spec_bind (among_spec b i) fun ⟨v2, v3⟩ ⟨b1, b2⟩ => ?_
  dsimp only at a1 a2 b1 b2
  have := picked_le a.val i.val
  have := picked_le b.val i.val
  refine spec_bind (D aes S k _ s.rid s.slots v1.deref v3.deref H.keys.1 hp H.keys.2.1 z.1 z.2.1 (by simp [a2, b2]; omega) fun y hy => ?_) fun ⟨d, d'⟩ ⟨d1, d2⟩ => ?_
  · simp only [deref_val, a2, b2, List.mem_append, List.mem_map] at hy hx
    obtain ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ := hy
    · exact (hx _ (.inl (List.mem_of_getElem? (picked_at hu).1))).trans (by norm_num)
    · exact (hx _ (.inr (List.mem_of_getElem? (picked_at hu).1))).trans (by norm_num)
  simp only [deref_val, a2, b2, nats, List.map_map, List.forall₂_iff_get, List.length_map, List.get_eq_getElem, List.getElem_map, Function.comp] at d1 d2
  unfold rebuild.add_numbers_loop0 rebuild.add_numbers_loop1
  refine spec_bind (scatter_loop a.val i.val v a1 out lo (fun j u y z => ∀ h : j < hashes.val.length,
    IsP z (resP y + formOn (ballOf (bytes hashes.val[j].val)) (rScaled σ u.2.val) ((nats sh.gamma.val)[·]!))) (·, d, d') ?_ ?_) ?_
  · intro n it it' y h h' h'' e same at'
    have lj := lh ▸ (List.getElem?_eq_some_iff.1 at').1
    have m := (d1.2 n.val h' (d1.1 ▸ h')).u
    have g := H.share.vectors.gamma
    simp only [rebuild.add_numbers_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ n h, sat y _ h'', sat hashes _ lj, lift,
      vat d n (d1.1 ▸ h'), frazil.key.Share.points]
    refine spec_bind (ball_spec S _) fun c hc => spec_bind (Refine.Moulin.Steer.self_product_spec hc (sparse_ball _).1) fun cc hcc => ?_
    refine spec_bind (upto_spec _ _ (by simp [g.1])) fun u hu => ?_
    rw [deref_val, List.take_of_length_le (by simp [g.1])] at hu
    refine spec_bind (form_spec S.words _ _ _ u _ (by simpa using hc) (sparse_ball _) ?_ (.inl ⟨by rw [Array.val_to_slice]; exact hcc, hu ▸ g⟩)) fun f hf => ?_
    · refine ⟨by simpa [residues] using congrArg List.length m, fun z hz => ?_⟩
      have : z.val ∈ nats d.val[n.val].u.val := List.mem_map_of_mem (by simpa using hz)
      obtain ⟨t, -, e⟩ := List.mem_map.1 (m ▸ this)
      exact e ▸ ZMod.val_lt _
    refine spec_bind (Large.addP_spec _ _ (same ▸ Large.redP_get ro _) hf.1) fun t ht => ?_
    step as ⟨y', hy⟩
    refine ⟨_, by rw [hy], fun _ => ?_⟩
    rw [hf.2, hu, deref_val, m] at ht
    convert ht using 2
    exact congrArg₂ (weigh _) (funext fun t => by simp [residues, σ]) rfl
  · intro it it' z e
    simp [rebuild.add_numbers_loop0.body, e]
  rintro _ ⟨x, rfl, lx, hx⟩
  have rx (j) (h : j < a.val.length) : IsP x.val[j]! (resP out.val[j]! + if a.val[j].1.val = i.val then
      formOn (ballOf (bytes hashes.val[j].val)) (rScaled σ a.val[j].2.val) ((nats sh.gamma.val)[·]!) else 0) := by
    have := hx j h
    split_ifs at this ⊢
    · exact this _
    · rw [this, add_zero]; exact ⟨Large.redP_get ro j, rfl⟩
  refine spec_mono (scatter_loop b.val i.val v2 b1 x (lx.trans lb.symm) (fun _ u y z => IsP z (resP y + maskOf σ u.2.val)) id ?_ ?_) ?_
  · intro n it it' y h h' h'' e same at'
    have lj := (List.getElem?_eq_some_iff.1 at').1
    have m := d2.2 n.val h' (d2.1 ▸ h')
    simp only [rebuild.add_numbers_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ n h, sat y _ h'', zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      vat d'.val n (d2.1 ▸ h')]
    refine spec_bind (Large.addP_spec _ _ (same ▸ (rx _ (lb ▸ lj)).1) (m.1 ▸ ZMod.val_lt _)) fun t ht => ?_
    step as ⟨y', hy⟩
    exact ⟨_, by rw [hy], by rwa [show resP d'.val.val[n.val].mask = maskOf σ _ by rw [resP, m.1, ZMod.natCast_zmod_val]] at ht⟩
  · intro it it' z e
    simp [rebuild.add_numbers_loop1.body, e]
  rintro _ ⟨r, rfl, lr, hr⟩
  refine ⟨lr.trans lb, fun j h => ?_⟩
  have := hr j (lb ▸ h)
  rw [← (rx j h).2]
  split_ifs at this ⊢
  · exact this
  · rw [add_zero, this]; exact ⟨(rx j h).1, rfl⟩
omit X in
theorem ite_parts {R : Type} [AddCommMonoid R] {u v x y : R} {c d : Prop} [Decidable c] [Decidable d] (h1 : c → u = 0) (h2 : d → v = 0) :
    (if c then x else u) + (if d then y else v) = u + v + (if c then x else 0) + if d then y else 0 := by
  by_cases c <;> by_cases d <;> simp_all [add_comm]
theorem numbers_spec (D : Draws) (S : Sound aes) {sh} (H : Holds sh k) (s : Slice items.Source) (a b : Slice (Usize × Usize))
    (hashes : Slice (Array U8 48#usize)) (hs : ∀ x ∈ s.val, IsSource sh.group x) (la : a.val.length ≤ 16) (lb : b.val.length = a.val.length)
    (lh : hashes.val.length = a.val.length) (hx : ∀ x ∈ a.val ++ b.val, x.2.val < 512) :
    rebuild.numbers (sh, k) s (a, b) hashes ⦃ r => nats r.val.val = (a.val.zip (b.val.zip hashes.val)).map fun x =>
      (numberPart aes k s.val sh (pairIn x.1) (pairIn x.2.1) (bytes x.2.2.val)).val ⦄ := by
  simp only [rebuild.numbers, rebuild.numbers_loop]
  refine spec_bind (zeros_spec _ _ rfl _) fun v hv => ?_
  step as ⟨o, ho⟩
  refine index_loop _ (fun i (r : zeroize.Zeroizing (alloc.vec.Vec U64)) => r.val.val.length = a.val.length ∧ ∀ j (h : j < a.val.length),
    IsP r.val.val[j]! (numberPart aes k (s.val.take i) sh (pairIn a.val[j]) (pairIn b.val[j]) (bytes hashes.val[j].val))) _ _ _ _ (by simp)
    ⟨by simp [ho, hv], fun j h => by simpa [ho, hv, h, numberPart, onSource] using ⟨by decide, rfl⟩⟩ ?_ ?_
  · rintro i it it' x hi e ⟨x1, x2⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [rebuild.numbers_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat s i hi, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
      alloc.vec.Vec.deref_mut]
    refine spec_bind (add_numbers_spec D S H i _ (hs _ (List.getElem_mem hi)) a b hashes _ la lb lh hx x1 fun u hu => ?_)
      fun y ⟨y1, y2⟩ => (spec_ok _).2 ⟨_, rfl, y1, fun j h => ?_⟩
    · obtain ⟨j, h, rfl⟩ := List.getElem_of_mem (l := x.val.val) hu
      simpa [h] using (x2 j (x1 ▸ h)).1
    · refine (congrArg (IsP y.val[j]!) ?_).mp (y2 j h)
      symm
      rw [show resP x.val.slice.val[j]! = _ from (x2 j h).2, numberPart, numberPart, onSource_take hi, onSource_take hi]
      have z {R : Type} [Zero R] (f : Streams → R) : onSource aes k (s.val.take i.val) i.val f = 0 := by simp [onSource]
      simp only [pairIn]
      exact ite_parts (fun c => c ▸ z _) fun c => c ▸ z _
  · rintro it it' x e ⟨x1, x2⟩
    simp only [rebuild.numbers_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, List.take_length] at x2
    refine ⟨_, rfl, List.ext_getElem (by simp [x1, lb, lh]) fun j h _ => ?_⟩
    have h : j < x.val.val.length := by simpa using h
    have := x2 j (x1 ▸ h)
    rw [getElem!_pos x.val.val j h] at this
    simp only [nats, List.getElem_map, List.getElem_zip, ← this.2, resP, ZMod.val_cast_of_lt this.1]

end Refine.FrazilRobust.Proof.Parts
