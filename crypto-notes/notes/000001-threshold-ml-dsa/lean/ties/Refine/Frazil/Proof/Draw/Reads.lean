import Refine.Frazil.Proof.Draw.Planes
/-! # New sums, folds, and what the sums give at the end -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Gr (nats_at)
variable {σ : Source} {p : Profile}

theorem nth_map {ty ty' : UScalarTy} {r : List (UScalar ty)} {l : List (UScalar ty')} {f : ℕ → ℕ} (h : nats r = (nats l).map f) :
    r.length = l.length ∧ ∀ i < l.length, nth r i = f (nth l i) := by
  refine ⟨by simpa using congrArg List.length h, fun i hi => ?_⟩
  rw [nth, h, nth, getElem!_pos ((nats l).map f) i (by simpa using hi), getElem!_pos (nats l) i (by simpa using hi), List.getElem_map]
theorem all_nth {ty : UScalarTy} {l : List (UScalar ty)} {B : ℕ} (h : ∀ i < l.length, nth l i < B) : ∀ x ∈ l, x.val < B := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [nth, nats_at, getElem!_pos l i hi] at this
theorem eq_residues {M n : ℕ} {l : List ℕ} {f : ℕ → ZMod M} (hl : l.length = n) (h : ∀ i < n, l[i]! = (f i).val) : l = residues n f := by
  refine List.ext_getElem (by simp [residues, hl]) fun i h1 _ => ?_
  have := h i (hl ▸ h1)
  rw [getElem!_pos l i h1] at this
  simp [residues, this]
theorem mod_residues {ty : UScalarTy} {M n : ℕ} {l : List (UScalar ty)} {f : ℕ → ZMod M} (hl : l.length = n)
    (h : ∀ i < n, (nth l i : ZMod M) = f i) : (nats l).map (· % M) = residues n f := by
  refine eq_residues (by simp [hl]) fun i hi => ?_
  rw [getElem!_pos ((nats l).map _) i (by simpa [hl] using hi), List.getElem_map, ← h i hi, ZMod.val_natCast, nth,
    getElem!_pos (nats l) i (by simpa [hl] using hi)]
theorem Near.fold {M v B : ℕ} {y : ZMod M} (h : Near v y B) (hM : 0 < M) (c : ℕ) : Near (v % M) y (M + 0 * c) :=
  ⟨by rw [ZMod.natCast_mod, h.1], by have := Nat.mod_lt v hM; omega⟩

theorem fold_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {τ y a c : ℕ} (hc : c ≤ 2 ^ 14) (s : draw.Sums) (hs : Summed σ p τ y a c s) :
    draw.Task.fold t s ⦃ s' => Summed σ p τ y a 0 s' ∧ (∀ x ∈ s'.mask.val ++ s'.packed.val, x.val < q) ∧
      ∀ i < 256, nth s'.low.val i < m₀ p ∧ nth s'.high.val i = 0 ⦄ := by
  have half : t.half.val ≤ 25 := by rw [ht.fixed.2.2.2.1, halfBits]; split <;> omega
  have range := ht.m.range
  unfold draw.Task.fold
  simp only [show ∀ v : alloc.vec.Vec U64, Std.lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, fun s => (⟨s⟩ : alloc.vec.Vec U64)) from fun _ => rfl,
    bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (fold_q_spec _) fun a1 h1 => spec_bind (fold_q_spec _) fun a2 h2 => ?_
  refine spec_bind (fold_halves_spec ht.m t.half half _ _ ⟨hs.r.halves.1, hs.r.halves.2.1⟩) fun ⟨lo, hi⟩ ⟨l1, l2, h3⟩ => (spec_ok _).2 ?_
  obtain ⟨m1, m2⟩ := nth_map h1
  obtain ⟨p1, p2⟩ := nth_map h2
  have lm : s.mask.slice.val.length = 1280 := hs.mu.mask.1
  have lp : s.packed.slice.val.length = bundles p := hs.mu.packed.1
  have q0 : 0 < q := by decide
  refine ⟨⟨⟨hs.named.first, hs.named.garblers⟩, ⟨⟨m1.trans lm, fun k hk => ?_⟩, p1.trans lp, fun k hk => ?_⟩,
    ⟨hs.r.ring, l1, l2, fun i hi' => ?_⟩, hs.gamma, hs.labels⟩, fun x hx => ?_, fun i hi' => ?_⟩
  · exact m2 k (lm ▸ hk) ▸ (hs.mu.mask.2 k hk).fold q0 _
  · exact p2 k (lp ▸ hk) ▸ (hs.mu.packed.2 k hk).fold q0 _
  · obtain ⟨e1, e2⟩ := h3 i hi'
    have := Nat.mod_lt (nth s.low.slice.val i + 2 ^ t.half.val * nth s.high.slice.val i) (show 0 < m₀ p by omega)
    refine ⟨?_, (show nth lo.val i ≤ _ by omega), (show nth hi.val i ≤ _ by omega)⟩
    rw [← (hs.r.halves.2.2 i hi').1]
    show ((nth lo.val i + _ * nth hi.val i : ℕ) : ZMod (m₀ p)) = _
    rw [e1, e2, Nat.mul_zero, Nat.add_zero, ZMod.natCast_mod, ht.fixed.2.2.2.1]; rfl
  · rcases List.mem_append.1 hx with h | h
    · exact all_nth (l := a1.val) (fun i hi => by rw [m2 i (m1 ▸ hi)]; exact Nat.mod_lt _ q0) x h
    · exact all_nth (l := a2.val) (fun i hi => by rw [p2 i (p1 ▸ hi)]; exact Nat.mod_lt _ q0) x h
  · obtain ⟨e1, e2⟩ := h3 i hi'
    exact ⟨(show nth lo.val i < _ from e1 ▸ Nat.mod_lt _ (by omega)), e2⟩

/-- Labels after all sets, reduced. -/
theorem Labelled.read (G : Good σ p) {block owner : ℕ → ℕ} {n : ℕ} {l : draw.Labels}
    (hl : Labelled σ p block owner n (fun _ => σ.keys.sets.val.length) l) : (∀ y ∈ l.points.val, y.val < 2 ^ 120) ∧
    (nats l.points.val).map (· % M₀ p) = residues (52 * n) (fun k => σ.label p (block (k / 52)) (owner (k / 52)) (k % 52)) ∧
    ∀ g < n, owner g = σ.me → ¬ Three p → (∀ y ∈ l.own.val, y.val < 2 ^ 120) ∧
      (nats l.own.val).map (· % M₀ p) = residues 52 (σ.ownLabel p (block g)) := by
  have s20 := G.sizes.2.2.2.2.2.2.2.2.1
  have point (k : ℕ) (hk : k < 52 * n) := hl.points.2 (k / 52) (by omega) (k % 52) (by omega)
  refine ⟨all_nth fun k hk => ?_, mod_residues hl.points.1 fun k hk => ?_, fun g hg e two => ?_⟩
  · have := (point k (hl.points.1 ▸ hk)).2
    rw [Nat.div_add_mod] at this; omega
  · have := (point k hk).1
    rwa [Nat.div_add_mod] at this
  · have lo : l.own.val.length = 52 := hl.own.1.trans (if_neg two)
    exact ⟨all_nth fun c hc => by have := (hl.own.2 g hg e c (lo ▸ hc)).2; omega, mod_residues lo fun c hc => (hl.own.2 g hg e c hc).1⟩

theorem finish_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {τ y c : ℕ} (hc : c ≤ 2 ^ 14) (s : draw.Sums)
    (hs : Summed σ p τ y σ.keys.sets.val.length c s) : draw.Task.finish t s ⦃ x _ => σ.DrewFor p (gar p τ y) (late p) y x ⦄ := by
  obtain ⟨l2, l9, n25, -, -, -, -, -, s20, me, -, -, -, -, m1, m2, -, hg⟩ := G.sizes
  obtain ⟨g1, g2, g3⟩ := hg τ y
  have hq : q < 2 ^ 32 := by decide
  unfold draw.Task.finish
  refine spec_bind (fold_spec G t ht hc s hs) fun u ⟨hu, red, low⟩ => ?_
  rw [ht.fixed.1]
  refine spec_bind (Proof.lanes_on G.listed) fun L hL => ?_
  have rm : ∀ i < 1280, nth u.mask.val i < q := fun i hi => by
    rw [nth, nats_at, getElem!_pos _ _ (hu.mu.mask.1 ▸ hi)]; exact red _ (List.mem_append_left _ (List.getElem_mem _))
  have rp : ∀ i < bundles p, nth u.packed.val i < q := fun i hi => by
    rw [nth, nats_at, getElem!_pos _ _ (hu.mu.packed.1 ▸ hi)]; exact red _ (List.mem_append_right _ (List.getElem_mem _))
  refine spec_bind (by_place_spec L _ (by omega) (by rw [deref_val]; exact ⟨hu.mu.mask.1, fun i hi => (rm i hi).trans hq⟩)) fun v1 h1 => ?_
  refine spec_bind (narrow_spec _ (by rw [deref_val]; exact fun x hx => (red x (List.mem_append_right _ hx)).trans hq)) fun v2 h2 => ?_
  refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 _ fun _ _ => rfl) fun v3 h3 => ?_
  refine spec_bind (reduce_large_spec _) fun v4 h4 => ?_
  have lg := hu.gamma.scaled.1
  refine spec_bind (reduce_all_spec ht.m _ (by
    rw [deref_val]; exact all_nth fun i hi => by have := (hu.gamma.scaled.2 i (lg ▸ hi)).2; omega)) fun v5 h5 => ?_
  obtain ⟨r1, r2, r3⟩ := hu.labels.read G
  have case : Three p ∧ owners p τ y = [] ∨ ¬ Three p ∧ m₀ p = M₀ p ∧ owners p τ y = rising (gar p τ y) := by
    by_cases c : Three p
    · exact .inl ⟨c, if_pos c⟩
    · exact .inr ⟨c, if_neg c, if_neg c⟩
  have lp := hu.labels.points.1
  refine spec_bind (reduce_labels_spec ht.m _ (by
    rw [deref_val]
    rcases case with ⟨-, e⟩ | ⟨-, e, -⟩
    · exact .inl (List.eq_nil_of_length_eq_zero (by simpa [e] using lp))
    · exact .inr (by omega)) (by rw [deref_val]; exact r1)) fun v6 h6 => ?_
  refine spec_bind (has_spec u t.me) fun b hb => ?_
  rw [hu.named.garblers, ht.fixed.2.1] at hb
  have eL : items.LABEL.val = 52 := by simp [items.LABEL]
  step as ⟨i1, e1⟩
  have b1 : i1.val = if b then 1 else 0 := by cases b <;> simp_all
  have : items.LABEL.val * i1.val ≤ 52 := by rw [eL, b1]; split <;> omega
  have big := usize_big
  step as ⟨i2, e2⟩
  have lo := hu.labels.own.1
  have mem : σ.me ∈ rising (gar p τ y) ↔ (gar p τ y).testBit σ.me := by simp [rising]; omega
  have own : i2.val ≤ u.labels.own.val.length ∧ (∀ z ∈ u.labels.own.val.take i2.val, z.val < 2 ^ 120) ∧
      (u.labels.own.val.take i2.val = [] ∨ m₀ p < 2 ^ 32) ∧ (nats (u.labels.own.val.take i2.val)).map (· % m₀ p) =
        residues (if (gar p τ y).testBit σ.me then ifTwo p 52 else 0) (σ.ownLabel p (labelAt y ((rising (gar p τ y)).idxOf σ.me))) := by
    cases b
    · have z : i2.val = 0 := by rw [e2, b1]; simp
      refine ⟨by omega, by simp [z], .inl (by simp [z]), ?_⟩
      rcases case with ⟨c, -⟩ | ⟨-, -, e⟩
      · simp [z, nats, residues, ifTwo, c]
      · have : ¬ (gar p τ y).testBit σ.me := fun c => by simpa using hb.2 (e ▸ mem.2 c)
        simp [z, nats, residues, this]
    · have z : i2.val = 52 := by rw [e2, b1, eL]; simp
      have hm : σ.me ∈ owners p τ y := hb.1 rfl
      rcases case with ⟨-, e⟩ | ⟨c, em, e⟩
      · simp [e] at hm
      · rw [e] at hm r3
        have idx := List.idxOf_lt_length_of_mem hm
        obtain ⟨r4, r5⟩ := r3 _ idx ((getElem!_pos (rising (gar p τ y)) ((rising (gar p τ y)).idxOf σ.me) idx).trans (List.getElem_idxOf idx)) c
        have lo : u.labels.own.val.length = 52 := lo.trans (if_neg c)
        rw [List.take_of_length_le (by omega), if_pos (mem.1 hm), em, show ifTwo p 52 = 52 from if_neg c]
        exact ⟨by omega, r4, .inr (by omega), r5⟩
  have := own.1
  step as ⟨s6, h7, _⟩
  have h7 : s6.val = u.labels.own.val.take i2.val := by rw [h7]; simp [List.slice]
  refine spec_bind (reduce_labels_spec ht.m s6 (h7 ▸ own.2.2.1) (h7 ▸ own.2.1)) fun v7 h8 => (spec_ok _).2 ?_
  rw [deref_val] at h1 h2 h4 h5 h6
  refine ⟨h1.trans (eq_residues (by simp) fun i hi => ?_), h2.trans (eq_residues (by simp [hu.mu.packed.1]) fun i hi => ?_), ?_,
    h4.trans (mod_residues hu.gamma.gamma.1 fun i hi => (hu.gamma.gamma.2 i hi).1), ?_, ?_, h8.trans (h7 ▸ own.2.2.2)⟩
  · have lt := lane_place L.val i (by omega) hi
    have := (hu.mu.mask.2 _ lt).1
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range, ← Nat.mod_eq_of_lt (rm _ lt), ← ZMod.val_natCast, this, hL]
    simp only [Source.mask, Source.overQ, muString, laneStart, Nat.cast_zero, neg_zero, Nat.add_assoc]
    rfl
  · show nth u.packed.val i = _
    rw [← Nat.mod_eq_of_lt (rp i hi), ← ZMod.val_natCast, (hu.mu.packed.2 i hi).1]; rfl
  · show nats v3.val = _
    rw [show v3.val = u.low.val from (congrArg (·.val) h3).symm.trans (deref_val _)]
    refine eq_residues (by simp [hu.r.halves.1]) fun i hi => ?_
    have := (hu.r.halves.2.2 i hi).1
    rw [(low i hi).2, Nat.mul_zero, Nat.add_zero] at this
    show nth u.low.val i = _
    rw [← Nat.mod_eq_of_lt (low i hi).1, ← ZMod.val_natCast, this]; rfl
  · rcases case with ⟨c, -⟩ | ⟨-, em, -⟩
    · have : u.scaled.val = [] := List.eq_nil_of_length_eq_zero (by simpa [ifTwo, c] using lg)
      simpa [this, nats, residues, ifTwo, c] using h5
    · rw [em] at h5
      exact h5.trans (mod_residues lg fun i hi => (hu.gamma.scaled.2 i hi).1)
  · rcases case with ⟨c, e⟩ | ⟨c, em, e⟩
    · have : u.labels.points.val = [] := List.eq_nil_of_length_eq_zero (by simpa [e] using lp)
      simpa [this, nats, residues, ifTwo, c] using h6
    · rw [em] at h6
      rw [e, g1] at r2
      rw [show ifTwo p (52 * (late p + 1)) = 52 * (late p + 1) from if_neg c]
      exact h6.trans r2

end Refine.Frazil.Draw
