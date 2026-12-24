import Refine.Seed.Proof.Session.Deal

/-! # deal.rs: the dealing, its check and its points -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

variable [varve.Ext] {H : Calls} (hH : CallsAre H)
include hH

/-! ## The rows of a dealing, and the parts -/

omit [varve.Ext] hH in
theorem sharing_at {fr : deal.Frame} {kind : Usize} {s : deal.Sharing} (hs : fr.sharings.val[kind.val]? = some s) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing) fr.sharings kind ⦃ r => r = s ⦄ := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hs
  step as ⟨r, hr⟩
  rw [hr, e]

omit [varve.Ext] hH in
theorem key_at_party {β : Type} (keys : Slice (zeroize.Zeroizing (Std.Array U8 32#usize))) (j : U16) (h1 : 1 ≤ j.val)
    (h2 : j.val ≤ keys.val.length) (k : zeroize.Zeroizing (Std.Array U8 32#usize) → Result β) (P : β → Prop)
    (hk : ∀ z, key z.val = (keys.val.map fun z => key z.val).getD (j.val - 1) 0 → k z ⦃ P ⦄) :
    (do let i ← UScalar.cast .Usize j - 1#usize
        let z ← Slice.index_usize keys i
        k z) ⦃ P ⦄ := by
  have := castSize j
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  refine hk z ?_
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, hz]
  congr 3; omega

/-- The rows at the nodes of one sharing: the constants and the blinds at 0 unless the sharing is of zero, then the
stream to each other node. -/
def rowsL (H : Calls) (run : Dig) (kind me : ℕ) (xs : List ℕ) (keys : List Key) (s : deal.Sharing)
    (constants : List F) (seed : Key × ℕ × Dig) : List (List F) :=
  (if s.zero then [] else [constants ++ H.drawValues seed.1 seed.2.1 seed.2.2 2 kind 36]) ++
    (xs.drop 1).map fun j => H.stream run kind me j (keys.getD (j - 1) 0) (s.len.val + 36)

theorem rows_is (fr : deal.Frame) (kind : Usize) (me : U16) (xs : Slice U16)
    (keys : Slice (zeroize.Zeroizing (Std.Array U8 32#usize))) (constants : Slice U16) (seed : source.Source)
    {s : deal.Sharing} {lc : List F} (hs : fr.sharings.val[kind.val]? = some s) (hk : kind.val < 256) (hme : me.val < 256)
    (hx : ∀ j ∈ xs.val.drop 1, 1 ≤ j.val ∧ j.val ≤ keys.val.length ∧ j.val < 256) (hl : s.len.val + 36 < 2 ^ 32)
    (hc : Is constants.val lc) (hcl : s.zero = false → lc.length = s.len.val) (ho : seed.owner.val < 256)
    (h1 : 1 ≤ xs.val.length) (h2 : xs.val.length ≤ 387) :
    fr.rows kind me xs keys constants seed ⦃ r =>
      let ys := rowsL H (dig fr.run) kind.val me.val (nats xs.val) (keys.val.map fun z => key z.val) s lc (sourceOf seed)
      Are r.val ys ∧ ∀ y ∈ ys, y.length = s.len.val + 36 ⦄ := by
  have := rows36
  have big := usize_big
  unfold deal.Frame.rows deal.Frame.rows_loop
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  have turns : ∀ (init : alloc.vec.Vec (alloc.vec.Vec U16)) (L : List (List F)), Are init.val L → L.length ≤ 1 →
      (∀ y ∈ L, y.length = s0.len.val + 36) →
      loop (fun x => deal.Frame.rows_loop.body fr.run kind me xs keys s0.len x.1 x.2)
        ({ start := 1#usize, «end» := xs.len }, init) ⦃ r =>
        let ys := L ++ ((nats xs.val).drop 1).map fun j =>
          H.stream (dig fr.run) kind.val me.val j ((keys.val.map fun z => key z.val).getD (j - 1) 0) (s0.len.val + 36)
        Are r.val ys ∧ ∀ y ∈ ys, y.length = s0.len.val + 36 ⦄ := by
    intro init L h0 hl1 hL
    refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U16)) => 1 ≤ k ∧
      let ys := L ++ (((nats xs.val).drop 1).take (k - 1)).map fun j =>
        H.stream (dig fr.run) kind.val me.val j ((keys.val.map fun z => key z.val).getD (j - 1) 0) (s0.len.val + 36)
      Are v.val ys ∧ ∀ y ∈ ys, y.length = s0.len.val + 36) _ _ _ _ (by simpa using h1) ⟨le_rfl, by simpa using h0, by simpa using hL⟩ ?_ ?_
    · rintro j it it' v hj e ⟨j1, a1, a2⟩
      have hj : j.val < xs.val.length := by simpa using hj
      obtain ⟨b1, b2, b3⟩ := hx xs.val[j.val] (List.mem_drop_iff_getElem.2 ⟨j.val - 1, by omega, by congr 1; omega⟩)
      unfold deal.Frame.rows_loop.body
      simp only [e]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      refine key_at_party keys i2 (hi2 ▸ b1) (hi2 ▸ b2) _ _ fun z hz => ?_
      (try dsimp only); refine spec_bind (stream_is hH fr.run kind me i1 z.val s0.len hk hme (hi1 ▸ b3) hl) ?_; rintro w ⟨w1, w2⟩
      have := a1.len
      simp only [List.length_append, List.length_map, List.length_take] at this
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, by omega, ?_⟩
      have e' : (((nats xs.val).drop 1).take (j.val + 1 - 1)) = ((nats xs.val).drop 1).take (j.val - 1) ++ [i1.val] := by
        rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.take_succ_eq_append_getElem (by simp [nats]; omega)]
        simp only [List.getElem_drop, nats, List.getElem_map, hi1, show 1 + (j.val - 1) = j.val by omega]
      rw [hz, hi2, ← hi1] at w1 w2
      rw [e', List.map_append, ← List.append_assoc, hv1]
      refine ⟨a1.concat w1, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact a2 y hy
      · rw [List.mem_singleton.1 hy]; exact w2
    · rintro it it' v e ⟨-, a⟩
      unfold deal.Frame.rows_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [nats])] at a⟩
  unfold rowsL
  cases hz : s0.zero
  · have l1 := hc.len
    have l2 := hcl hz
    simp only [Bool.false_eq_true, if_false]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    (try dsimp only); refine spec_bind (extend16 _ constants (by simp)) ?_; rintro row1 e1
    (try dsimp only); refine spec_bind (source_values_spec H hH seed 2#u8 _ deal.ROWS ho (by omega)) ?_; rintro b ⟨b1, b2⟩
    have l3 : b.val.val.length = 36 := by scalar_tac
    (try dsimp only); refine spec_bind (extend16 row1 _ (by simp [e1]; omega)) ?_; rintro row2 e2
    step as ⟨rws, e3⟩
    rw [show (UScalar.cast .U16 kind).val = kind.val by simp; omega, this] at b2
    have : Is row2.val (lc ++ H.drawValues (sourceOf seed).1 (sourceOf seed).2.1 (sourceOf seed).2.2 2 kind.val 36) := by
      rw [e2, e1]; exact (Is.nil.append hc).append b2
    exact turns rws [_] (e3 ▸ Are.concat (v := []) (l := []) rfl this) le_rfl (by
      rw [List.forall_mem_singleton, ← this.len, e2, e1]; simp; omega)
  · simp only [if_true, bind_tc_ok]
    exact turns _ [] rfl (by simp) (by simp)

/-- What the dealer adds to the part of party j: its point less its stream, unless j is the dealer or a node. -/
def extra (H : Calls) (run : Dig) (kind me : ℕ) (xs : List ℕ) (keys : List Key) (s : deal.Sharing)
    (ys : List (List F)) (j : ℕ) : List ℕ :=
  if j ≠ me ∧ j ∉ xs then packF (List.zipWith (· - ·) (carried s (xs.map Nat.cast) ys (s.len.val + 36) j)
    (H.stream run kind me j (keys.getD (j - 1) 0) (s.len.val + 36))) else []

omit [varve.Ext] hH in
theorem is_cast {v : List U16} (h : ∀ x ∈ v, x.val < 3329) : Is v ((nats v).map Nat.cast) :=
  (residues_cast fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy).symm

omit [varve.Ext] hH in
theorem place_none {l : List U16} {x : U16} {o : Option Usize} (h : o.map (·.val) = l.idxOf? x) :
    o.isNone = decide (x.val ∉ nats l) := by
  rw [← Option.isNone_map (f := (·.val)), h, Bool.eq_iff_iff, Option.isNone_iff_eq_none, List.idxOf?_eq_none_iff]
  simp only [decide_eq_true_eq]
  exact not_congr (List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq).symm

theorem hand_out_is (fr : deal.Frame) (kind : Usize) (me : U16) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16))
    (keys : Slice (zeroize.Zeroizing (Std.Array U8 32#usize))) (parts : Slice (alloc.vec.Vec U8)) {s : deal.Sharing}
    {ys : List (List F)} (hs : fr.sharings.val[kind.val]? = some s) (hk : kind.val < 256) (hme : me.val < 256)
    (hx : Reduced xs.val) (hxl : xs.val.length ≤ 387) (hr : Are rows.val ys) (hrl : ys.length + skip s = xs.val.length)
    (hy : ∀ y ∈ ys, y.length = s.len.val + 36) (hn : (nats fr.members.val).Nodup)
    (hm : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ parts.val.length ∧ j.val ≤ keys.val.length ∧ j.val < 256)
    (hl : s.len.val + 36 < 2 ^ 32) (hp : ∀ p ∈ parts.val, p.val.length + packedLen (s.len.val + 36) ≤ Usize.max) :
    fr.hand_out kind me xs rows keys parts ⦃ r =>
      Is r.1.val ((carried s ((nats xs.val).map Nat.cast) ys (s.len.val + 36) (fv me)).take s.len.val) ∧
      r.2.val.map octets = (parts.val.map octets).mapIdx fun i p => p ++ if i + 1 ∈ nats fr.members.val then
        extra H (dig fr.run) kind.val me.val (nats xs.val) (keys.val.map fun z => key z.val) s ys (i + 1) else [] ⦄ := by
  have := rows36
  unfold deal.Frame.hand_out deal.Frame.hand_out_loop
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  have car := fun (i : Usize) (x : U16) (hi : i.val = s0.len.val + 36) => hi ▸ carry_is s0 xs rows i x (is_cast hx) hr
    (by simpa [nats] using hxl) (by simpa [nats] using hrl) fun y h => by rw [hy y h, hi]
  generalize hX : extra H (dig fr.run) kind.val me.val (nats xs.val) (keys.val.map fun z => key z.val) s0 ys = X
  refine spec_bind (index_loop _ (fun k (v : Slice (alloc.vec.Vec U8)) => v.val.map octets = (parts.val.map octets).mapIdx fun i p =>
    p ++ if i + 1 ∈ (nats fr.members.val).take k then X (i + 1) else []) (fun r => r.2 = s0 ∧ r.1.val.map octets =
      (parts.val.map octets).mapIdx fun i p => p ++ if i + 1 ∈ nats fr.members.val then X (i + 1) else []) _ _ _ (by simp)
    (List.ext_getElem (by simp) fun i _ _ => by simp) ?_ ?_) ?_
  · rintro m it it' v hj e a
    have hj : m.val < fr.members.val.length := by simpa using hj
    have lv : v.val.length = parts.val.length := by simpa using congrArg List.length a
    unfold deal.Frame.hand_out_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    obtain ⟨b1, b2, b3, b4⟩ := hm j (ej ▸ List.getElem_mem _)
    have tk : (nats fr.members.val).take (m.val + 1) = (nats fr.members.val).take m.val ++ [j.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa [nats] using hj)]; simp [nats, ej]
    have fresh : j.val ∉ (nats fr.members.val).take m.val := by
      have := hn.sublist (List.take_sublist (m.val + 1) _)
      rw [tk] at this
      exact fun h => (List.nodup_append.1 this).2.2 _ h _ (List.mem_singleton_self _) rfl
    have same : X j.val = [] → v.val.map octets = (parts.val.map octets).mapIdx fun i p =>
        p ++ if i + 1 ∈ (nats fr.members.val).take (m.val + 1) then X (i + 1) else [] := fun h => by
      rw [a, tk]
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp only [List.getElem_mapIdx, List.mem_append, List.mem_singleton]
      by_cases c : i + 1 = j.val
      · simp [c, h]
      · simp [c]
    split
    · rename_i c
      have c : j.val ≠ me.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
      (try dsimp only); refine spec_bind (place_spec xs j) ?_; rintro o ho
      rw [place_none ho]
      split
      · rename_i d
        have d : j.val ∉ nats xs.val := by simpa using d
        step as ⟨i, hi⟩
        (try dsimp only); refine spec_bind (car i j (by omega)) ?_; rintro pt hpt
        refine key_at_party keys j b1 b3 _ _ fun z hz => ?_
        (try dsimp only); refine spec_bind (stream_is hH fr.run kind me j z.val s0.len hk hme b4 hl) ?_; rintro w ⟨w1, w2⟩
        (try dsimp only); refine spec_bind (sub_is pt.slice w.slice hpt w1 (by rw [w2, carried, mix_length])) ?_; rintro s3 h3
        have := castSize j
        step as ⟨i4, hi4⟩
        step as ⟨p, back, e1, e2⟩
        have i4l : i4.val < parts.val.length := by omega
        have op : octets p = octets parts.val[i4.val] := by
          have := List.getElem_of_eq a (i := i4.val) (by simp; omega)
          simpa [e1, show i4.val + 1 = j.val by omega, fresh] using this
        have pl : p.val.length = parts.val[i4.val].val.length := by simpa [octets, nats] using congrArg List.length op
        (try dsimp only); refine spec_bind (pack_is s3 p h3 (by
          rw [List.length_zipWith, w2, carried, mix_length, min_self, pl]; exact hp _ (List.getElem_mem _))) ?_; rintro p1 hp1
        refine ⟨_, rfl, ?_⟩
        have ex : octets p1 = octets parts.val[i4.val] ++ X j.val := by
          rw [← hX, extra, if_pos ⟨c, d⟩, ← hz, ← op]; exact hp1
        rw [e2, Slice.set_val_eq, List.map_set, a, tk]
        refine List.ext_getElem (by simp) fun k _ _ => ?_
        simp only [List.getElem_set, List.getElem_mapIdx, List.mem_append, List.mem_singleton]
        by_cases c : i4.val = k
        · subst c; simp [ex, show i4.val + 1 = j.val by omega]
        · simp [c, show k + 1 ≠ j.val by omega]
      · rename_i d
        exact ⟨_, rfl, same (by rw [← hX, extra, if_neg fun h => d (by simpa using h.2)])⟩
    · rename_i c
      exact ⟨_, rfl, same (by rw [← hX, extra, if_neg fun h => c (by simpa using fun e => h.1 (congrArg _ e))])⟩
  · rintro it it' v e a
    unfold deal.Frame.hand_out_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [nats])] at a⟩
  rintro ⟨parts1, s1⟩ ⟨e, a⟩
  dsimp only at e a
  subst e
  step as ⟨i1, hi1⟩
  (try dsimp only); refine spec_bind (car i1 me (by omega)) ?_; rintro own ho
  refine cut_is own s1.len ho (by rw [carried, mix_length]; omega) _ _ fun w hw => ?_
  exact ⟨hw, a⟩

/-! ## Capsules -/

/-- The capsule to party j and its key. A party that is no member, and the dealer, get none. -/
def capsuleL (H : Calls) (ms : List ℕ) (keys : List (List ℕ)) (me : ℕ) (seed : Key × ℕ × Dig) (j : ℕ) : List ℕ × Key :=
  if j ≠ me ∧ j ∈ ms then H.encaps (keys.getD (ms.idxOf j) []) (H.drawKey seed.1 seed.2.1 seed.2.2 1 j) else ([], 0)

omit [varve.Ext] hH in
theorem place_some {l : List U16} {x : U16} {a : Usize} (h : (some a).map (·.val) = l.idxOf? x) :
    x.val ∈ nats l ∧ a.val = (nats l).idxOf x.val ∧ a.val < l.length := by
  obtain ⟨lt, e, min⟩ := List.idxOf?_eq_some_iff.1 h.symm
  have mem : x.val ∈ nats l := List.mem_map.2 ⟨x, e ▸ List.getElem_mem _, rfl⟩
  refine ⟨mem, ?_, lt⟩
  symm
  rw [List.idxOf, List.findIdx_eq (by simpa [nats] using lt)]
  refine ⟨by simp [nats, e], fun j hj => ?_⟩
  have := min j hj
  simpa [nats] using fun c => this (UScalar.eq_of_val_eq c)

theorem coins_is (seed : source.Source) (j : U16) (ho : seed.owner.val < 256) :
    deal.coins seed j ⦃ z => key z.val = H.drawKey (sourceOf seed).1 (sourceOf seed).2.1 (sourceOf seed).2.2 1 j.val ⦄ :=
  source_key_spec H hH seed 1#u8 j ho

theorem encaps_is (k : Slice U8) (m : Std.Array U8 32#usize) (h : H.kemValid (nats k.val)) :
    ext.encapsulate k m ⦃ r => ∃ c z, r = some (c, z) ∧ (octets c, key z.val) = H.encaps (nats k.val) (key m) ⦄ :=
  spec_mono (CallsAre.encaps_is hH k m h) fun r hr => by
    obtain ⟨⟨c, z⟩, rfl, e⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨c, z, rfl, e⟩

theorem capsule_is (fr : deal.Frame) (me j : U16) (seed : source.Source) (ho : seed.owner.val < 256)
    (hl : fr.keys.val.length = fr.members.val.length) (hv : ∀ k ∈ fr.keys.val, H.kemValid (octets k)) :
    fr.capsule me j seed ⦃ r => ∃ c z, r = some (c, z) ∧ (octets c, key z.val) =
      capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed) j.val ⦄ := by
  unfold deal.Frame.capsule capsuleL
  split
  · rename_i c
    have c : j.val ≠ me.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
    (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho'
    rw [deref_eq, slice_val] at ho'
    cases o with
    | none =>
      have := place_none ho'
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, _, rfl, by rw [if_neg fun h => by simp [h.2] at this, key_zero]; rfl⟩
    | some a =>
      obtain ⟨b1, b2, b3⟩ := place_some ho'
      step as ⟨k, hk⟩
      (try dsimp only); refine spec_bind (coins_is hH seed j ho) ?_; rintro z hz
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      refine spec_mono (encaps_is hH k.slice z.val (hv k (hk ▸ List.getElem_mem _))) fun r ⟨c', z', e1, e2⟩ => ⟨c', z', e1, ?_⟩
      rw [if_pos ⟨c, b1⟩, e2, hz, ← b2, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← hk]; rfl
  · rename_i c
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, _, rfl, by rw [if_neg fun h => c (by simpa using fun e => h.1 (congrArg _ e)), key_zero]; rfl⟩

theorem capsules_is (fr : deal.Frame) (me : U16) (seed : source.Source) (ho : seed.owner.val < 256) (hn : fr.n.val ≤ 128)
    (hl : fr.keys.val.length = fr.members.val.length) (hv : ∀ k ∈ fr.keys.val, H.kemValid (octets k)) :
    fr.capsules me seed ⦃ r => ∃ c z, r = some (c, z) ∧
      let g := capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed)
      c.val.map octets = (List.range' 1 fr.n.val).map (fun j => (g j).1) ∧
      z.val.map (fun y => key y.val) = (List.range' 1 fr.n.val).map fun j => (g j).2 ⦄ := by
  have big := usize_big
  unfold deal.Frame.capsules deal.Frame.capsules_loop
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have : (UScalar.cast .U16 fr.n).val = fr.n.val := by simp; omega
  step as ⟨i, hi⟩
  generalize hg : capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed) = g
  refine span_loop steps16 _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (zeroize.Zeroizing (Std.Array U8 32#usize))) =>
    x.1.val.map octets = (List.range' 1 (k - 1)).map (fun j => (g j).1) ∧
    x.2.val.map (fun y => key y.val) = (List.range' 1 (k - 1)).map fun j => (g j).2) _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨c, z⟩ j1 hj e ⟨a1, a2⟩
    have j1 : 1 ≤ j.val := j1
    have l1 : c.val.length = j.val - 1 := by simpa using congrArg List.length a1
    have l2 : z.val.length = j.val - 1 := by simpa using congrArg List.length a2
    unfold deal.Frame.capsules_loop.body
    simp only [e, bind_tc_ok]
    (try dsimp only); refine spec_bind (capsule_is hH fr me j seed ho hl hv) ?_; rintro o ⟨c', z', rfl, e'⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c1, hc1⟩
    step as ⟨z1, hz1⟩
    rw [hg] at e'
    refine .inl ⟨_, rfl, ?_⟩
    rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat, show 1 + 1 * (j.val - 1) = j.val by omega]
    simp only [hc1, hz1, List.map_append, a1, a2, List.map_singleton, ← e', and_self]
  · rintro it it' ⟨c, z⟩ e a
    unfold deal.Frame.capsules_loop.body
    simp only [e, bind_tc_ok]
    rw [show max (1#u16 : U16).val i.val - 1 = fr.n.val by simp; omega] at a
    exact ⟨_, rfl, c, z, rfl, a⟩

/-! ## The check of a point -/

/-- The point of member j in one sharing, with the number of bytes of rest that it used, if it passes the check. -/
def pointL (H : Calls) (run : Dig) (kind dealer j : ℕ) (s : deal.Sharing) (xs : List ℕ) (digests : List Dig)
    (sums : List (List F)) (κ : Key) (rest : List ℕ) : Option (List F × ℕ) :=
  let n := s.len.val + 36
  let y := H.stream run kind dealer j κ n
  (if j ∈ xs then some (y, 0) else if rest.length < packedLen n then none else
    (unpackF (rest.take (packedLen n)) n).map fun l => (List.zipWith (· + ·) y l, packedLen n)).bind fun z =>
    if sumAt (H.weigh run kind dealer digests (s.len.val + 35)) z.1 s.len.val = carried s (xs.map Nat.cast) sums 36 j
    then some (z.1.take s.len.val, z.2) else none

theorem point_is (fr : deal.Frame) (kind : Usize) (dealer j : U16) (xs : Slice U16)
    (digests : Slice (Std.Array U8 48#usize)) (sums : Slice (alloc.vec.Vec U16)) (κ : Std.Array U8 32#usize)
    (rest : Slice U8) {s : deal.Sharing} {ys : List (List F)} (hs : fr.sharings.val[kind.val]? = some s)
    (hk : kind.val < 256) (hd : dealer.val < 256) (hj : j.val < 256) (hx : Reduced xs.val) (hxl : xs.val.length ≤ 387)
    (hr : Are sums.val ys) (hrl : ys.length + skip s = xs.val.length) (hy : ∀ y ∈ ys, 36 ≤ y.length)
    (hl : packedLen (s.len.val + 36) ≤ Usize.max) (hl' : s.len.val + 36 < 2 ^ 32) :
    fr.point kind dealer j xs digests sums κ rest ⦃ r =>
      match pointL H (dig fr.run) kind.val dealer.val j.val s (nats xs.val) (digests.val.map dig) ys (key κ) (nats rest.val) with
      | none => r = none
      | some y => ∃ v u, r = some (v, u) ∧ Is v.val.val y.1 ∧ u.val = y.2 ⦄ := by
  have := rows36
  have big := usize_big
  unfold deal.Frame.point pointL
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  (try dsimp only); refine spec_bind (stream_is hH fr.run kind dealer j κ s0.len hk hd hj hl') ?_; rintro v ⟨v1, v2⟩
  have tail : ∀ (pt : alloc.vec.Vec U16) (l : List F) (u : Usize), Is pt.val l → l.length = s0.len.val + 36 →
      (do let g ← deal.weigh fr.run kind dealer digests s0.len
          let found ← deal.sum g.slice pt.slice s0.len
          let c ← deal.carry s0 xs sums deal.ROWS j
          let b ← field.equal found.to_slice c.slice
          let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U16) pt { start := s0.len }
          let s' ← Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s
          let w ← alloc.vec.Vec.truncate Global (back s') s0.len
          if b then ok (some ((⟨w⟩ : zeroize.Zeroizing _), u)) else ok none) ⦃ r =>
        match (if sumAt (H.weigh (dig fr.run) kind.val dealer.val (digests.val.map dig) (s0.len.val + 35)) l s0.len.val =
          carried s0 ((nats xs.val).map Nat.cast) ys 36 j.val then some (l.take s0.len.val, u.val) else none) with
        | none => r = none
        | some y => ∃ v u, r = some (v, u) ∧ Is v.val.val y.1 ∧ u.val = y.2 ⦄ := by
    intro pt l u hp hpl
    (try dsimp only); refine spec_bind (weigh_is hH fr.run kind dealer digests s0.len hk hd hl') ?_; rintro g ⟨g1, g2⟩
    (try dsimp only); refine spec_bind (sum_is g.slice pt.slice s0.len g1 hp g2.ge hpl.ge) ?_; rintro found hf
    (try dsimp only); refine spec_bind (carry_is s0 xs sums deal.ROWS j (is_cast hx) hr (by simpa [nats] using hxl) (by simpa [nats] using hrl)
      (this ▸ hy)) ?_; rintro c hc
    rw [this] at hc
    (try dsimp only); refine spec_bind (equal_spec found.to_slice c.slice) ?_; rintro b hb
    have eb : b = true ↔ sumAt (H.weigh (dig fr.run) kind.val dealer.val (digests.val.map dig) (s0.len.val + 35)) l s0.len.val =
        carried s0 ((nats xs.val).map Nat.cast) ys 36 j.val := by
      rw [hb, ← hf.eq, ← show fvs c.val = carried s0 _ ys 36 j.val from hc.eq, to_slice_val, slice_val]
      exact ⟨fun h => by rw [h], fvs_inj hf.red hc.red⟩
    refine cut_is pt s0.len hp (by omega) _ _ fun w hw => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, spec_ok]
      rw [if_neg (by simpa using eb)]; trivial
    · simp only [if_true, spec_ok]
      rw [if_pos (eb.1 rfl)]; exact ⟨_, _, rfl, hw, rfl⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (place_spec xs j) ?_; rintro o ho
  rw [place_none ho]
  by_cases c : j.val ∈ nats xs.val
  · rw [if_neg (by simpa using c), if_pos c]
    exact tail v _ 0#usize v1 v2
  · rw [if_pos (by simpa using c), if_neg c]
    step as ⟨i, hi⟩
    have ei : i.val = s0.len.val + 36 := by omega
    (try dsimp only); refine spec_bind (packed_len_spec i (ei ▸ hl)) ?_; rintro used hu
    rw [ei] at hu
    split
    · rename_i d
      rw [if_pos (by simp only [Rust.nats_length]; scalar_tac)]; exact ret rfl
    · rename_i d
      rw [if_neg (by simp only [Rust.nats_length]; scalar_tac)]
      step as ⟨s2, e2, e2'⟩
      step as ⟨i2, hi2⟩
      have ei2 : i2.val = s0.len.val + 36 := by omega
      (try dsimp only); refine spec_bind (unpack_is s2 i2 (ei2 ▸ hl)) ?_; rintro o1 ho1
      rw [e2, nats_slice, ei2, hu, List.drop_zero, Nat.sub_zero] at ho1
      cases hun : unpackF ((nats rest.val).take (packedLen (s0.len.val + 36))) (s0.len.val + 36) with
      | none => rw [hun] at ho1; subst ho1; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
      | some l =>
        rw [hun] at ho1
        obtain ⟨w, rfl, hw⟩ := ho1
        have ll := (unpackF_some hun).2.1
        simp only [wraps, bind_tc_ok, uncurry_apply_pair]
        (try dsimp only); refine spec_bind (add_is v.slice w.slice v1 hw (by omega)) ?_; rintro s4 h4
        have := tail ⟨s4⟩ _ used h4 (by simp; omega)
        rw [hu] at this
        exact this

/-! ## A frame of one sharing -/

/-- The nodes of the dealer at place a among the members. -/
def nodesL (ms : List ℕ) (a d : ℕ) : List ℕ := 0 :: (List.range d).map fun k => ms[(a + k + 1) % ms.length]!

omit [varve.Ext] hH in
theorem nodes_is (ms : Slice U16) (a d : Usize) (ha : a.val < ms.val.length) (hm : ms.val.length ≤ 128) (hd : d.val ≤ 128)
    (hr : ∀ j ∈ ms.val, j.val < 256) :
    deal.nodes ms a d ⦃ r => nats r.val = nodesL (nats ms.val) a.val d.val ∧ Reduced r.val ∧ r.val.length = d.val + 1 ∧
      ∀ j ∈ r.val.drop 1, j ∈ ms.val ⦄ := by
  have := usize_big
  refine spec_mono (nodes_spec ms a d (by show 0 < ms.val.length; omega) (by omega)) fun r hr' => ?_
  have e : nats r.val = nodesL (nats ms.val) a.val d.val := by rw [hr', nodesL, Rust.nats_length]
  have tl : ∀ j ∈ r.val.drop 1, j ∈ ms.val := fun j hj => by
    have : j.val ∈ (nats r.val).drop 1 := by rw [← nats_drop]; exact List.mem_map_of_mem hj
    rw [e, nodesL, List.drop_one, List.tail_cons] at this
    obtain ⟨k, -, hk⟩ := List.mem_map.1 this
    rw [getElem!_pos (nats ms.val) _ (Nat.mod_lt _ (by rw [Rust.nats_length]; omega))] at hk
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (hk ▸ List.getElem_mem _ : j.val ∈ nats ms.val)
    exact UScalar.eq_of_val_eq e ▸ hy
  have l : r.val.length = d.val + 1 := by simpa [nodesL] using congrArg List.length e
  refine ⟨e, fun x hx => ?_, l, tl⟩
  rw [← List.take_append_drop 1 r.val] at hx
  rcases List.mem_append.1 hx with hx | hx
  · have : x.val ∈ (nats r.val).take 1 := by rw [← nats_take]; exact List.mem_map_of_mem hx
    rw [e, nodesL] at this
    simp at this; omega
  · have := hr x (tl x hx); omega

/-- Rows of 36 values, one after the other. -/
def chunks (l : List F) (c : ℕ) : List (List F) := (List.range c).map fun k => (l.drop (36 * k)).take 36

omit [varve.Ext] hH in
theorem node_rows_is (fr : deal.Frame) (kind : Usize) {s : deal.Sharing} (hs : fr.sharings.val[kind.val]? = some s)
    (hd : s.degree.val ≤ 128) : fr.node_rows kind ⦃ r => r.val + skip s = s.degree.val + 1 ⦄ := by
  have := usize_big
  unfold deal.Frame.node_rows skip
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  split
  · exact ret rfl
  · step as ⟨i, hi⟩; omega

omit [varve.Ext] hH in
theorem sums_is (fr : deal.Frame) (body : Slice U8) {s : deal.Sharing} (hs : fr.sharings.val = [s]) (hd : s.degree.val ≤ 128) :
    fr.sums body ⦃ r => match unpackF (nats body.val) ((s.degree.val + 1 - skip s) * 36) with
      | none => r = none
      | some l => ∃ v, r = some v ∧ Are v.val (chunks l (s.degree.val + 1 - skip s)) ⦄ := by
  have := usize_big
  have := rows36
  unfold deal.Frame.sums deal.Frame.sums_loop0
  refine spec_bind (index_loop _ (fun k (c : Usize) => c.val = if k = 0 then 0 else s.degree.val + 1 - skip s)
    (fun c => c.val = s.degree.val + 1 - skip s) _ _ _ (by simp) rfl ?_ ?_) ?_
  · rintro k it it' c hk e a
    have k0 : k.val = 0 := by simp [hs] at hk; omega
    unfold deal.Frame.sums_loop0.body
    simp only [e, bind_tc_ok]
    (try dsimp only); refine spec_bind (node_rows_is fr k (by simp [hs, k0]) hd) ?_; rintro i hi
    rw [if_pos k0] at a
    step as ⟨c1, hc1⟩
    exact ⟨_, rfl, by rw [if_neg (by omega)]; omega⟩
  · rintro it it' c e a
    unfold deal.Frame.sums_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [hs] using a⟩
  rintro c hc
  have cl : c.val ≤ 129 := by omega
  rw [← hc]
  step as ⟨i, hi⟩
  have ei : i.val = c.val * 36 := by rw [hi, this]
  (try dsimp only); refine spec_bind (unpack_is body i (by unfold packedLen; omega)) ?_; rintro o ho
  rw [ei] at ho
  cases hu : unpackF (nats body.val) (c.val * 36) with
  | none => rw [hu] at ho; subst ho; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
  | some l =>
    rw [hu] at ho
    obtain ⟨v, rfl, hv⟩ := ho
    have ll := (unpackF_some hu).2.1
    have lv := hv.len
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    unfold deal.Frame.sums_loop1
    refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U16)) => Are x.val (chunks l k))
      (fun x => Are x.val (chunks l c.val)) _ _ _ (by simp) rfl ?_ ?_) fun x hx => ⟨x, rfl, hx⟩
    · rintro k it it' x hk e a
      have := a.len
      rw [chunks, List.length_map, List.length_range] at this
      unfold deal.Frame.sums_loop1.body
      simp only [e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e1 : i.val = 36 * k.val := by rw [hi, ‹deal.ROWS.val = 36›]; omega
      have e2 : i2.val = 36 * k.val + 36 := by rw [hi2, hi1, ‹deal.ROWS.val = 36›]; omega
      step as ⟨s1, hs1, hs1'⟩
      (try dsimp only); refine spec_bind (to_vec16 s1) ?_; rintro w hw
      step as ⟨x1, hx1⟩
      refine ⟨_, rfl, ?_⟩
      rw [hx1, chunks, List.range_succ, List.map_append]
      refine a.concat ?_
      rw [hw, hs1]
      simpa [e1, e2] using hv.slice i.val i2.val
    · rintro it it' x e a
      unfold deal.Frame.sums_loop1.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, a⟩

/-- The points of member j in a frame of one sharing, if they pass and use all of rest. -/
def pointsL (H : Calls) (run : Dig) (dealer j : ℕ) (s : deal.Sharing) (xs : List ℕ) (digests : List Dig)
    (sums : List (List F)) (κ : Key) (rest : List ℕ) : Option (List F) :=
  (pointL H run 0 dealer j s xs digests sums κ rest).bind fun y => if y.2 = rest.length then some y.1 else none

/-- The code's points hold one vector of values, or none. -/
def SharesAre (r : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) (y : Option (List F)) : Prop :=
  r.map (·.val.map (words ·.val)) = y.map fun x => [residues x]

/-- A frame with one sharing among at most 128 members. -/
structure Single (fr : deal.Frame) (s : deal.Sharing) : Prop where
  one : fr.sharings.val = [s]
  deg : s.degree.val ≤ 128
  len : s.len.val ≤ 2 ^ 27
  few : fr.members.val.length ≤ 128
  small : ∀ j ∈ fr.members.val, j.val < 256

theorem points_is (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (κ : Std.Array U8 32#usize) (rest : Slice U8) {s : deal.Sharing} {ys : List (List F)}
    (h : Single fr s) (hd : dealer.val ∈ nats fr.members.val) (hj : j.val < 256) (hr : Are sums.val ys)
    (hrl : ys.length + skip s = s.degree.val + 1) (hy : ∀ y ∈ ys, 36 ≤ y.length) :
    fr.points dealer j digests sums κ rest ⦃ r => SharesAre r (pointsL H (dig fr.run) dealer.val j.val s
      (nodesL (nats fr.members.val) ((nats fr.members.val).idxOf dealer.val) s.degree.val) (digests.val.map dig) ys (key κ)
      (nats rest.val)) ⦄ := by
  have big := usize_big
  obtain ⟨hs, h1, h2, h3, h4⟩ := h
  have d256 : dealer.val < 256 := by obtain ⟨y, hy, e⟩ := List.mem_map.1 hd; exact e ▸ h4 y hy
  unfold deal.Frame.points deal.Frame.points_loop pointsL
  (try dsimp only); refine spec_bind (place_spec _ dealer) ?_; rintro o ho
  rw [deref_eq, slice_val] at ho
  cases o with
  | none => have := place_none ho; simp [hd] at this
  | some a =>
    obtain ⟨-, ea, la⟩ := place_some ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    rw [← ea]
    generalize hP : pointL H (dig fr.run) 0 dealer.val j.val s (nodesL (nats fr.members.val) a.val s.degree.val)
      (digests.val.map dig) ys (key κ) (nats rest.val) = P
    refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)) × Usize × Usize) =>
      if k = 0 then x.1.val = [] ∧ x.2.1.val = 0 ∧ x.2.2.val = 0 else
        ∃ y, P = some (y, x.2.1.val) ∧ x.1.val.map (words ·.val) = [residues y]) _ _ _ _ ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨sh, used, row⟩ - hk e I
      have k0 : k.val = 0 := by simp [hs] at hk; omega
      rw [if_pos k0] at I
      obtain ⟨a1, a2, a3⟩ := I
      dsimp only at a1 a2 a3
      have hs0 : fr.sharings.val[k.val]? = some s := by simp [hs, k0]
      have lr := hr.len
      unfold deal.Frame.points_loop.body
      simp only [e]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      (try dsimp only); refine spec_bind (sharing_at hs0) ?_; rintro s0 rfl
      (try dsimp only); refine spec_bind (nodes_is fr.members.slice a s0.degree la h3 h1 h4) ?_; rintro xs ⟨x1, x2, x3, -⟩
      (try dsimp only); refine spec_bind (node_rows_is fr k hs0 h1) ?_; rintro c hc
      step as ⟨nx, hnx⟩
      step as ⟨s3, e3, e3'⟩
      step as ⟨s4, e4, e4'⟩
      have e5 : s3.val = sums.val := by rw [e3, a3, List.slice, List.drop_zero]; exact List.take_of_length_le (by omega)
      have e6 : s4.val = rest.val := by rw [e4, a2, List.drop_zero]
      (try dsimp only); refine spec_bind (point_is hH fr k dealer j xs.slice digests s3 κ s4 hs0 (by omega) d256 hj x2 (by simp; omega) (e5 ▸ hr)
        (by simp; omega) hy (by unfold packedLen; omega) (by omega)) ?_; rintro o1 ho1
      rw [k0, slice_val, x1, slice_val, e6, hP] at ho1
      cases P with
      | none => subst ho1; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret (.inr ⟨_, rfl, rfl⟩)
      | some y =>
        obtain ⟨v, u, rfl, b1, b2⟩ := ho1
        simp only [wraps, bind_tc_ok, uncurry_apply_pair]
        step as ⟨sh1, e7⟩
        step as ⟨u1, e8⟩
        refine .inl ⟨_, rfl, ?_⟩
        rw [if_neg (by omega)]
        exact ⟨y.1, by rw [show u1.val = y.2 by omega], by rw [e7, a1]; exact congrArg (fun x => [x]) b1⟩
    · rintro it it' ⟨sh, used, row⟩ e I
      rw [if_neg (by simp [hs])] at I
      obtain ⟨y, rfl, a⟩ := I
      unfold deal.Frame.points_loop.body
      simp only [e, bind_tc_ok]
      split
      · rename_i c
        exact ⟨_, rfl, by rw [Option.bind_some, if_pos (by simp [c])]; exact congrArg some a⟩
      · rename_i c
        exact ⟨_, rfl, by rw [Option.bind_some, if_neg (by simp only [Rust.nats_length]; scalar_tac)]; rfl⟩

end Refine.Seed.Session.Proof
