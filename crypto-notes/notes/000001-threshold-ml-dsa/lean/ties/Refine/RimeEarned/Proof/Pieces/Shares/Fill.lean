import Refine.RimeEarned.Proof.Pieces.Shares.Lists
import Refine.RimeEarned.Proof.Frame
/-! # The keys of groups and pairs, and the samplers -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
variable {i : ℕ}
namespace Sh
/-- The seed at a place that party i holds, and the keys of its groups. -/
def seedAt (ρ : Row) (i : ℕ) (seeds : Bytes) (m : ℕ) : Bytes := part seeds (32 * (ρ.held i).idxOf m) 32
def keysOf (φ : Fns) (ρ : Row) (i : ℕ) (seeds : Bytes) (l : List ℕ) : Bytes :=
  l.flatMap fun n => groupKey φ ρ (seedAt ρ i seeds) ρ.groups[n]!
omit [rime_earned.Ext] in
theorem key_length (seed G) : (groupKey φ ρ seed G).length = 32 := by simp [groupKey, Fns.HW]
theorem index_full {T : Type} {N : Usize} (z : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok z.to_slice := rfl
theorem common_spec (hx : IsRow x ρ) (held : Slice U64) (seeds : Slice U8) {u G base t} (hh : AreSets held.val ((ρ.held i).map (ρ.holders[·]!)))
    (hs : bytes seeds.val = base ++ t) (hb : base.length = 32 * (ρ.held i).length) (hu : Names u G) (hi : i ∈ G) (hG : G.length ≤ ρ.g) :
    shares.common x held seeds u ⦃ r => bytes r.val = common ρ (seedAt ρ i base) G ∧ r.val.length ≤ 2 ^ 20 ⦄ := by
  have lh : held.val.length = (ρ.held i).length := by rw [hh.length_eq, List.length_map]
  have hn := hx.counted.holders.2 i
  have hN := hx.counted.N; have hg := hx.counted.g; have := hx.n
  have ls : base.length ≤ seeds.val.length := by rw [← Rust.bytes_length seeds.val, hs]; simp
  have := @usize_big
  have su := isSet_members u
  have lu : (membersOf u.val).length ≤ G.length :=
    (List.subperm_of_subset su.2.nodup fun j hj => (hu j).2 ((su.1 j).1 hj)).length_le
  unfold shares.common shares.common_loop
  refine spec_bind (size_spec su) fun k ek => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (g_spec hx) fun i2 h2 => spec_bind (size_spec su) fun k' ek' => ?_
  step as ⟨i4, h4⟩
  refine spec_bind (choose_spec i1 i4 (by omega)) fun count hc => ?_
  have : count.val ≤ 2 ^ 19 := hc ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  step as ⟨i5, h5⟩
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = (((ρ.held i).take k).filter (G ⊆ ρ.holders[·]!)).flatMap
    (seedAt ρ i base) ∧ y.val.length ≤ 32 * k) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro a it it' y ha e ⟨hy, ly⟩
    have ha : a.val < (ρ.held i).length := by simpa [lh] using ha
    simp only [shares.common_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_read _ a (by omega)) fun w hw => ?_
    have sw := hh.at (m := a.val) (by simpa using ha)
    rw [← hw, getElem!_pos _ a.val (by simpa using ha), List.getElem_map, ← getElem!_pos (ρ.held i) a.val ha] at sw
    have c := sw.1.subset hu
    simp only [take_succ_get _ _ ha, List.filter_append, List.flatMap_append, ← hy]
    split_ifs with d
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨z, z1, z2⟩
      have z1 : bytes z.val = seedAt ρ i base (ρ.held i)[a.val]! := by
        rw [z1, seedAt, Row.held, idxOf_at ha, ← part_left base t (by omega), ← hs, ← bytes_part, List.slice, part, h2, h4, h3,
          Nat.add_sub_cancel_left]
      have z2 : z.val.length = 32 := by simpa [h2, h3, h4] using z2
      refine spec_bind (extend_spec _ _ (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr, List.length_append]; omega⟩
      rw [hr, bytes_append, z1, List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using c.1 d)]; simp
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using mt c.2 d)]; simp
  · rintro it it' y e ⟨hy, ly⟩
    simp only [shares.common_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [lh] at ly; omega⟩
    rw [hy, List.take_of_length_le (by simp [lh]), common, holding_filter _ hi]; rfl
theorem held_part (v : alloc.vec.Vec U64) (n : Usize) (hv : AreSets v.val (setsOf ρ i)) (hn : n.val = (ρ.held i).length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) v ⟨n⟩
      ⦃ r => AreSets r.val ((ρ.held i).map (ρ.holders[·]!)) ⦄ := by
  have l := hv.length_eq
  rw [setsOf_length] at l
  step as ⟨r, hr, _⟩
  have := List.forall₂_take n.val hv
  rwa [setsOf, List.take_left' (by simp [hn]), ← List.slice_zero_j, ← hr] at this
theorem group_size (h : ρ ∈ rows) {n} (hn : n < ρ.groups.length) : ∃ z ∈ ρ.sizes, ρ.groups[n]!.length = z.k ∧ z.k < ρ.g := by
  obtain ⟨z, z1, z2⟩ := group_mem hn
  exact ⟨z, z1, (mem_sets.1 z2).1, ((rows_counted ρ h).sizes.2.2 z z1).2.2.1⟩
theorem derive_groups_spec (C : Computes φ) (hx : IsRow x ρ) (sx : shares.Shares) (hv : AreSets sx.sets.val (setsOf ρ i))
    (hn : sx.held.val = (ρ.held i).length) (hs : sx.seeds.val.length = 32 * (ρ.held i).length) : shares.Shares.derive_groups sx x
      ⦃ y => ∃ v, y = { sx with seeds := v } ∧ bytes v.val = bytes sx.seeds.val ++ keysOf φ ρ i (bytes sx.seeds.val) (ρ.own i) ⦄ := by
  have l := hv.length_eq
  have b := (setsOf_le (i := i) hx.1).1
  rw [setsOf_length] at l b
  have := @usize_big
  unfold shares.Shares.derive_groups shares.Shares.derive_groups_loop
  refine spec_bind (index_loop _ (fun a (w : alloc.vec.Vec U8) => (ρ.held i).length ≤ a ∧ w.val.length = 32 * a ∧
    bytes w.val = bytes sx.seeds.val ++ keysOf φ ρ i (bytes sx.seeds.val) ((ρ.own i).take (a - (ρ.held i).length)))
    (fun w : alloc.vec.Vec U8 => bytes w.val = bytes sx.seeds.val ++ keysOf φ ρ i (bytes sx.seeds.val) (ρ.own i)) _ _ _
    (by simp [l, hn]) ⟨hn.ge, by rw [hs, hn], by simp [hn, keysOf]⟩ ?_ ?_) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · rintro a it it' w ha e ⟨a1, lw, hw⟩
    have ha : a.val < (ρ.held i).length + (ρ.own i).length := by simpa [l] using ha
    have hm := of_own (get_mem (l := ρ.own i) (j := a.val - (ρ.held i).length) (by omega))
    simp only [shares.Shares.derive_groups_loop.body, e, bind_tc_ok, index_full]
    refine spec_bind (vec_read _ a (by omega)) fun u hu => spec_bind (held_part _ _ hv hn) fun s1 h1 => ?_
    have su := hv.at (m := a.val) (by rwa [setsOf_length])
    rw [← hu, setsOf, both_at _ _ _ _ ha, if_neg (by omega)] at su
    obtain ⟨z, -, z1, z2⟩ := group_size hx.1 hm.1
    refine spec_bind (common_spec (base := bytes sx.seeds.val) hx s1 _ h1 (by rw [deref_val]; exact hw) (by rw [Rust.bytes_length, hs]) su.1 hm.2 (by omega))
      fun c ⟨hc, _⟩ => spec_bind (C.groupKey u _) fun key hkey => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, by rw [hr]; simp; omega, ?_⟩
    rw [hr, bytes_append, hw, show a.val + 1 - (ρ.held i).length = a.val - (ρ.held i).length + 1 by omega, take_succ_get _ _ (by omega),
      keysOf, keysOf, List.flatMap_append, List.flatMap_singleton, List.append_assoc, Array.val_to_slice, hkey, deref_val, hc, su.val]
    rfl
  · rintro it it' w e ⟨-, -, hw⟩
    simp only [shares.Shares.derive_groups_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l])] at hw⟩
theorem derive_pairs_spec (C : Computes φ) (hx : IsRow x ρ) (sx : shares.Shares) (gid) {base t} (hi : sx.i.val = i ∧ 1 ≤ i ∧ i ≤ ρ.N)
    (hv : AreSets sx.sets.val (setsOf ρ i)) (hn : sx.held.val = (ρ.held i).length) (hs : bytes sx.seeds.val = base ++ t)
    (hb : base.length = 32 * (ρ.held i).length) (hp : sx.pairs.val = []) : shares.Shares.derive_pairs sx x gid ⦃ y =>
      ∃ v, y = { sx with pairs := v } ∧ bytes v.val = (List.range' 1 ρ.N).flatMap fun l =>
        φ.H "pair" [bytes gid.val, le 2 (min i l), le 2 (max i l), common ρ (seedAt ρ i base) [i, l]] 32 ⦄ := by
  have := @usize_big
  have hN := hx.counted.N; have hg := hx.counted.g
  have en : (UScalar.cast .U16 x.n).val = ρ.N := by rw [UScalar.cast_val_eq, hx.n]; exact Nat.mod_eq_of_lt (by simp; omega)
  unfold shares.Shares.derive_pairs shares.Shares.derive_pairs_loop
  simp only [lift, bind_tc_ok]
  step as ⟨stop, hstop⟩
  refine span_loop steps16 _ (fun k (y : shares.Shares) => 1 ≤ k ∧ ∃ v, y = { sx with pairs := v } ∧ v.val.length = 32 * (k - 1) ∧
    bytes v.val = (List.range' 1 (k - 1)).flatMap fun l =>
      φ.H "pair" [bytes gid.val, le 2 (min i l), le 2 (max i l), common ρ (seedAt ρ i base) [i, l]] 32)
    _ _ _ _ ⟨by simp, sx.pairs, rfl, by simp [hp], by simp [hp]⟩ ?_ ?_
  · rintro l it it' _ h1 h2 e ⟨-, v, rfl, lv, hv'⟩
    have h1 : 1 ≤ l.val := h1
    simp only [shares.Shares.derive_pairs_loop.body, e, bind_tc_ok, lift, index_full]
    refine spec_bind (held_part _ _ hv hn) fun s1 k0 => ?_
    refine spec_bind (one_spec _ (by omega)) fun a ha => spec_bind (one_spec l (by omega)) fun b hb' => ?_
    refine spec_bind (common_spec hx s1 _ k0 (by rw [deref_val]; exact hs) hb (ha.1.union hb'.1) (by simp [hi.1]) (by simp; omega))
      fun w ⟨hw, lw⟩ => ?_
    refine spec_bind (Pₘ := fun z : U16 × U16 => z.1.val = min i l.val ∧ z.2.val = max i l.val) ?_ fun ⟨lo, hi'⟩ ⟨hlo, hhi⟩ => ?_
    · split_ifs with c
      · have c : sx.i.val < l.val := c
        exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
      · have c : ¬ sx.i.val < l.val := c
        exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
    dsimp only at hlo hhi ⊢
    refine spec_bind (h_spec _ "pair" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
    refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
    have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
    refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => spec_bind (word_spec k2 _ (by omega)) fun f3 ⟨k3, l3⟩ => ?_
    refine spec_bind (part_spec k3 _ (by rw [l3, l2, l1]; simp [Slice.length]; omega)) fun f4 ⟨k4, _⟩ => spec_bind (secret_spec C k4 _) fun key hkey => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r hr => (spec_ok _).2 (.inl ⟨_, rfl, by omega, r, rfl, by rw [hr]; simp; omega, ?_⟩)
    rw [hr, bytes_append, hv', show l.val + 1 - 1 = (l.val - 1) + 1 by omega, List.range'_1_concat, List.flatMap_append, List.flatMap_singleton,
      show 1 + (l.val - 1) = l.val by omega, Array.val_to_slice, hkey, deref_val, hw, hlo, hhi, hi.1, Array.val_to_slice]
    rfl
  · rintro it it' _ e ⟨-, v, rfl, -, hv⟩
    simp only [shares.Shares.derive_pairs_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, v, rfl, ?_⟩
    rwa [max_eq_right (by simp [hstop]), hstop, en, Nat.add_sub_cancel] at hv
theorem shapes_spec (hx : IsRow x ρ) : shares.shapes x ⦃ v => List.Forall₂ (Shaped · ρ ·) v.val (ρ.gam :: ρ.sizes.map (·.v)) ⦄ := by
  have := @usize_big
  have hz := hx.forall₂
  have ls := hz.length_eq
  have b := hx.counted.sizes.2.1
  unfold shares.shapes
  step as ⟨n, hn⟩
  refine spec_bind (piece_shape_spec hx) fun s0 h0 => ?_
  step as ⟨out, ho⟩
  · simp; omega
  unfold shares.shapes_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec gauss.Shape) => List.Forall₂ (Shaped · ρ ·) v.val (ρ.gam :: (ρ.sizes.take k).map (·.v)))
    _ _ _ _ (by simp) (by rw [ho]; exact .cons h0 .nil) ?_ ?_
  · intro t it it' v hlt e hv
    have hlt : t.val < x.sizes.val.length := by simpa using hlt
    have hlt' : t.val < ρ.sizes.length := ls ▸ hlt
    have lv : v.val.length ≤ 7 := by rw [hv.length_eq]; simp; omega
    obtain ⟨-, ev, -⟩ := hz.get hlt hlt'
    simp only [List.get_eq_getElem] at ev
    simp only [shares.shapes_loop.body, e, bind_tc_ok]
    step as ⟨s1, h1⟩
    refine spec_bind (shape_spec hx s1.v (b := 2 ^ 19) (by rw [h1, ev]; exact ((rows_draw ρ hx.1).2 _ (List.getElem_mem hlt')).1)) fun sh hsh => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some, List.map_append, ← List.cons_append]
    exact List.rel_append hv (.cons (by rw [h1, ev] at hsh; exact hsh) .nil)
  · intro it it' v e hv
    simp only [shares.shapes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls])] at hv⟩
theorem shape_of_spec (hx : IsRow x ρ) (k : Usize) (hk : ∃ z ∈ ρ.sizes, k.val = z.k) :
    shares.shape_of x k ⦃ r => ∃ j, ∃ h : j < ρ.sizes.length, r.val = j + 1 ∧ ρ.sizes[j].k = k.val ⦄ := by
  have := @usize_big
  have hz := hx.forall₂
  have ls := hz.length_eq
  have b := hx.counted.sizes.2.1
  unfold shares.shape_of shares.shape_of_loop
  refine index_loop _ (fun a (r : Usize) => k.val ∈ (ρ.sizes.take a).map (·.k) → ∃ j, ∃ h : j < ρ.sizes.length, r.val = j + 1 ∧ ρ.sizes[j].k = k.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r hlt e hr
    have hlt : t.val < x.sizes.val.length := by simpa using hlt
    have hlt' : t.val < ρ.sizes.length := ls ▸ hlt
    obtain ⟨ek, -⟩ := hz.get hlt hlt'
    simp only [List.get_eq_getElem] at ek
    simp only [shares.shape_of_loop.body, e, bind_tc_ok]
    step as ⟨s1, h1⟩
    split_ifs with c
    · step as ⟨f, hf⟩
      exact ⟨_, rfl, fun _ => ⟨t.val, hlt', hf, by rw [← ek, ← h1, c]⟩⟩
    · refine (spec_ok _).2 ⟨_, rfl, fun m => hr ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some, List.map_append, List.mem_append] at m
      exact m.resolve_right fun q => c (UScalar.eq_of_val_eq (by rw [h1, ek]; simpa using (List.mem_singleton.1 q).symm))
  · intro it it' r e hr
    simp only [shares.shape_of_loop.body, e, bind_tc_ok]
    obtain ⟨z, z1, z2⟩ := hk
    exact (spec_ok _).2 ⟨_, rfl, hr (by rw [List.take_of_length_le (by simp [ls]), z2]; exact List.mem_map_of_mem z1)⟩
end Sh
end Refine.RimeEarned.Pieces
