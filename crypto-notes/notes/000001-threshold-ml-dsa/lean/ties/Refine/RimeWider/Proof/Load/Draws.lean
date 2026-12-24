import Refine.RimeWider.Proof.Load.Seeds
/-! # The draws of pieces and noises -/
noncomputable section
namespace Refine.RimeWider.Load
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index slice_range vec_range vec_range_mut)
open Finset (Icc)

theorem forall_take_succ {T : Type} [Inhabited T] (l : List T) {j : ℕ} (h : j < l.length) (P : T → Prop) :
    (∀ m ∈ l.take (j + 1), P m) ↔ (∀ m ∈ l.take j, P m) ∧ P l[j]! := by
  rw [take_succ_get l h, List.forall_mem_append]; simp
theorem slice_range_mut {T : Type} (v : Slice T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
      ⦃ y back => y.val = (v.val.drop a.val).take (b.val - a.val) ∧
        ∀ z : Slice T, z.val.length = b.val - a.val → (back z).val = v.val.take a.val ++ z.val ++ v.val.drop b.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v h hb) ?_
  rintro ⟨y, back⟩ ⟨h1, -, h2⟩
  refine ⟨h1, fun z hz => ?_⟩
  have e : min z.val.length (v.val.length - a.val) = z.val.length := by omega
  rw [h2 z, Slice.setSlice!, Slice.from_val, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - a.val)) _ ++
    List.drop (a.val + min z.val.length (v.val.length - a.val)) v.val = _
  rw [e, List.take_length, show a.val + z.val.length = b.val by omega]
theorem store_spec (v : Slice I32) (a : Usize) (x : Slice SignedPoly) (hx : x.val.length = 11) (h : a.val + 2816 ≤ v.val.length) :
    party.store v a x ⦃ r => r.val.length = v.val.length ∧ (∀ j < a.val, r.val[j]! = v.val[j]!) ∧
      ∀ p < 2816, (r.val[a.val + p]!).val = co x.val p ⦄ := by
  have hv := v.property
  unfold party.store
  rw [L_val, K_val]
  step as ⟨n, en⟩
  unfold party.store_loop
  refine index_loop _ (fun l (r : Slice I32) => r.val.length = v.val.length ∧ (∀ j < a.val, r.val[j]! = v.val[j]!) ∧
    ∀ p < 256 * l, (r.val[a.val + p]!).val = co x.val p) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨l1, l2, l3⟩
    simp only [party.store_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (slice_range_mut r i1 i4 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    refine spec_bind (slice_index x l (by omega)) fun y ey => ?_
    simp only [lift, bind_tc_ok]
    have ny : y.to_slice.val.length = 256 := by simp
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s y.to_slice (by
      simp only [Slice.length, ny, es, List.length_take, List.length_drop]; omega)) fun s2 e2' => ?_
    subst e2'
    have k := eb y.to_slice (by omega)
    have g := fun j => AllLive.Tie.splice_get r.val y.to_slice.val (a := i1.val) (b := i4.val) (by omega) (by omega) j
    refine (spec_ok _).2 ⟨_, rfl, ?_, fun j hj => ?_, fun p hp => ?_⟩
    · rw [k]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · rw [k, g, if_neg (by omega), l2 j hj]
    · rw [k, g]
      split_ifs with c
      · rw [co, show p / 256 = l.val by omega, ← ey, show a.val + p - i1.val = p % 256 by omega, to_slice_val]
      · exact l3 p (by omega)
  · rintro it it' r e ⟨l1, l2, l3⟩
    simp only [party.store_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, fun p hp => l3 p (by omega)⟩

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g) {i : ℕ}
  (seeds : Slice U8) (hl : seeds.val.length = 32 * (g.ρ.held φ i).length)
include hX hg hl
theorem pieces_of_spec (mine : Slice Usize) (hm : nats mine.val = g.ρ.held φ i) :
    let F (m : ℕ) := piece φ g.ρ (seedAt φ g.ρ i (bytes seeds.val) m) g.salt m
    party.pieces_of x mine seeds ⦃ v drawn => (drawn = true ↔ ∀ m ∈ g.ρ.held φ i, (F m).isSome) ∧ (drawn = true →
      Stacked v.val ((g.ρ.held φ i).map fun m => (F m).getD 0) ∧ ∀ m ∈ g.ρ.held φ i, Small (reach g.ρ.piece) ((F m).getD 0)) ⦄ := by
  intro F
  have big := usize_big
  have hρ := hg.row.listed
  have most := (held_length (φ := φ) hρ i).trans (tame hρ).counts.1
  have lm : mine.val.length = (g.ρ.held φ i).length := by rw [← hm, nats_length]
  unfold party.pieces_of
  refine spec_bind (piece_shape_spec hg.row) fun shape hs => ?_
  step as ⟨z, ez⟩
  step as ⟨n, en⟩
  simp only [Slice.len_val, Slice.length] at en
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨ev, _⟩ => spec_bind (wiped_new_spec _ _) fun out eo => ?_
  unfold party.pieces_of_loop
  refine index_loop _ (fun k (s : Bool × alloc.vec.Vec I32) => s.2.val.length = n.val ∧
    (s.1 = true ↔ ∀ m ∈ (g.ρ.held φ i).take k, (F m).isSome) ∧ (s.1 = true → ∀ a < k,
      (∀ p < 2816, (s.2.val[2816 * a + p]!).val = coef ((F (g.ρ.held φ i)[a]!).getD 0) p) ∧
      Small (reach g.ρ.piece) ((F (g.ρ.held φ i)[a]!).getD 0))) _ _ _ _
    (by simp) ⟨by rw [eo, ev, List.length_replicate], by simp, by simp⟩ ?_ ?_
  · rintro m it it' ⟨d, o⟩ hlt e ⟨l1, l2, l3⟩
    dsimp only at l1 l2 l3
    have hlt : m.val < mine.val.length := by simpa using hlt
    simp only [party.pieces_of_loop.body, e, bind_tc_ok]
    step as ⟨j, e0⟩
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    refine spec_bind (slice_range seeds j j2 (by omega) (by omega)) fun s es => ?_
    refine spec_bind (slice_index mine m hlt) fun j3 e3 => ?_
    have v3 : j3.val = (g.ρ.held φ i)[m.val]! := by rw [e3, ← hm, nats_get _ hlt]
    refine spec_bind (piece_spec hX hs s x.salt j3) ?_
    rintro ⟨y, good⟩ ⟨u, hu, su, eu⟩
    have eF : F (g.ρ.held φ i)[m.val]! = if good then some u else none := by
      rw [← eu, hg.salt, v3, es, e0, show j2.val - 32 * m.val = 32 by omega]
      simp only [F]
      rw [seedAt_get φ g.ρ i _ (by omega), ← bytes_part]; rfl
    refine spec_bind (ct.open_spec _ good) fun b eb => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step as ⟨z', ez'⟩
    step as ⟨j5, e5⟩
    refine spec_bind (store_spec _ j5 _ (by rw [deref_val]; exact hu.1) (by
      show _ ≤ o.val.length; rw [l1, en, e5, ez, ez']; nlinarith)) fun r ⟨r1, r2, r3⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, r1.trans l1, ?_, fun c a ha => ?_⟩
    · rw [forall_take_succ _ (by omega), ← l2, eF, eb, Bool.and_eq_true]
      cases good <;> simp
    · rw [eb, Bool.and_eq_true] at c
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · refine ⟨fun p hp => ?_, (l3 c.1 a ha).2⟩
        rw [← (l3 c.1 a ha).1 p hp]
        exact congrArg _ (r2 _ (by rw [e5, ez']; nlinarith))
      · rw [eF, if_pos c.2, Option.getD_some]
        refine ⟨fun p hp => ?_, su⟩
        have k := r3 p hp
        rw [deref_val, e5, ez', hu.2 p hp] at k
        exact k
  · rintro it it' ⟨d, o⟩ e ⟨l1, l2, l3⟩
    simp only [party.pieces_of_loop.body, e, bind_tc_ok]
    simp only [Slice.len_val, Slice.length, lm, List.take_length] at l1 l2 l3
    refine (spec_ok _).2 ⟨_, rfl, l2, fun c => ⟨⟨by rw [l1, en, ez, List.length_map, lm], fun a ha p hp => ?_⟩, fun m hm => ?_⟩⟩
    · rw [List.length_map] at ha
      rw [(l3 c a ha).1 p hp, getElem!_pos (List.map _ _) a (by simpa using ha), List.getElem_map, getElem!_pos _ a ha]
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hm
      have := (l3 c a ha).2
      rwa [getElem!_pos _ a ha] at this
omit hl in
theorem noise_of_spec' (every : gauss.Shape) (he : IsShape every g.ρ.noise.1 g.ρ.noise.2 5 6) (s : U64) (key : Array U8 32#usize)
    (m : Usize) : party.noise_of x every s key m ⦃ y good => ∃ u, IsVec y.val u ∧ Small (reach g.ρ.noise) u ∧
      sample g.ρ.noise (φ.flow "noise" [bytes key.val, g.salt, le 8 m.val]) = if good then some u else none ⦄ := by
  have one : ∀ shape, IsShape shape g.ρ.noise.1 g.ρ.noise.2 5 6 → party.noise shape key x.salt m ⦃ y good => ∃ u, IsVec y.val u ∧
      Small (reach g.ρ.noise) u ∧
      sample g.ρ.noise (φ.flow "noise" [bytes key.val, g.salt, le 8 m.val]) = if good then some u else none ⦄ := by
    intro shape hs
    unfold party.noise
    simp only [lift, bind_tc_ok]
    refine spec_bind (Refine.Gauss.blocks_spec hs) fun n en => ?_
    have en : n.val = 320 := by omega
    refine spec_bind (hX.noise key x.salt _ n (by omega)) fun w ew => ?_
    rw [en, usize_cast_u64, hg.salt] at ew
    exact draw_spec (v := g.ρ.noise) hs _ _ (by rw [deref_val]; exact ew)
  unfold party.noise_of
  refine spec_bind (count_ones_spec s) fun c _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (noise_of_spec hg.row _) fun o ho => ?_
  cases o with
  | none => exact one every he
  | some v =>
    have e := ho v rfl
    refine spec_bind (shape_spec v (e ▸ (tame hg.row.listed).fits.2.1)) fun shape hs => one shape (e ▸ hs)
theorem noises_spec (p : U16) (hp : p.val = i) (held : Slice U64) (hh : IsSets held.val ((g.ρ.held φ i).map ((g.ρ.holders φ)[·]!))) :
    let F := noise φ g.ρ (seedAt φ g.ρ i (bytes seeds.val)) g.salt
    party.noises x p held seeds ⦃ r => if ∀ n ∈ g.ρ.own φ i, (F n).isSome then
      ∃ v, r = .Ok v ∧ Noises φ g.ρ i v.val fun n => (F n).getD 0 else r = .Err .Nobody ⦄ := by
  intro F
  have big := usize_big
  have hF := hg.fills
  have hρ := hg.row.listed
  have few := groups_length (φ := φ) hρ
  have n64 := (tame hρ).sizes.2.2.1
  have within : ∀ S ∈ g.ρ.groups φ, S ⊆ Icc 1 64 := fun S hS => (groups_mem hF hρ hS).2.trans (Finset.Icc_subset_Icc_right n64)
  unfold party.noises
  refine spec_bind (noise_shape_spec hg.row) fun every he => spec_bind (groups_spec hX hF hg.row) fun all ha => ?_
  have la : all.val.length = (g.ρ.groups φ).length := by simpa using congrArg List.length ha
  let own (k : ℕ) := (List.range k).filter fun n => {i} ⊆ (g.ρ.groups φ)[n]!
  refine spec_bind (Pₘ := fun (s : alloc.vec.Vec (U64 × alloc.vec.Vec SignedPoly) × Bool) =>
    (s.2 = true ↔ ∀ n ∈ g.ρ.own φ i, (F n).isSome) ∧ (s.2 = true → Noises φ g.ρ i s.1.val fun n => (F n).getD 0)) ?_ ?_
  · unfold party.noises_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec (U64 × alloc.vec.Vec SignedPoly) × Bool) => s.1.val.length ≤ k ∧
      (s.2 = true ↔ ∀ n ∈ own k, (F n).isSome) ∧ (s.2 = true → List.Forall₂ (fun y n => y.1.val = bitset (g.ρ.groups φ)[n]! ∧
        IsVec y.2.val ((F n).getD 0) ∧ Small (reach g.ρ.noise) ((F n).getD 0)) s.1.val (own k))) _ _ _ _
      (by simp) ⟨by simp, by simp [own], by simp [own]⟩ ?_ ?_
    · rintro m it it' ⟨o, d⟩ hlt e ⟨l1, l2, l3⟩
      dsimp only at l1 l2 l3
      have hlt : m.val < all.val.length := by simpa using hlt
      have es := (ha.get within (m := m.val) (by omega)).2
      simp only [party.noises_loop.body, e, bind_tc_ok]
      refine spec_bind (vec_index all m hlt) fun s1 e1 => spec_bind (has_spec s1 p) fun b eb => ?_
      rw [e1, es, hp] at eb
      split_ifs with c
      · have c := eb.1 c
        have eo : own (m.val + 1) = own m.val ++ [m.val] := by
          simp only [own, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            Finset.singleton_subset_iff, c, decide_true, if_true]
        refine spec_bind (vec_index all m hlt) fun s2 e2 => spec_bind (vec_index all m hlt) fun s3 e3 => ?_
        refine spec_bind (common_key_spec hX hF hρ held hh seeds hl s3 (by rw [e3, es]; exact c)) fun k ek => ?_
        refine spec_bind (noise_of_spec' hX hg every he s2 k m) ?_
        rintro ⟨y, good⟩ ⟨u, hu, su, eu⟩
        have eF : F m.val = if good then some u else none := by rw [← eu, ek, e3, es]; rfl
        refine spec_bind (ct.open_spec _ good) fun b1 eb1 => spec_bind (vec_index all m hlt) fun s4 e4 => ?_
        step as ⟨o1, eo1⟩
        refine ⟨_, rfl, by rw [eo1, List.length_append]; simp; omega, ?_, fun c' => ?_⟩
        · rw [eo, List.forall_mem_append, ← l2, eb1, Bool.and_eq_true]
          simp only [List.mem_singleton, forall_eq, eF]
          cases good <;> simp
        · rw [eb1, Bool.and_eq_true] at c'
          rw [eo, eo1]
          refine List.rel_append (l3 c'.1) (.cons ?_ .nil)
          rw [eF, if_pos c'.2, Option.getD_some]
          refine ⟨?_, hu, su⟩
          show s4.val = _
          rw [← es, ← e4, bitset_setOf (by have := s4.hBounds; simpa using this)]
      · have c : i ∉ (g.ρ.groups φ)[m.val]! := fun k => c (eb.2 k)
        have eo : own (m.val + 1) = own m.val := by
          simp only [own, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            Finset.singleton_subset_iff, c, decide_false, List.append_nil, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, eo ▸ l2, eo ▸ l3⟩
    · rintro it it' ⟨o, d⟩ e ⟨l1, l2, l3⟩
      simp only [party.noises_loop.body, e, bind_tc_ok]
      have eo : own all.len.val = g.ρ.own φ i := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, la]; rfl
      rw [eo] at l2 l3
      exact (spec_ok _).2 ⟨_, rfl, l2, l3⟩
  · rintro ⟨o, d⟩ ⟨l2, l3⟩
    cases d
    · exact (spec_ok _).2 (by rw [if_neg fun k => by simpa using l2.2 k])
    · exact (spec_ok _).2 (by rw [if_pos (l2.1 rfl)]; exact ⟨_, rfl, l3 rfl⟩)
end Refine.RimeWider.Load
