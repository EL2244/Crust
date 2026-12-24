import Refine.GlazeJoined.Proof.Group
/-! # The sums of the padded cells -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec unpack pack nats_get range_get list_set_get)
namespace Coord

theorem mapM_snoc {α β : Type} (f : α → Option β) (l : List α) (x : α) : (l ++ [x]).mapM f = (l.mapM f).bind fun v => (f x).map fun y => v ++ [y] := by
  rw [List.mapM_append]; cases l.mapM f <;> cases h : f x <;> simp [h]
theorem mapM_shape {α β : Type} {f : α → Option β} {Q : β → Prop} (h : ∀ x y, f x = some y → Q y) {l : List α} {v} (e : l.mapM f = some v) :
    v.length = l.length ∧ ∀ y ∈ v, Q y := by
  induction l using List.reverseRecOn generalizing v with
  | nil => cases e; simp
  | append_singleton l x ih =>
    rw [mapM_snoc, Option.bind_eq_some_iff] at e
    obtain ⟨u, e1, e2⟩ := e
    obtain ⟨y, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    exact ⟨by simp [(ih e1).1], fun z m => (List.mem_append.1 m).elim ((ih e1).2 z) fun m => List.mem_singleton.1 m ▸ h _ _ e3⟩
theorem owned_take (x : List (Vec U8)) {i : ℕ} (h : i < x.length) : (owned x).take (i + 1) = (owned x).take i ++ [text x[i]] := by
  rw [List.take_succ_eq_append_getElem (by simpa [owned] using h)]; simp [owned, text]
theorem owned_length (x : List (Vec U8)) : (owned x).length = x.length := by simp [owned]
theorem owned_all {x : List (Vec U8)} {p : ℕ → Prop} : (∀ y ∈ owned x, p y.length) ↔ ∀ j, 0 ≤ j → j < x.length → p x[j]!.val.length := by
  simp only [owned, List.forall_mem_map, bytes_length]
  refine ⟨fun h j _ hj => getElem!_pos x j hj ▸ h _ (List.getElem_mem hj), fun h y m => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  exact getElem!_pos x j hj ▸ h j (Nat.zero_le _) hj

theorem all_of_spec (x : Replies) (n : Usize) : coordinator.all_of x n ⦃ b => b = true ↔ ∀ y ∈ owned x.val, y.length = n.val ⦄ := by
  unfold coordinator.all_of coordinator.all_of_loop
  refine spec_mono (all_loop _ (fun j => x.val[j]!.val.length = n.val) _ _ _ (by simp) ?_ ?_) fun b hb => by
    rw [hb, owned_all (p := (· = n.val))]; simp
  · intro i it it' o _ hi e
    simp only [coordinator.all_of_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by rw [getElem!_pos _ _ (by simpa using hi), ← hv]; simp [UScalar.eq_equiv]⟩
  · intro it it' o e; simp [coordinator.all_of_loop.body, e]
theorem add_cells_spec (w64 : Words64) (acc : Slice U32) (b : Slice U8) (w : U32) (hw : w.val = 11) (hn : acc.length < 2 ^ 32 ∧ 8 ∣ acc.length * 11)
    (hb : b.length < 2 ^ 56) (ha : ∀ i < acc.length, acc.val[i]!.val < 2 ^ 11) : coordinator.add_cells acc b w ⦃ r s => s.length = acc.length ∧
      (∀ i < acc.length, s.val[i]!.val < 2 ^ 11) ∧ (r = true ↔ (unpack 11 acc.length (bytes b.val)).isSome) ∧
      ∀ v ∈ unpack 11 acc.length (bytes b.val), ∀ i < acc.length, s.val[i]!.val = (acc.val[i]!.val + v[i]!) % 2 ^ 11 ⦄ := by
  unfold coordinator.add_cells
  step with unpack_bits_spec w64 b w (by omega) acc.len (by rw [hw]; simpa using hn) hb as ⟨o, ho⟩
  rw [hw, show acc.len.val = acc.length by simp] at ho
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, ha, by simp, by simp⟩
  | some v =>
    obtain ⟨lv, bv⟩ := unpack_good ho.symm
    have lv : v.val.length = acc.val.length := by simpa using lv
    refine spec_bind (Pₘ := fun s => s.length = acc.length ∧ ∀ i < acc.length, s.val[i]!.val = (acc.val[i]!.val + (nats v.val)[i]!) % 2 ^ 11) ?_
      fun s hs => (spec_ok _).2 ⟨hs.1, fun i hi => hs.2 i hi ▸ Nat.mod_lt _ (by norm_num), by simp, by rintro _ ⟨⟩; exact hs.2⟩
    unfold coordinator.add_cells_loop
    refine index_loop _ (fun k (s : Slice U32) => s.val.length = acc.val.length ∧ ∀ i < acc.length, s.val[i]!.val =
      if i < k then (acc.val[i]!.val + (nats v.val)[i]!) % 2 ^ 11 else acc.val[i]!.val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · intro i it it' s hi e ⟨h1, h2⟩
      have hi : i.val < acc.val.length := by simpa using hi
      simp only [coordinator.add_cells_loop.body, e, bind_tc_ok]
      step as ⟨a, ea⟩; step as ⟨y, ey⟩
      have ea' : a.val = acc.val[i.val]!.val := by rw [ea, ← getElem!_pos s.val _ (by omega), h2 _ hi, if_neg (by omega)]
      have ey' : (nats v.val)[i.val]! = y.val := by rw [nats_get _ (by omega), ey, getElem!_pos]
      have := ha _ hi
      have := bv _ (ey' ▸ getElem!_pos (nats v.val) i.val (by simp; omega) ▸ List.getElem_mem _)
      step as ⟨t, et⟩; step as ⟨m, em⟩
      have vm : m.val = 2 ^ 11 := by rw [em, hw]; simp [U32.size, U32.numBits]
      step as ⟨m1, em1⟩; step as ⟨z, ez⟩; step as ⟨s1, es⟩
      refine ⟨_, rfl, by rw [es]; simpa using h1, fun j hj => ?_⟩
      rw [es, Slice.set_val_eq, list_set_get _ _ _ _ (by omega)]
      split
      · rename_i c; rw [c, if_pos (by omega), ez, Scalar.and_low (k := 11) (by omega), et, ea', ey']
      · rw [h2 j hj]; exact if_congr (by omega) rfl rfl
    · intro it it' s e ⟨h1, h2⟩
      simp only [coordinator.add_cells_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, if_pos (by simpa using hi)]⟩
theorem added_spec (w64 : Words64) (x : Replies) (w : U32) (hw : w.val = 11) (n : Usize) (hn : n.val < 2 ^ 32 ∧ 8 ∣ n.val * 11)
    (hx : ∀ y ∈ x.val, 64 ≤ y.length ∧ y.length < 2 ^ 56) : coordinator.added x w n ⦃ r =>
      match (owned x.val).mapM fun y => unpack 11 n.val (y.drop 64) with
      | none => r = none
      | some v => ∃ cms acc, r = some (cms, acc) ∧ strs cms.val = (owned x.val).map (·.take 64) ∧ acc.val.length = n.val ∧
          ∀ i < n.val, acc.val[i]!.val = (v.map (·[i]!)).sum % 2 ^ 11 ⦄ := by
  let I (k : ℕ) (s : Vec U32 × Vec Digest × Bool) : Prop := s.1.val.length = n.val ∧ (∀ i < n.val, s.1.val[i]!.val < 2 ^ 11) ∧
    strs s.2.1.val = ((owned x.val).take k).map (·.take 64) ∧ (s.2.2 = true ↔ (((owned x.val).take k).mapM fun y => unpack 11 n.val (y.drop 64)).isSome) ∧
    ∀ v ∈ ((owned x.val).take k).mapM fun y => unpack 11 n.val (y.drop 64), ∀ i < n.val, s.1.val[i]!.val = (v.map (·[i]!)).sum % 2 ^ 11
  unfold coordinator.added
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun a0 ⟨e0, l0⟩ => ?_
  have z (i : ℕ) (hi : i < n.val) : a0.val[i]!.val = 0 := by rw [e0, getElem!_pos _ _ (by simpa using hi)]; simp
  refine spec_bind (Pₘ := I x.length) ?_ ?_
  · unfold coordinator.added_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨l0, fun i hi => by rw [z i hi]; norm_num, by simp [strs], by simp, by rintro _ ⟨⟩ i hi; simpa using z i hi⟩ ?_ ?_
    · rintro l it it' ⟨acc, cms, o⟩ hl e ⟨h1, h2, h3, h4, h5⟩
      have hl : l.val < x.val.length := by simpa using hl
      dsimp only at h1 h2 h3 h4 h5
      have lc : cms.val.length = l.val := by simpa [strs, owned, hl.le] using congrArg List.length h3
      have := x.property
      simp only [coordinator.added_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      step as ⟨y, ey⟩
      have hy := hx y (ey ▸ List.getElem_mem hl)
      step as ⟨s, s1, s2⟩
      step with arrays_spec s as ⟨u, hu⟩
      rw [s2] at hu
      have lu : u.val.length = 1 := by simpa [strs, cut] using congrArg List.length hu
      step as ⟨a, ea⟩; step as ⟨c1, ec⟩; step as ⟨y', ey'⟩
      obtain rfl : y' = y := ey'.trans ey.symm
      step as ⟨t, t1, t2⟩
      have la : acc.slice.length = n.val := h1
      step with add_cells_spec w64 acc.slice t w hw (la ▸ hn) (by scalar_tac) (la ▸ h2) as ⟨b, s3, g1, g2, g3, g4⟩
      rw [la] at g1 g2 g3 g4
      have et : bytes t.val = (text y').drop 64 := by rw [t1, bytes_drop]; rfl
      have ea' : bytes a.val = (text y').take 64 := by
        have := congrArg (·[0]!) hu
        rw [Glaze.strs_index _ _ (by omega)] at this
        rw [ea, this, s1]; simp [cut, List.slice, text, bytes_take]
      refine ⟨_, rfl, g1, g2, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [owned_take _ hl, ← ey]
      · rw [ec, strs, List.map_append, ← strs, h3, List.map_append, List.map_singleton, List.map_singleton, ea']
      · rw [mapM_snoc, Bool.and_eq_true, h4, g3, et]
        generalize List.mapM (m := Option) _ _ = o'
        cases o' <;> simp
      · intro v m i hi
        rw [mapM_snoc, Option.mem_def, Option.bind_eq_some_iff] at m
        obtain ⟨p, m1, m2⟩ := m
        obtain ⟨q, m3, rfl⟩ := Option.map_eq_some_iff.1 m2
        have := g4 q (by rw [et]; exact m3) i hi
        rw [show acc.slice.val = acc.val from rfl, h5 p m1 i hi] at this
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact this.trans (Nat.mod_add_mod ..)
    · rintro it it' ⟨acc, cms, o⟩ e hI
      simp only [coordinator.added_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
  · rintro ⟨acc, cms, o⟩ ⟨h1, -, h3, h4, h5⟩
    dsimp only at h1 h3 h4 h5 ⊢
    rw [List.take_of_length_le (by simp [owned])] at h3 h4 h5
    show (if o = true then _ else _) ⦃ _ ⦄
    cases e : (owned x.val).mapM fun y => unpack 11 n.val (y.drop 64) with
    | none => rw [e] at h4; rw [if_neg (by simpa using h4)]; exact (spec_ok _).2 rfl
    | some v => rw [e] at h4 h5; rw [if_pos (h4.2 rfl)]; exact (spec_ok _).2 ⟨_, _, rfl, h3, h1, h5 v rfl⟩
theorem cut_spec (w64 : Words64) (sid : Digest) (b : Usize) (acc : Slice U32) (per : Usize) (w : U32) (hw : w.val = 11) (c : ℕ) (hc : c ≤ 2048)
    (hp : 1 ≤ per.val ∧ per.val ≤ 306) (hl : acc.val.length = per.val * c) (ha : ∀ i < acc.val.length, acc.val[i]!.val < 2 ^ 11) :
    coordinator.cut sid b acc per w ⦃ sums leaves => owned sums.val = (List.range per.val).map (fun k => pack 11 ((List.range c).map fun i => acc.val[k * c + i]!.val)) ∧
      strs leaves.val = (owned sums.val).zipIdx.map (fun (y, k) => sumLeaf cshake (bytes sid.val) b.val k y) ∧ ∀ y ∈ sums.val, y.length ≤ 2816 ⦄ := by
  have big := w64.max
  unfold coordinator.cut coordinator.cut_loop
  refine index_loop _ (fun k (s : Vec (Vec U8) × Vec Digest) => owned s.1.val = (List.range k).map (fun k => pack 11 ((List.range c).map fun i => acc.val[k * c + i]!.val)) ∧
    strs s.2.val = (owned s.1.val).zipIdx.map (fun (y, k) => sumLeaf cshake (bytes sid.val) b.val k y) ∧ ∀ y ∈ s.1.val, y.length ≤ 2816) _ _ _ _ (by simp)
    (by simp [owned, strs]) ?_ ?_
  · rintro k it it' ⟨sums, lv⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have l1 : sums.val.length = k.val := by simpa [owned] using congrArg List.length h1
    have l2 : lv.val.length = k.val := by simpa [owned, strs, l1] using congrArg List.length h2
    have top : (k.val + 1) * c ≤ per.val * c := Nat.mul_le_mul_right _ hk
    have p : (k.val + 1) * c = k.val * c + c := by ring
    have q : per.val * c ≤ 306 * 2048 := Nat.mul_le_mul hp.2 hc
    have cut (j : ℕ) : j * acc.len.val / per.val = j * c := by
      rw [show acc.len.val = per.val * c from hl, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
    have fit (j : ℕ) (hj : j ≤ 306) : j * acc.len.val ≤ Usize.max :=
      (Nat.mul_le_mul hj (show acc.len.val ≤ 306 * 2048 from hl.trans_le q)).trans (by omega)
    simp only [coordinator.cut_loop.body, e, bind_tc_ok]
    have := fit k.val (by omega)
    step as ⟨i, ei⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    have := fit i2.val (by omega)
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    rw [ei, cut] at e1; rw [e3, cut, e2] at e4
    step as ⟨s, s1, s2⟩
    have ls : s.val.length = c := by have : s.val.length = i4.val - i1.val := s2; omega
    have get (j : ℕ) (hj : j < c) : s.val[j]! = acc.val[k.val * c + j]! := by
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]; simp only [s1, List.slice, List.getElem_take, List.getElem_drop, e1]
    step with pack_bits_spec w64 s w (by omega) (fun y m => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
      rw [hw, ← getElem!_pos s.val j hj, get j (by omega)]; exact ha _ (by omega)) (alloc.vec.Vec.new U8) (by simp; omega) as ⟨u, u1, u2⟩
    have lu : u.val.length ≤ 2816 := by rw [hw] at u2; simp at u2; omega
    step with sum_leaf_spec sid b k u.deref (by simp; omega) as ⟨a, ea⟩
    step as ⟨lv1, f1⟩; step as ⟨sums1, f2⟩
    have eo : owned sums1.val = owned sums.val ++ [text u] := by rw [f2]; simp [owned, text]
    refine ⟨_, rfl, ?_, ?_, fun y m => ?_⟩ <;> dsimp only at *
    · rw [eo, h1, List.range_succ, List.map_append, List.map_singleton, u1, hw, Glaze.nats_ext ls fun j hj => congrArg UScalar.val (get j hj)]; simp [text]
    · rw [eo, f1, strs, List.map_append, ← strs, h2, List.zipIdx_append, List.map_append, owned_length, l1]; simp [ea, text]
    · rw [f2] at m; exact (List.mem_append.1 m).elim (h3 y) fun m => List.mem_singleton.1 m ▸ lu
  · rintro it it' ⟨sums, lv⟩ e hI
    simp only [coordinator.cut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

end Coord
end Refine.GlazeJoined
