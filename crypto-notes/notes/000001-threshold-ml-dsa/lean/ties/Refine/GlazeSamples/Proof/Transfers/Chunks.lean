import Refine.GlazeSamples.Statement.Transfers
import Refine.GlazeLasting.Proof.Setup.Transfers.Cols
import Refine.GlazeLasting.Proof.Setup.Links
import Refine.MoulinUnaided.Proof.CoreBytes
import Refine.MoulinUnaided.Proof.CoreField
/-! # Sizes, names, nodes, weights and strings -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Words64 cshake stream strs)
open GlazeJoined (cut zeros)
open MoulinUnaided.Wire (Holding)
open Trees (Grown)

theorem grows_spec (a b : Usize) : setup.transfers.grows a b ⦃ g => g ↔ Grows a.val b.val ⦄ := by
  unfold setup.transfers.grows
  simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, eq_iff_iff, Grows]
  have e : ((a ^^^ b) &&& 1#usize).val = (a.val + b.val) % 2 := by
    rw [UScalar.val_and, UScalar.val_xor, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.xor_mod_two_eq]
  rw [UScalar.eq_equiv, e, gt_iff_lt, UScalar.lt_equiv]; rfl
theorem column_spec (run count : Usize) (hc : count.val = 220) : setup.transfers.column_bytes run count ⦃ r => r.val = if run.val = 1 then 75 else 48 ⦄ := by
  unfold setup.transfers.column_bytes
  have := base_val; have := usize_big
  split <;> rename_i c <;> simp only [bind_tc_ok]
  · rw [if_pos (by rw [c]; rfl)]; step*
  · rw [if_neg (show ¬ run.val = 1 from fun q => c (UScalar.eq_of_val_eq q))]; step*
theorem long [Ext] (O : Grown) [G : Trees.Grows O] (t count : Usize) (hc : count.val = 220) (ht : t.val = 1 ∨ t.val = 4) : (do
    let i1 ← trees.message_bytes setup.transfers.DEPTH
    let i2 ← setup.transfers.TREES
    let i3 ← i2 * i1
    let i4 ← setup.transfers.TREES
    let i5 ← i4 - 1#usize
    let i6 ← t / 4#usize
    let i7 ← 1#usize + i6
    let i8 ← setup.transfers.column_bytes i7 count
    let i9 ← i5 * i8
    i3 + i9) ⦃ r => r.val = if t.val = 1 then 19230 else 18528 ⦄ := by
  have := usize_big; have dv := depth_val
  step with G.size setup.transfers.DEPTH (by omega) as ⟨m, hm⟩
  step as ⟨a, ha⟩
  have : a.val * m.val = 17280 := by rw [ha, hm, dv]
  step as ⟨p, hp⟩
  step as ⟨a', ha'⟩
  step as ⟨u, hu⟩
  step as ⟨q, hq⟩
  step as ⟨k, hk⟩
  step with column_spec k count hc as ⟨z, hz⟩
  have : u.val * z.val = 26 * z.val := by rw [hu, ha']
  have : z.val ≤ 90 := by split_ifs at hz <;> omega
  step as ⟨y, hy⟩
  step as ⟨o, ho⟩
  split_ifs at hz ⊢ <;> omega
theorem size_spec [Ext] (O : Grown) [G : Trees.Grows O] (turn : Usize) (g : Bool) (count : Usize) (hc : count.val = 220) :
    setup.transfers.bytes turn g count ⦃ r => r.val = turnBytes turn.val g ⦄ := by
  unfold setup.transfers.bytes turnBytes
  have := base_val; have := usize_big; have := depth_val; have := seed_val
  step as ⟨i, hi⟩
  have iff : (g != decide (i = 1#usize)) = true ↔ ¬ (g = true ↔ turn.val % 2 = 1) := by
    have : i = 1#usize ↔ i.val = 1 := UScalar.eq_equiv i 1#usize
    rw [← hi]; cases g <;> simp [this]
  split <;> rename_i c
  · rw [if_neg (iff.1 c)]; exact (spec_ok _).2 rfl
  rw [if_pos (not_not.1 (mt iff.2 c))]
  split <;> rename_i e
  · step with MoulinUnaided.Wire.vector_values as ⟨v, hv⟩
    have f := congrArg MoulinUnaided.Wire.Form.len hv
    have n := congrArg MoulinUnaided.Wire.Form.count hv; have b := congrArg MoulinUnaided.Wire.Form.bits hv
    simp only [MoulinUnaided.Wire.formOf, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p] at n b
    refine spec_mono (MoulinUnaided.Wire.vector_len (by rw [n, b]; omega)) fun r hr => ?_
    rw [hr, f, e]; simp [MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p, base_val]
  · rw [e]; exact long O 1#usize count hc (.inl rfl)
  · rw [e]; exact long O 4#usize count hc (.inr rfl)
  · rw [e]; simpa using seed_val
  · rw [e]; simpa using seed_val
  · rw [e]; simpa using answer_spec
  · rw [e]; simpa using answer_spec
  · rename_i e0 e1 e4 e2 e5 e3
    have := Ne.intro e0; have := Ne.intro e1; have := Ne.intro e4; have := Ne.intro e2; have := Ne.intro e5; have := Ne.intro e3; have := Ne.intro e
    obtain ⟨k, hk⟩ : ∃ k, turn.val = k + 7 := ⟨turn.val - 7, by omega⟩
    rw [hk]; exact (spec_ok _).2 (by cases k <;> rfl)

theorem copy_ok (x : U8) : core.marker.CopyU8.cloneInst.clone x = ok x := rfl
theorem clone32 (x : Std.Array U8 32#usize) : (core.clone.CloneArray 32#usize core.clone.CloneU8).clone x = ok x := array_clone x
theorem arr_clone {T : Type} {N : Usize} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (x : Std.Array T N) : (core.clone.CloneArray N c).clone x = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c x fun _ _ => h _)
  exact e
theorem nodes_spec (b : Slice U8) {n} (h : b.val.length = 32 * n) : setup.transfers.nodes b ⦃ r => strs r.val.val = cut 32 n (bytes b.val) ⦄ := by
  unfold setup.transfers.nodes
  step as ⟨k, hk⟩
  step with filled _ _ (clone32 _) as ⟨v, hv⟩
  have kn : k.val = n := by simp [hk, h]
  simp only [zn, zd, bind_tc_ok]
  unfold setup.transfers.nodes_loop
  refine each_loop (fun z : zeroize.Zeroizing (alloc.vec.Vec _) => z.val.val) _ (fun i a => bytes a.val = ((bytes b.val).drop (32 * i)).take 32) _ _ _ (by simp) ?_ ?_
  · intro i it it' z hi e l _
    have hi : i.val < n := by simpa [hv, kn] using hi
    have l : z.val.val.length = n := by simpa [hv, kn] using l
    have := b.property
    simp only [setup.transfers.nodes_loop.body, e, bind_tc_ok, zm, lift, Array.to_slice_mut]
    step with vec_mut z.val i (by omega) as ⟨a, back, _, hb⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with slice_range b i1 i3 (by omega) as ⟨s, hs⟩
    have ls : s.val.length = 32 := by simp [hs]; omega
    step with copied _ copy_ok a.to_slice s (by simp [ls]) as ⟨t, ht⟩
    exact ⟨_, _, rfl, hb _, by rw [back_val _ _ (by simp [ht, ls]), ht, hs, bytes_take, bytes_drop, h1]; congr 1; omega⟩
  · intro it it' z e l h _
    simp only [setup.transfers.nodes_loop.body, e, bind_tc_ok]
    have l : z.val.val.length = n := by simpa [hv, kn] using l
    refine ⟨_, rfl, List.ext_getElem (by simp [strs, cut, l]) fun i h1 h2 => ?_⟩
    have hi : i < n := by simpa [cut] using h2
    have := h i (by simpa [hv, kn] using hi)
    rw [getElem!_pos _ _ (by omega)] at this
    simpa [strs, cut] using this
theorem twins_spec (s : Slice U8) (n : Usize) (h : 64 * n.val ≤ s.length) :
    setup.transfers.twins s n ⦃ r => r.val.val.map (strs ·.val) = (cut 64 n.val (bytes s.val)).map (cut 32 2) ⦄ := by
  have h : 64 * n.val ≤ s.val.length := h
  have := s.property
  unfold setup.transfers.twins
  step with filled _ _ (arr_clone _ clone32 _) as ⟨v, hv⟩
  simp only [zn, bind_tc_ok]
  step as ⟨m, hm⟩
  unfold setup.transfers.twins_loop
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec (Std.Array (Std.Array U8 32#usize) 2#usize))) => z.val.val.length = n.val ∧
    ∀ i < k, bytes (z.val.val[i / 2]!.val[i % 2]!).val = ((bytes s.val).drop (32 * i)).take 32) _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · rintro i it it' z hi e ⟨l, inv⟩
    simp only [setup.transfers.twins_loop.body, e, bind_tc_ok, zm, lift, Array.to_slice_mut]
    step as ⟨j, hj⟩
    step with vec_mut z.val j (by omega) as ⟨a, back, ha, hb⟩
    step as ⟨c, hc⟩
    step as ⟨a1, back1, _, hb1⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with slice_range s i1 i3 (by omega) as ⟨u, hu⟩
    have lu : u.val.length = 32 := by simp [hu]; omega
    step with copied _ copy_ok a1.to_slice u (by simp [lu]) as ⟨t, ht⟩
    refine ⟨_, rfl, by simp [hb, l], fun k hk => ?_⟩
    simp only [hb, hb1]
    by_cases p : k / 2 = j.val
    · rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, p.symm⟩, Array.set_val_eq]
      by_cases q : k = i.val
      · rw [List.set_getElem!_eq _ _ _ _ ⟨by simp; omega, by omega⟩, back_val _ _ (by simp [ht, lu]), ht, hu, bytes_take, bytes_drop, h1, q]; congr 1; omega
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), ha, ← p]; exact inv k (by omega)
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact inv k (by omega)
  · rintro it it' z e ⟨l, inv⟩
    simp only [setup.transfers.twins_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [cut, l]) fun i h1 h2 => ?_⟩
    have hi : i < n.val := by simpa [cut] using h2
    have a := inv (2 * i) (by omega); have b := inv (2 * i + 1) (by omega)
    rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, getElem!_pos z.val.val _ (by omega)] at a
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, getElem!_pos z.val.val _ (by omega)] at b
    obtain ⟨x, y, q⟩ := List.length_eq_two.1 (show (z.val.val[i]'(by omega)).val.length = 2 by simp)
    simp only [List.getElem_map, cut, List.getElem_range, q, strs, List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append] at a b ⊢
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at a b
    rw [a, b, show 32 * (2 * i) = 64 * i by ring, show 32 * (2 * i + 1) = 64 * i + 32 by ring]
    simp [List.drop_take, List.take_take, List.drop_drop]

theorem size_le (ρ : Run) : 48 ≤ ρ.size ∧ ρ.size ≤ 90 := by rw [Run.size]; split <;> omega
abbrev Three := Std.Array U64 3#usize
theorem more {l : List Three} {k chi} {a : Three} (h : Weights l k chi) (ha : Has a.val (chi k)) : Weights (l ++ [a]) (k + 1) chi :=
  ⟨by simp [h.1], fun ν hν => by
    by_cases c : ν < k
    · rw [List.getElem!_append_left _ _ _ (h.1 ▸ c)]; exact h.2 ν c
    · obtain rfl : ν = k := by omega
      rw [getElem!_pos _ _ (by simp [h.1])]; simpa [h.1] using ha⟩
theorem weights_spec {r ρ} (h : RunIs r ρ) (seed : Slice U8) (hs : seed.val.length = 32) :
    setup.transfers.Run.weights r seed ⦃ w => Weights w.val.val (8 * ρ.size) (ρ.chi (bytes seed.val)) ⦄ := by
  have := size_le ρ; have := usize_big; have sz := h.size
  unfold setup.transfers.Run.weights
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.fed_labelled "glaze-lasting/run-weights" _ (by decide) (by decide) (by decide)) fun x hx => ?_
  refine spec_bind (Glaze.fed_string hx _ (by rw [deref_val, h.fields.2]; norm_num)) fun x1 h1 => ?_
  refine spec_bind (Glaze.fed_string h1 _ (by omega)) fun x2 h2 => ?_
  refine spec_bind (Glaze.fed_finish h2) fun s hs' => ?_
  rw [deref_val, h.fields.1, List.nil_append, List.singleton_append] at hs'
  set f := stream cshake "glaze-lasting/run-weights" [ρ.psid ++ ρ.way, bytes seed.val]
  step as ⟨i, hi⟩
  simp only [zn, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (alloc.vec.Vec _) => Weights z.val.val n.val (ρ.chi (bytes seed.val))) ?_ fun z hz => ?_
  · unfold setup.transfers.Run.weights_loop0
    refine index_loop _ (fun k (x : mldsa.keccak.Stream × Std.Array U8 20#usize × zeroize.Zeroizing (alloc.vec.Vec _)) => Gives x.1 f (20 * k) ∧
      Weights x.2.2.val.val k (ρ.chi (bytes seed.val))) _ _ _ _ (by simp) ⟨hs', rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨t, b, z⟩ hk e ⟨g, inv⟩
      simp only [setup.transfers.Run.weights_loop0.body, e, bind_tc_ok, zm, lift, Array.to_slice_mut]
      step with Mldsa.squeeze_spec t _ g as ⟨t', y, l, ey, g'⟩
      have l : y.val.length = 20 := by simpa using l
      have eb := back_val b y l
      step with read_spec _ (by rw [to_slice_val, eb]; omega) as ⟨a, ha⟩
      have := inv.1
      step as ⟨v, hv⟩
      refine ⟨_, rfl, by simpa [Nat.mul_succ] using g', hv ▸ more inv ?_⟩
      rw [to_slice_val, eb, List.take_of_length_le (by simp [l]), ey] at ha
      rw [Run.chi, if_pos (by omega)]; simpa using ha
    · rintro it it' ⟨t, b, z⟩ e ⟨-, inv⟩
      simp only [setup.transfers.Run.weights_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, inv⟩
  step as ⟨m, hm⟩
  unfold setup.transfers.Run.weights_loop1
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec _)) => Weights z.val.val (n.val + k) (ρ.chi (bytes seed.val))) _ _ _ _ (by simp) hz ?_ ?_
  · intro k it it' z hk e inv
    simp only [setup.transfers.Run.weights_loop1.body, e, bind_tc_ok, zm]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc, _⟩
    step as ⟨u, hu⟩
    have := inv.1
    step as ⟨v, hv⟩
    refine ⟨_, rfl, hv ▸ more (k := n.val + k.val) inv fun w hw e he => ?_⟩
    have hw : w < 3 := by simpa using hw
    have he : e < 64 := he
    rw [Run.chi, if_neg (by omega), show n.val + k.val - (8 * ρ.size - 160) = k.val by omega, hu, Array.set_val_eq, Pi.single_apply]
    show _ = if 64 * w + e = _ then _ else _
    by_cases q : w = b.val
    · rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hw, q.symm⟩, hc, s64, bit_mod, if_pos he, Nat.shiftLeft_eq, one_mul, bit_pow]
      split_ifs <;> first | rfl | omega
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), if_neg (by omega)]; interval_cases w <;> simp
  · intro it it' z e inv
    simp only [setup.transfers.Run.weights_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [show n.val + m.val = 8 * ρ.size by omega] at inv⟩
theorem low_chi (ρ : Run) (seed ν) (h : ν < 8 * ρ.size) : Low (ρ.chi seed ν) := by
  have := size_le ρ
  rw [Run.chi]; split
  · exact low_bits (by simp)
  · exact fun j hj => by rw [Pi.single_apply, if_neg (by omega)]
end Refine.GlazeSamples.Transfers.Turns
