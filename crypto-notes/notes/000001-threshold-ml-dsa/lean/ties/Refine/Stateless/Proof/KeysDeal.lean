import Refine.Stateless.Proof.KeysDraw
/-! # The digest of the dealer's draws, and each party's keys -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (RustTag Rule IsKey slice_read vec_read vec_write at_array set_at below_iff nats_iff clone32 vec_zeroize_spec)

theorem values_piece {l : List U32} {s : KeyPiece} (h : IsPiece l s) :
    values l = (List.ofFn s.1 ++ List.ofFn s.2).flatMap (le 3 ·.val) := by
  have e : nats l = (List.ofFn s.1 ++ List.ofFn s.2).map (·.val) := by
    have a : nats (l.take 1280) = _ := h.1
    have b : nats (l.drop 1280) = _ := h.2
    rw [← List.take_append_drop 1280 l, nats_append, a, b, List.map_append, List.map_ofFn, List.map_ofFn]; rfl
  have r : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]
  calc values l = ((List.range l.length).map (l[·]!)).flatMap (le 3 ·.val) := by rw [List.flatMap_map]; rfl
    _ = (nats l).flatMap (le 3) := by rw [r, nats, List.flatMap_map]
    _ = _ := by rw [e, List.flatMap_map]
theorem draws_len : keys.DRAWS_LEN ⦃ _ => True ⦄ := by
  have := parties; have := three; have := usize_big
  unfold keys.DRAWS_LEN; step*
theorem digest_spec [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) (d : keys.Dealing) {piece key}
    (h : IsDealing d piece key) (hk : ∀ n, (key n).length = 32) : keys.Dealing.digest d ⦃ r => bytes r.val =
      .ofFn (T.view (ascii "dealer-draws") ((List.finRange 4).flatMap fun j =>
        (List.ofFn (piece j).1 ++ List.ofFn (piece j).2).flatMap (le 3 ·.val) ++ key j ++ key (10 + j) ++
          (List.range' (j + 1) (3 - j)).flatMap fun l => key (4 + pairAt j l))) ⦄ := by
  have h4 := parties; have big := usize_big; have := three
  have lp (j : ℕ) (hj : j < 4) : (d.pieces.val[j]!).val.length = 2816 := (isPiece_iff.1 (h.pieces ⟨j, hj⟩)).1
  have rows (j : ℕ) : ((List.range' (j + 1) (3 - j)).flatMap fun l => key (4 + pairAt j l)).length = 32 * (3 - j) := by
    simp [List.length_flatMap, hk, Nat.mul_comm]
  unfold keys.Dealing.digest
  step with draws_len as ⟨n⟩
  simp only [alloc.vec.Vec.with_capacity]
  step with show keys.Dealing.digest_loop0 ⟨0#usize, params.PARTIES⟩ d (.new U8) ⦃ r => bytes r.val = bytes (alloc.vec.Vec.new U8).val ++
      (List.range params.PARTIES.val).flatMap fun j => values (d.pieces.val[j]!).val ++ key j ++ key (10 + j) ++
        (List.range' (j + 1) (3 - j)).flatMap fun l => key (4 + pairAt j l) ⦄ from append_loop _ _ _ _ 8608
    (fun j hj => by simp only [List.length_append, values_length, lp j (by omega), hk, rows]; omega)
    (fun j it it' o hj e l => by
      have hj : j.val < 4 := by omega
      have l : o.val.length ≤ 25824 := by simp at l; omega
      simp only [keys.Dealing.digest_loop0.body, e, bind_tc_ok]
      step as ⟨n, en⟩
      step as ⟨m, em⟩
      step with at_array as ⟨v, ev⟩
      step with put_values_spec v.deref (.with_capacity U8 m) (by rw [deref_val, ev, lp _ hj]; simp; omega) as ⟨b, eb⟩
      rw [deref_val, ev, with_capacity_val, bytes_nil, List.nil_append] at eb
      have lb : b.val.length = 8448 := by rw [← bytes_length, eb, values_length, lp _ hj]
      step with code_fixed_spec o b.deref (by rw [deref_val]; omega) as ⟨o1, e1⟩
      have l1 : o1.val.length ≤ 34272 := by rw [← bytes_length, e1]; simp; omega
      step with at_array as ⟨a, ea⟩
      step as ⟨s2, f2⟩
      step with code_fixed_spec o1 s2 (by rw [f2]; simp; omega) as ⟨o2, e2⟩
      have l2 : o2.val.length ≤ 34304 := by rw [← bytes_length, e2, f2]; simp; omega
      step with at_array as ⟨c, ec⟩
      step as ⟨s3, f3⟩
      step with code_fixed_spec o2 s3 (by rw [f3]; simp; omega) as ⟨o3, e3⟩
      have l3 : o3.val.length ≤ 34336 := by rw [← bytes_length, e3, f3]; simp; omega
      refine spec_bind (vec_zeroize_spec _ b) fun _ _ => ?_
      step as ⟨i, ei⟩
      have inner : keys.Dealing.digest_loop0_loop0 ⟨i, params.PARTIES⟩ d.pair o3 j ⦃ r => bytes r.val = bytes o3.val ++
          (List.range' (j.val + 1) (3 - j.val)).flatMap fun l => key (4 + pairAt j.val l) ⦄ := by
        unfold keys.Dealing.digest_loop0_loop0
        refine index_loop _ (fun n r => j.val < n ∧ bytes r.val = bytes o3.val ++
          (List.range' (j.val + 1) (n - (j.val + 1))).flatMap fun l => key (4 + pairAt j.val l)) _ _ _ _ (by omega)
          ⟨by omega, by simp [ei]⟩ ?_ ?_
        · rintro l it it' r hl e ⟨jl, hI⟩
          simp only [keys.Dealing.digest_loop0_loop0.body, e, bind_tc_ok]
          have lr : r.val.length ≤ 34336 + 32 * 4 := by
            rw [← bytes_length, hI]; simp [List.length_flatMap, hk]; omega
          step with at_array as ⟨x, ex⟩
          step with at_array as ⟨y, ey⟩
          step as ⟨s, es⟩
          step with code_fixed_spec r s (by rw [es]; simp; omega) as ⟨r', er⟩
          refine ⟨_, rfl, by omega, ?_⟩
          rw [er, hI, es, Std.Array.val_to_slice, ey, ex, h.pairs _ hj _ (by omega), if_pos (by omega),
            show l.val + 1 - (j.val + 1) = l.val - (j.val + 1) + 1 by omega, List.range'_concat, List.flatMap_append,
            List.flatMap_singleton, List.append_assoc, show j.val + 1 + 1 * (l.val - (j.val + 1)) = l.val by omega]
        · rintro it it' r e ⟨-, hI⟩
          simp only [keys.Dealing.digest_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, by rwa [h4, show 4 - (j.val + 1) = 3 - j.val by omega] at hI⟩
      step with inner as ⟨o4, e4⟩
      refine ⟨_, rfl, ?_⟩
      rw [e4, e3, e2, e1, f2, f3, deref_val, eb, Std.Array.val_to_slice, Std.Array.val_to_slice, ea, ec, (h.keys _ hj).1,
        (h.keys _ hj).2]
      simp only [List.append_assoc])
    (fun it it' o e => by simp [keys.Dealing.digest_loop0.body, e]) as ⟨x, ex⟩
  have e : bytes x.val = (List.finRange 4).flatMap fun j =>
      (List.ofFn (piece j).1 ++ List.ofFn (piece j).2).flatMap (le 3 ·.val) ++ key j ++ key (10 + j) ++
        (List.range' (j + 1) (3 - j)).flatMap fun l => key (4 + pairAt j l) := by
    rw [ex, h4, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun j _ => by rw [values_piece (h.pieces j)]
  have lx : x.val.length ≤ 4 * 8608 := by
    rw [← bytes_length, ex, h4]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton, List.length_append, values_length,
      lp 0 (by omega), lp 1 (by omega), lp 2 (by omega), lp 3 (by omega), hk, rows]
    simp
  step as ⟨p, ep⟩
  step with hT.view p x.deref (by simp [Brief, ep]) (by simp only [Brief, deref_val]; omega) as ⟨r, er⟩
  refine spec_bind (vec_zeroize_spec _ x) fun _ _ => (spec_ok _).2 ?_
  rw [er, deref_val, e, show bytes p.val = ascii "dealer-draws" by rw [ep]; rfl]
theorem tags_small {l : List RustTag} {U} (h : IsLasting l U) : ∀ i < 2816, ∀ r < 9, ((l[i]!).val[r]!).val < q := fun i hi r hr => by
  have := (below_iff.1 (h.2 (polyAt (i / 256)) ⟨i % 256, by omega⟩)).2 ⟨r, hr⟩
  rw [place_polyAt (by omega), show 256 * (i / 256) + i % 256 = i by omega] at this
  rw [this]; exact ZMod.val_lt _
theorem piece_small {l : List U32} {s} (h : IsPiece l s) : ∀ i < 2816, (l[i]!).val < q := fun i hi => by
  obtain ⟨-, v1, v2⟩ := isPiece_iff.1 h
  by_cases c : i < 1280
  · rw [v1 ⟨i, c⟩]; exact ZMod.val_lt _
  · have := v2 ⟨i - 1280, by omega⟩
    rw [show 1280 + (i - 1280) = i by omega] at this
    rw [this]; exact ZMod.val_lt _
section Cells
variable {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val)
include h
theorem get_eq : Std.Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (at_array a i h)
  rw [e, hy]
theorem mut_eq : Std.Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  rw [Std.Array.index_mut_usize, get_eq a i h, bind_tc_ok]
omit [Inhabited T] in
theorem update_eq (v : T) : Std.Array.update a i v = ok (a.set i v) := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Std.Array.update_spec a i v (by simpa using h))
  rw [e, hy]
end Cells
theorem dealt_keys [nunatak_stateless.Ext] {O : Oracles} (hO : Runs O) (d : keys.Dealing) {piece key} (h : IsDealing d piece key)
    (me : Usize) (hme : me.val < 4) (kd : Std.Array U8 64#usize) (pk : Slice U8) (pub) (t0 : Slice I32) {v}
    (hv : oracle.RULES = ok v) : keys.Dealing.keys d me kd pk pub t0 ⦃ k => k.me = me ∧ k.kd = kd ∧ k.rules = v ∧
      k.pk.val = pk.val ∧ k.public = pub ∧ k.t0.val = t0.val ∧ bytes k.cookie.val = key (10 + me.val) ∧
      k.pair = d.pair.val[me.val]! ∧ (∀ i < 32, ((k.seeds.val[me.val]!).val[i]!).val = 0) ∧
      (k.pieces.val[me.val]!).val = [] ∧ ((∀ l < 4, k.lacks.val[l]! = false ∧ bytes (k.names.val[l]!).val = List.replicate 64 0) ∧
        ∀ j < 4, ∀ g < 4, j = me.val ∨ g = me.val ∨ g = j → setOf k j g = []) ∧ ∀ j : Party, j.val ≠ me.val →
        bytes (k.seeds.val[j.val]!).val = key j ∧ IsPiece (k.pieces.val[j.val]!).val (piece j) ∧
        let y := O.lasting (key me.val) (bytes kd.val) v.val j
        ∃ u, IsLasting u (keyTags (y.1, y.2, 0) (piece j)) ∧ ∀ g < 4, g ≠ me.val → g ≠ j.val → setOf k j g = u ⦄ := by
  have h4 := parties
  have nil {T : Type} (m : ℕ) (hm : m < 4) :
      ((Std.Array.make 4#usize [alloc.vec.Vec.new T, .new T, .new T, .new T]).val[m]!).val = [] := by
    interval_cases m <;> rfl
  unfold keys.Dealing.keys keys.no_key_tags keys.no_sets
  step with at_array as ⟨a, ea⟩
  step with at_array as ⟨c, ec⟩
  step as ⟨p, ep⟩
  step as ⟨pub', epub⟩
  step as ⟨t, et⟩
  simp only [hv, bind_tc_ok]
  step as ⟨s, es⟩
  have loop : ∀ x (y : Std.Array (Std.Array (alloc.vec.Vec RustTag) 4#usize) 4#usize),
      (∀ j < 4, ∀ g < 4, ((y.val[j]!).val[g]!).val = []) →
      keys.Dealing.keys_loop ⟨0#usize, params.PARTIES⟩ d.pieces d.seeds me kd x y ⦃ x' y' =>
      x'.val[me.val]! = x.val[me.val]! ∧ (∀ j < 4, ∀ g < 4, j = me.val ∨ g = me.val ∨ g = j → ((y'.val[j]!).val[g]!).val = []) ∧
      ∀ j : Party, j.val ≠ me.val → IsPiece (x'.val[j.val]!).val (piece j) ∧
        let z := O.lasting (key me.val) (bytes kd.val) v.val j
        ∃ u, IsLasting u (keyTags (z.1, z.2, 0) (piece j)) ∧
          ∀ g < 4, g ≠ me.val → g ≠ j.val → ((y'.val[j.val]!).val[g]!).val = u ⦄ := fun x y hy => by
    unfold keys.Dealing.keys_loop
    refine index_loop _ (fun n (w : Std.Array (alloc.vec.Vec U32) 4#usize ×
        Std.Array (Std.Array (alloc.vec.Vec RustTag) 4#usize) 4#usize) => w.1.val[me.val]! = x.val[me.val]! ∧
      (∀ j < 4, ∀ g < 4, j = me.val ∨ g = me.val ∨ g = j → ((w.2.val[j]!).val[g]!).val = []) ∧
      ∀ j : Party, j.val < n → j.val ≠ me.val → IsPiece (w.1.val[j.val]!).val (piece j) ∧
        let z := O.lasting (key me.val) (bytes kd.val) v.val j
        ∃ u, IsLasting u (keyTags (z.1, z.2, 0) (piece j)) ∧
          ∀ g < 4, g ≠ me.val → g ≠ j.val → ((w.2.val[j.val]!).val[g]!).val = u) _ _ _ _ (by simp)
      ⟨rfl, fun j hj g hg _ => hy j hj g hg, by simp⟩ ?_ ?_
    · rintro w it it' ⟨x', y'⟩ hw e ⟨h1, h2, hI⟩
      simp only [keys.Dealing.keys_loop.body, e, bind_tc_ok, hv]
      dsimp only at h1 h2 hI
      rw [h4] at hw
      refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, h1, h2, fun j hj ne => hI j (by scalar_tac) ne⟩
      have ne : w.val ≠ me.val := by scalar_tac
      step with at_array as ⟨u, eu⟩
      have cl : alloc.vec.CloneVec.clone core.clone.CloneU32 u = ok u := by
        obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := u.slice) (clone := core.clone.CloneU32.clone) fun _ _ => rfl)
        simp [alloc.vec.CloneVec.clone, e, ← h]
      simp only [cl, bind_tc_ok]
      step
      step as ⟨_, back, _, eb⟩
      step as ⟨x2, ex⟩
      step with at_array as ⟨k, ek⟩
      step with lasting_spec hO k kd v w hw as ⟨chi, masks, hc, hm⟩
      rw [ek, (h.keys _ hme).1] at hc hm
      step with at_array as ⟨u', eu'⟩
      step with key_tags_spec chi masks.deref u'.deref (κ := (_, _, 0)) hc (by simpa using hm)
        (by rw [deref_val, eu']; exact h.pieces ⟨_, hw⟩) as ⟨g, eg⟩
      refine spec_bind (vec_zeroize_spec _ masks) fun _ _ => ?_
      obtain ⟨g1, g2, n1, n2, n3, n4, -, -, both⟩ := givers_are hme hw ne
      step with givers_spec me w hme hw ne as ⟨r, rl, rh⟩
      have cl' : alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize core.clone.CloneU32) g = ok g := by
        obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := g.slice)
          (clone := (core.clone.CloneArray 9#usize core.clone.CloneU32).clone) fun a _ => by
            obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
            exact e)
        simp [alloc.vec.CloneVec.clone, e, ← h]
      obtain ⟨i1, e1, v1⟩ : ∃ i, Std.Array.index_usize r 0#usize = ok i ∧ i.val = lower me.val w.val :=
        ⟨_, get_eq r _ (by simp), rl⟩
      obtain ⟨i2, e2, v2⟩ : ∃ i, Std.Array.index_usize r 1#usize = ok i ∧ i.val = higher me.val w.val :=
        ⟨_, get_eq r _ (by simp), rh⟩
      have w4 : w.val < (4#usize).val := hw
      have l1 : i1.val < (4#usize).val := by rw [v1]; exact g1.trans g2
      have l2 : i2.val < (4#usize).val := by rw [v2]; exact g2
      have m1 : massert (i1 < 4#usize) = ok () := by simp [massert]; scalar_tac
      have m2 : massert (i2 < 4#usize) = ok () := by simp [massert]; scalar_tac
      simp only [cl', e1, e2, m1, m2, bind_tc_ok, get_eq _ w w4, mut_eq _ w w4, mut_eq _ i1 l1, mut_eq _ i2 l2,
        update_eq _ i1 l1, update_eq _ i2 l2, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have atx (m : ℕ) : x2.val[m]! = if m = w.val then u else x'.val[m]! := by
        simp_all only [Std.Array.set_val_eq, List.set_set, Std.Array.set_getElem_eq]
        exact set_at _ _ _ _ (by simpa using hw)
      simp only [arr_at _ w _ w4, if_true]
      refine ⟨by rw [atx, if_neg ne.symm, h1], fun j hj b hb c => ?_, fun j hj nj => ?_⟩
      · split_ifs with z
        · subst z
          simp only [arr_at _ i1 _ l1, arr_at _ i2 _ l2, v1, v2, if_neg (show b ≠ lower me.val w.val by omega),
            if_neg (show b ≠ higher me.val w.val by omega)]
          exact h2 _ hj b hb c
        · exact h2 j hj b hb c
      · rw [atx]
        split_ifs with c
        · obtain rfl : j = ⟨w.val, hw⟩ := Fin.ext c
          refine ⟨eu ▸ h.pieces ⟨_, hw⟩, g.val, eg, fun b hb b1 b2 => ?_⟩
          simp only [arr_at _ i1 _ l1, arr_at _ i2 _ l2, v1, v2]
          rcases both b hb b1 b2 with rfl | rfl
          · simp [g1.ne]
          · simp
        · exact hI j (by omega) nj
    · rintro it it' ⟨x', y'⟩ e ⟨h1, h2, hI⟩
      simp only [keys.Dealing.keys_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun j => hI j (by have := j.isLt; omega)⟩
  refine spec_bind (loop _ _ ?_) ?_
  · intro j hj g hg
    interval_cases j <;> exact nil g hg
  rintro ⟨x, y⟩ ⟨g1, g2, g3⟩
  refine (spec_ok _).2 ?_
  refine ⟨rfl, rfl, rfl, ep, epub, et ▸ rfl, by rw [ec, (h.keys _ hme).2], ea, fun i hi => ?_, g1 ▸ nil _ hme, fun l hl => ?_, g2, fun j hj =>
    ⟨by rw [es, arr_at _ _ _ hme, if_neg hj, (h.keys _ j.isLt).1], g3 j hj⟩⟩
  · rw [es, arr_at _ _ _ hme, if_pos rfl]
    interval_cases i <;> rfl
  · unfold link.UNNAMED
    interval_cases l <;> exact ⟨rfl, rfl⟩

end Refine.Stateless.Stored
