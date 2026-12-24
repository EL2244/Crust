import Refine.RangeKeys.Proof.Form
/-! # lot.rs: the layout of nonces and the test of openings -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem layout_ok (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) (deal : Bytes) (P : List ℕ) : (layout O g sh deal P).Ok g := by
  refine ⟨rfl, by simp [layout], ?_, sh.kept g, fun k hk => ?_, ?_⟩
  · exact (min_le_left _ _).trans (hs.2.1.trans hg.2.2.2.2.2.2.2)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    exact (sort_facts hg hs deal i).2.2.2.1
  · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
theorem place_bounds {y : Layout} (hy : y.Ok g) {v j : ℕ} (hv : v < y.nonces) (hj : j < y.width) :
    (v * y.width + j) % y.dealers.length < y.dealers.length ∧
      (v * y.width + j) / y.dealers.length < (y.kept[(v * y.width + j) % y.dealers.length]!).length := by
  obtain ⟨-, h2, -, m, h3, h4⟩ := hy
  have lt : v * y.width + j < y.dealers.length * m := by
    have := Nat.mul_le_mul_right y.width (Nat.succ_le_of_lt hv)
    rw [Nat.succ_mul] at this; omega
  have p : 0 < y.dealers.length := Nat.pos_of_ne_zero fun c => by simp [c] at lt
  have r := Nat.mod_lt (v * y.width + j) p
  refine ⟨r, ?_⟩
  rw [getElem!_pos y.kept _ (h2 ▸ r), h3 _ (List.getElem_mem _)]
  exact Nat.div_lt_of_lt_mul lt
/-- Each place of a nonce names a listed dealer and one of its listed lots. -/
theorem place_mem {y : Layout} (hy : y.Ok g) {v j : ℕ} (hv : v < y.nonces) (hj : j < y.width) :
    (y.place v j).1 ∈ y.dealers ∧ ∃ l ∈ y.kept, (y.place v j).2 ∈ l := by
  obtain ⟨a, b⟩ := place_bounds hy hv hj
  simp only [Layout.place]
  refine ⟨by rw [getElem!_pos y.dealers _ a]; exact List.getElem_mem _,
    y.kept[(v * y.width + j) % y.dealers.length]!, ?_, by rw [getElem!_pos (y.kept[_]!) _ b]; exact List.getElem_mem _⟩
  rw [getElem!_pos y.kept _ (hy.2.1 ▸ a)]; exact List.getElem_mem _

@[step] theorem layout_new_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (deal : A64) (P : Slice U8)
    (hP : P.val.length ≤ 256) :
    lot.Layout.new grp sh deal P ⦃ y => layoutOf y = layout O g (shapeOf sh) (bytes deal.val) (nats P.val) ⦄ := by
  unfold lot.Layout.new lot.Layout.new_loop
  have hG := U.group
  have big := usize_big
  obtain ⟨-, -, -, -, f42, -⟩ := sizes hG.ok hs
  have hf := hG.f
  apply spec_bind (push_loop _ (fun j (k : alloc.vec.Vec Usize) =>
    nats k.val = (sort O g (shapeOf sh) (bytes deal.val) (P.val[j]!).val).kept) P.len _ rfl ?_ ?_)
  · rintro kept ⟨l1, l2⟩
    step as ⟨n, hn⟩
    step as ⟨d, hd⟩
    step as ⟨w, hw⟩
    simp only [layoutOf, layout, hd, hn, hw, hf, nats_length, Slice.len_val, Layout.mk.injEq, true_and, and_true]
    have l1' : kept.val.length = P.val.length := by simpa using l1
    refine List.ext_getElem (by simp [l1']) fun j a b => ?_
    have hj : j < P.val.length := by simpa using b
    have := l2 j (by simpa using hj)
    rw [getElem!_pos kept.val _ (l1' ▸ hj), getElem!_pos P.val _ hj] at this
    simpa [nats] using this
  · intro j it it' k hj hn hl
    have hj' : j.val < P.val.length := by simpa using hj
    unfold lot.Layout.new_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨s, hs'⟩
    step as ⟨k', hk'⟩
    exact ⟨s.kept, k', by rw [getElem!_pos P.val _ hj', ← hu, ← hs'], hk', rfl⟩
  · intro it it' k hn
    unfold lot.Layout.new_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

@[step] theorem place_spec (hg : g.Ok) (y : lot.Layout) (hy : (layoutOf y).Ok g) (v j : Usize) (hv : v.val < y.nonces.val)
    (hj : j.val < y.width.val) : lot.Layout.place y v j ⦃ i a => (i.val, a.val) = (layoutOf y).place v.val j.val ⦄ := by
  obtain ⟨a, b⟩ := place_bounds hy hv hj
  obtain ⟨h1, h2, h3, -⟩ := hy
  have n128 : g.n ≤ 128 := hg.1.2.2.1
  have big := usize_big
  simp only [layoutOf, nats_length, List.length_map] at a b h1 h2 h3
  have hw : y.width.val ≤ 43 := by rw [h1, Group.f]; omega
  have : v.val * y.width.val ≤ 8192 * 43 := Nat.mul_le_mul (by omega) hw
  rw [getElem!_pos _ _ (by simpa [h2] using a), List.getElem_map, nats_length] at b
  unfold lot.Layout.place
  step*
  have e1 : i1.val = (v.val * y.width.val + j.val) % y.dealers.val.length := by rw [i1_post, x_post, i_post]; simp
  have e3 : i3.val = i1.val := by rw [i3_post, i1_post]
  have e4 : i4.val = (v.val * y.width.val + j.val) / y.dealers.val.length := by rw [i4_post, x_post, i_post]; simp
  simp only [Layout.place, layoutOf, nats_length, nats_get]
  rw [getElem!_pos y.dealers.val _ a, getElem!_pos (List.map _ _) _ (by simpa [h2] using a), List.getElem_map, nats_get,
    getElem!_pos (alloc.vec.Vec.val _) _ b]
  simp only [i2_post, i5_post, v1_post, e1, e3, e4]

@[step] theorem layout_open_spec [X : Ext] (U : Under X O grp g) (y : lot.Layout) (hy : (layoutOf y).Ok g) (sid : A64) (v : Usize)
    (ops : Slice U8) (sum : WordsK) (b : U32) (hb : b.val = g.b) (hv : v.val < y.nonces.val)
    (hl : 51 * (g.f + 1) ≤ ops.val.length) (hsum : Within (2 ^ g.b) 6 sum.val) :
    lot.Layout.open y sid v ops sum b ⦃ d w => Within (2 ^ g.b) 6 w.val ∧ (bytes d.val, modB g.b 6 w.val) =
      (layoutOf y).opened O (bytes sid.val) v.val (bytes ops.val) (modB g.b 6 sum.val) ⦄ := by
  unfold lot.Layout.open lot.Layout.open_loop
  have hX := U.runs
  have hg := U.group.ok
  have hw : y.width.val = g.f + 1 := hy.1
  have n128 : g.n ≤ 128 := hg.1.2.2.1
  have f42 : g.f ≤ 42 := by rw [Group.f]; omega
  have b1 : 1 ≤ b.val := hb ▸ hg.2.2.2.2.2.2.1.1
  have b2 : b.val ≤ 23 := hb ▸ hg.2.2.2.2.2.2.1.2.1
  have big := usize_big
  rw [← hb] at hsum ⊢
  let c j := commitNonce O b.val (bytes sid.val) ((layoutOf y).place v.val j).1 ((layoutOf y).place v.val j).2
    (cut (bytes ops.val) (51 * j) 51)
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × WordsK) => s.1.val.length = 64 * k ∧ Within (2 ^ b.val) 6 s.2.val ∧
    bytes s.1.val = (List.range k).flatMap (fun j => (c j).1) ∧
    modB b.val 6 s.2.val = modB b.val 6 sum.val - ∑ j ∈ Finset.range k, (c j).2) _ 0#usize y.width _ (by simp)
    ⟨rfl, hsum, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨ds, out⟩ hj hn ⟨l1, l2, l3, l4⟩
    dsimp only at l1 l2 l3 l4
    unfold lot.Layout.open_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step with place_spec hg y hy v j hv hj as ⟨i, a, e⟩
    step as ⟨c1, h1⟩
    step as ⟨c2, h2⟩
    step as ⟨op, hop⟩
    simp only [lift, bind_tc_ok]
    step as ⟨d, p, e', hp⟩
    step as ⟨ds', hds⟩
    apply spec_bind (turn_bits out p _ b b1 b2 hp (by rw [minus_val]; omega))
    rintro o ⟨o1, o2⟩
    have ec : (bytes d.val, modB b.val 6 p.val) = c j.val := by
      simp only [e', c, ← e, commitNonce, stem_cast, hop, h2, h1]
    refine (WP.spec_ok _).2 ⟨_, rfl, by simp [hds, l1]; omega, o1, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, ← l3, hds]; simp [← ec]
    · rw [o2, minus_val, rot_half, l4, Finset.sum_range_succ, ← ec]; abel
  · rintro it it' ⟨ds, out⟩ hn ⟨l1, l2, l3, l4⟩
    unfold lot.Layout.open_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, l2, Prod.ext l3 l4⟩

@[step] theorem open_key_spec [X : Ext] (hX : Runs X O) (sid : A64) (K : Slice U8) (lots : Slice Usize) (cms ops : Slice U8)
    (sum : WordsK) (hK : K.val.length ≤ 128) (hl : K.val.length ≤ lots.val.length) (hc : 64 * K.val.length ≤ cms.val.length)
    (hsum : Within q 6 sum.val) : lot.open_key sid K lots cms ops sum ⦃ r =>
      Gives id (fun t : WordsK => modQ 6 t.val) (fun t => Within q 6 t.val) r
        (openKey O (bytes sid.val) (nats K.val) (nats lots.val) (bytes cms.val) (bytes ops.val) (modQ 6 sum.val)) ⦄ := by
  unfold lot.open_key lot.open_key_loop
  have big := usize_big
  step as ⟨c0, h0⟩
  step as ⟨n, hn0⟩
  have en : n.val = 51 * K.val.length := by rw [hn0, h0]; simp
  split
  · have : ops.val.length ≠ 51 * K.val.length := by scalar_tac
    exact (WP.spec_ok _).2 (by simp [Gives, openKey, this])
  have ho : ops.val.length = 51 * K.val.length := by scalar_tac
  step as ⟨good, hgood⟩
  let c j := commitKey O (bytes sid.val) (nats K.val)[j]! (nats lots.val)[j]! (cut (bytes ops.val) (51 * j) 51)
  let I (k : ℕ) (s : WordsK × Bool) : Prop := Within q 6 s.1.val ∧
    modQ 6 s.1.val = modQ 6 sum.val - ∑ j ∈ Finset.range k, (c j).2 ∧
    (s.2 = true ↔ SeedsFit (bytes ops.val) ∧ ∀ j < k, cut (bytes cms.val) (64 * j) 64 = (c j).1)
  apply spec_bind (index_loop _ I (I K.val.length) 0#usize K.len (sum, good) (by simp) ⟨hsum, by simp, by simpa using hgood⟩ ?_ ?_)
  · rintro ⟨out, g1⟩ ⟨l1, l2, l3⟩
    dsimp only at l1 l2 l3
    show WP.spec (ite _ _ _) _
    split
    · rename_i h
      exact (WP.spec_ok _).2 ⟨by rw [openKey, if_neg (by simpa using ho), nats_length, if_pos (l3.1 h)]; exact congrArg _ l2.symm, l1⟩
    · rename_i h
      exact (WP.spec_ok _).2 (by rw [Gives, openKey, if_neg (by simpa using ho), nats_length, if_neg (fun e => h (l3.2 e))]; rfl)
  · rintro j it it' ⟨out, g1⟩ hj hn ⟨l1, l2, l3⟩
    have hj' : j.val < K.val.length := by simpa using hj
    dsimp only at l1 l2 l3
    unfold lot.open_key_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨c1, h1⟩
    step as ⟨c2, h2⟩
    step as ⟨op, hop⟩
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step as ⟨d, p, e, hp⟩
    step as ⟨c3, h3⟩
    step with digest_at_spec as ⟨t, ht⟩
    have ec : (bytes d.val, modQ 6 p.val) = c j.val := by
      simp only [e, c, commitKey, stem_cast, hop, h2, h1, nats_get, getElem!_pos K.val j.val hj',
        getElem!_pos lots.val j.val (by omega), hi, ha]
    have step2 : ∀ g2 : Bool, (g2 = true ↔ g1 = true ∧ t = true) →
        (do let out1 ← nilas.vector.add_rotated out p lot.MINUS
            ok (cont (it', out1, g2))) ⦃ (r : ControlFlow (Span × WordsK × Bool) (WordsK × Bool)) =>
          ∃ s', r = cont (it', s') ∧ I (j.val + 1) s' ⦄ := by
      intro g2 hg2
      apply spec_bind (turn_q out p _ l1 hp (by rw [minus_val]; omega))
      rintro o ⟨o1, o2⟩
      refine (WP.spec_ok _).2 ⟨_, rfl, o1, ?_, ?_⟩
      · rw [o2, minus_val, rot_half, l2, Finset.sum_range_succ, ← ec]; abel
      · rw [hg2, l3, ht, h3, Nat.forall_lt_succ_right, ← ec, and_assoc]
    split
    · simp only [bind_tc_ok]; exact step2 g1 (by simp [*])
    · simp only [bind_tc_ok]; exact step2 false (by simp [*])
  · rintro it it' ⟨out, g1⟩ hn hs
    unfold lot.open_key_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.RangeKeys
