import Refine.Frazil.Proof.List.Seeds.Pass
/-! # Each waiting position takes its values -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem slice_mid {α : Type} {L A M B : List α} {a n : ℕ} (e : L = A ++ (M ++ B)) (ha : A.length = a) (hn : M.length = n) :
    (L.drop a).take n = M := by
  subst e ha hn; simp
theorem own_pair {α : Type} (F : Spot → α) {all : List ℕ} {rank j : ℕ} (y slot : ℕ) (h : all[rank]? = some j) :
    (((kSpots all y slot).map F).drop (2 * rank)).take 2 = [F (seedAt y j, slot, 2 ^ j), F (seedAt y j + 2, slot, 2 ^ j)] := by
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine slice_mid (A := (kSpots (all.take rank) y slot).map F) (B := (kSpots (all.drop (rank + 1)) y slot).map F) ?_ ?_ rfl
  · unfold kSpots
    rw [flat_split _ all hr]
    simp only [List.map_append, List.map_cons, List.map_nil]
  · rw [List.length_map, kSpots_length, List.length_take, min_eq_left hr.le]

/-- What one pass has expanded for the positions T, whose kits w names. -/
structure Drawn (p : Profile) (S : ℕ) (σ : Source) (w : ℕ → Waiting) (T : List ℕ) (d : sources.Expanded) : Prop where
  k : elsK d.k.val = (T.flatMap fun i => kSpots (rising S) (w i).index (w i).kit.slot.val).map fun x => σ.pointK x.1 x.2.1 x.2.2
  ownK : elsK d.own_k.val = (T.flatMap fun i => kSpots (rising S) (w i).index (w i).kit.slot.val).map fun x => σ.ownK x.1 x.2.2
  six : RedSix d.p.val ∧ elsSix d.p.val =
    (T.flatMap fun i => pSpots ((rising S).take (late p + 1)) (w i).index (i = 0)).map fun x => σ.pointSix x.1 x.2.2
  ownSix : RedSix d.own_p.val ∧ elsSix d.own_p.val =
    (T.flatMap fun i => pSpots ((rising S).take (late p + 1)) (w i).index (i = 0)).map fun x => σ.ownSix x.1 x.2.2

variable [X : Ext]
theorem hand_spec (W : Words64) {j S σ w} (x : Pass) (p : Profile) (d : sources.Expanded) (rank : Usize) (out : Slice Seeds) (hp : Served p)
    (hS : Signs p j S) (hr : (rising S)[rank.val]? = some j) (hd : Drawn p S σ w (nats x.these.val) d)
    (hT : ∀ i ∈ nats x.these.val, i < out.val.length ∧ (w i).σ = σ) (hl : x.these.val.length ≤ 16) :
    Pass.hand x p d rank out ⦃ r => r.val.length = out.val.length ∧ ∀ i,
      if i ∈ nats x.these.val then ∃ y ∈ r.val[i]?, IsSeeds p j S (i = 0) y (w i) else r.val[i]? = out.val[i]? ⦄ := by
  have hu := umax W
  have hs := wide_sizes hp
  have hG := keepers_length hp hS
  set T := nats x.these.val with eT
  set G := (rising S).take (late p + 1) with eG
  have lT : T.length = x.these.val.length := nats_length _
  have hrank : rank.val < p.t.val := hS.1 ▸ (List.getElem?_eq_some_iff.1 hr).1
  let kS (i : ℕ) := kSpots (rising S) (w i).index (w i).kit.slot.val
  let pS (i : ℕ) := pSpots G (w i).index (i = 0)
  have lk (i) : (kS i).length = 2 * p.t.val := by rw [kSpots_length, hS.1]
  have lp (i) : (pS i).length = (late p + 1) * (1 + (decide (i = 0)).toNat) := by
    rw [pSpots_length, hG]; by_cases c : i = 0 <;> simp [c]
  unfold Pass.hand Pass.hand_loop
  refine index_loop _ (fun k (z : Slice Seeds × Usize) => z.2.val = ((T.take k).flatMap pS).length ∧ z.1.val.length = out.val.length ∧
    ∀ i, if i ∈ T.take k then ∃ y ∈ z.1.val[i]?, IsSeeds p j S (i = 0) y (w i) else z.1.val[i]? = out.val[i]?) _ _ _ _ (by simp)
    ⟨by simp, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨o, n⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < x.these.val.length := by simpa using hk
    have hk' : k.val < T.length := by omega
    have ek : T[k.val] = x.these.val[k.val].val := by simp [eT, nats]
    obtain ⟨hi, hσ⟩ := hT _ (List.getElem_mem hk')
    set i := x.these.val[k.val] with ei
    rw [ek] at hi hσ
    have ho : i.val < o.val.length := by omega
    obtain ⟨⟨a, back⟩, ea, rfl, rfl⟩ := spec_imp_exists (Slice.index_mut_usize_spec o i ho)
    have sk := flat_split kS T hk'
    have sp := flat_split pS T hk'
    rw [ek] at sk sp
    have lA : ((T.take k.val).flatMap kS).length = 2 * p.t.val * k.val := by rw [flat_length kS _ lk, List.length_take, min_eq_left hk'.le]
    have n1 := congrArg List.length hd.k
    have n2 := congrArg List.length hd.ownK
    have n3 := congrArg List.length hd.six.2
    have n4 := congrArg List.length hd.ownSix.2
    simp only [elsK, elsSix, List.length_map] at n1 n2 n3 n4
    erw [sk] at n1 n2
    erw [sp] at n3 n4
    simp only [List.length_append, lA, lk, lp, ← h1] at n1 n2 n3 n4
    have ef : (decide (i = 0#usize)) = decide (i.val = 0) := by simp [UScalar.eq_equiv]
    have e1 : 2 * p.t.val * (k.val + 1) = 2 * p.t.val * k.val + 2 * p.t.val := by ring
    have e2 : 2 * (p.t.val * k.val + rank.val) = 2 * p.t.val * k.val + 2 * rank.val := by ring
    simp only [Pass.hand_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.index_eq _ _ hk, ← ei, ea, ef]
    refine spec_bind (take_spec W _ p d rank k n _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      fun ⟨len, y⟩ ⟨t1, t2, t3, t4, t5⟩ => ?_
    have := d.p.property
    simp only [uncurry_apply_pair]
    step as ⟨n', hn'⟩
    have good : IsSeeds p j S (i.val = 0) y (w i.val) := by
      refine ⟨?_, ?_, ⟨fun a ha => hd.six.1 a (List.mem_of_mem_drop (List.mem_of_mem_take (t4 ▸ ha))), ?_⟩, fun c m => ?_⟩
      · rw [t2, elsK, List.map_take, List.map_drop, ← elsK, hd.k]
        erw [sk]
        rw [List.map_append, List.map_append, slice_mid rfl (by rw [List.length_map, lA]) (by rw [List.length_map, lk]), hσ]
        simp [kS, kSpots, List.map_flatMap]
      · rw [t3, elsK, List.map_take, List.map_drop, ← elsK, hd.ownK, e2, ← List.drop_drop]
        erw [sk]
        rw [List.map_append, List.drop_left' (by rw [List.length_map, lA]), List.map_append,
          List.drop_append_of_le_length (by rw [List.length_map, lk]; omega),
          List.take_append_of_le_length (by rw [List.length_drop, List.length_map, lk]; omega), own_pair _ _ _ hr, hσ]
      · rw [t4, elsSix, List.map_take, List.map_drop, ← elsSix, hd.six.2]
        erw [sp]
        rw [List.map_append, List.map_append, slice_mid rfl (by rw [List.length_map, h1]) (by rw [List.length_map, lp, t1]), hσ]
        simp only [pS, pSpots, ← eG]
        split <;> simp [Function.comp_def]
      · obtain ⟨hr1, hr2⟩ := List.getElem?_eq_some_iff.1 hr
        have le : rank.val ≤ late p := by
          obtain ⟨a, ha, e⟩ := List.mem_take_iff_getElem.1 m
          have := (List.Nodup.getElem_inj_iff (rising_nodup S)).1 (e.trans hr2.symm)
          omega
        obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 (t5 (by simpa using c) le)
        rw [← b2, hσ]
        refine isSix_at hd.ownSix.1 hd.ownSix.2 b1 ?_
        erw [sp]
        have gr : G[rank.val]? = some j := by rw [eG, List.getElem?_take_of_lt (by omega), hr]
        rw [List.getElem?_map, List.getElem?_append_right (by omega), List.getElem?_append_left (by rw [lp, ← h1]; simp [c]; omega), ← h1]
        simp only [pS, pSpots, if_pos c]
        rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, hG, List.getElem?_map,
          show n.val + late p + 1 + rank.val - n.val - (late p + 1) = rank.val by omega, gr]
        rfl
    refine ⟨_, rfl, ?_, by simpa using h2, fun a => ?_⟩
    · dsimp only
      rw [hn', List.take_succ_eq_append_getElem hk', List.flatMap_append, List.length_append, ← h1, ek, t1]
      simp [lp]
    · rw [List.take_succ_eq_append_getElem hk', ek]
      simp only [Slice.set_val_eq, List.mem_append, List.mem_singleton]
      by_cases c : a = i.val
      · subst c
        rw [if_pos (.inr rfl), List.getElem?_set_self ho]
        exact ⟨_, rfl, good⟩
      · simpa only [c, or_false, List.getElem?_set_ne (Ne.symm c)] using h3 a
  · rintro it it' ⟨o, n⟩ e ⟨-, h2, h3⟩
    simp only [Pass.hand_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2, by rwa [List.take_of_length_le (by simp [lT])] at h3⟩

theorem seeds_terms_spec {p j S first} (x : Seeds) (w : Waiting) (bit weight : seed_engine.k.K) (hp : Served p) (hS : Signs p j S)
    (h : IsSeeds p j S first x w) : Seeds.terms x bit weight p.t ⦃ r => elsK r.val = (rising S).map fun l =>
      (w.σ.pointK (seedAt w.index l + 2 * 0) w.kit.slot.val (2 ^ l) +
        elK bit * w.σ.pointK (seedAt w.index l + 2 * 1) w.kit.slot.val (2 ^ l)) * elK weight ⦄ := by
  have hs := wide_sizes hp
  have hu := @usize_big
  have hl : x.points.val.length = 2 * p.t.val := by
    have := congrArg List.length h.points
    rwa [elsK, List.length_map, flat_length _ 2 (fun _ => rfl), hS.1] at this
  let g (l : ℕ) : K := (w.σ.pointK (seedAt w.index l + 2 * 0) w.kit.slot.val (2 ^ l) +
    elK bit * w.σ.pointK (seedAt w.index l + 2 * 1) w.kit.slot.val (2 ^ l)) * elK weight
  unfold Seeds.terms Seeds.terms_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  refine index_loop _ (fun k (t : alloc.vec.Vec seed_engine.k.K) => t.val.length = p.t.val ∧ (elsK t.val).take k = ((rising S).take k).map g)
    _ _ _ _ (by simp) ⟨by simp [hv.1], by simp⟩ ?_ ?_
  · rintro k it it' t hk e ⟨h1, h2⟩
    have hk' : k.val < (rising S).length := hS.1 ▸ hk
    have sp := flat_split (fun l => [w.σ.pointK (seedAt w.index l) w.kit.slot.val (2 ^ l),
      w.σ.pointK (seedAt w.index l + 2) w.kit.slot.val (2 ^ l)]) (rising S) hk'
    have lA := flat_length (fun l => [w.σ.pointK (seedAt w.index l) w.kit.slot.val (2 ^ l),
      w.σ.pointK (seedAt w.index l + 2) w.kit.slot.val (2 ^ l)]) 2 (fun _ => rfl) ((rising S).take k.val)
    rw [List.length_take, min_eq_left hk'.le] at lA
    simp only [Seeds.terms_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ha' : a.val < x.points.val.length := by omega
    simp only [Shelf.index_eq' _ _ ha', bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hc' : c.val < x.points.val.length := by omega
    simp only [Shelf.index_eq' _ _ hc', bind_tc_ok]
    have p0 := elK_at (h.points.trans sp) ha' (y := w.σ.pointK (seedAt w.index (rising S)[k.val]) w.kit.slot.val (2 ^ (rising S)[k.val])) (by
      rw [List.getElem?_append_right (by omega), lA, show a.val - 2 * k.val = 0 by omega]; rfl)
    have p1 := elK_at (h.points.trans sp) hc' (y := w.σ.pointK (seedAt w.index (rising S)[k.val] + 2) w.kit.slot.val (2 ^ (rising S)[k.val])) (by
      rw [List.getElem?_append_right (by omega), lA, show c.val - 2 * k.val = 1 by omega]; rfl)
    step as ⟨k2, e2⟩
    step as ⟨k3, e3⟩
    step as ⟨k4, e4⟩
    have ht : k.val < t.val.length := by omega
    simp only [Shelf.index_mut_eq' _ _ ht, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by simpa using h1, ?_⟩
    rw [List.take_succ_eq_append_getElem hk', List.map_append, ← h2, List.take_succ_eq_append_getElem (by simpa [elsK] using ht)]
    simp [elsK, List.take_set_of_le, g, e4, e3, e2, p0, p1]
  · rintro it it' t e ⟨h1, h2⟩
    simp only [Seeds.terms_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [elsK, h1]), List.take_of_length_le (by rw [hS.1])] at h2

end Refine.Frazil.Proof.Lists
