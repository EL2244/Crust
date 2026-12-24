import Refine.Pingo.Proof.Locks.BitPointsBatch
/-! # Points of the sums of bits -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

/-- The two halves over all batches and lanes give the weighed sum over the sets. -/
theorem halves_join (s y st n A) (bs : List seeds.Batch) (c : ℕ) (hc : c / 13 < A) :
    ∑ l ∈ range 4, ((bs.map fun b => gain (· % 2 ^ 32) s y st n A b c l).sum + 2 ^ 32 * (bs.map fun b => gain (· / 2 ^ 32) s y st n A b c l).sum) =
      across bs fun i => toward s (y[c / 13]!).val i * bitAt st n c i := by
  induction bs with
  | nil => simp [across]
  | cons b bs ih =>
    simp only [across, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have := Int.emod_add_mul_ediv (lack s y b (c / 13) l) (2 ^ 32)
    simp only [gain, if_pos hc]
    rw [← mul_assoc, ← lack]
    linear_combination (bitAt st n c (idx b l)) * this

theorem out_spec (s : seeds.Seeds) (hs : Canon s.unscale) (v u : alloc.vec.Vec Lanes) (A : Usize) (hv : v.val.length = 13 * A.val)
    (hu : u.val.length = 13 * A.val) (lo hi' : ℕ → ℕ → ℤ)
    (h1 : ∀ c : ℕ, ∀ l < 4, word4 v.val[c]! l % 2 ^ 64 = lo c l % 2 ^ 64 ∧ 0 ≤ lo c l ∧ lo c l ≤ 2 ^ 48)
    (h2 : ∀ c : ℕ, ∀ l < 4, word4 u.val[c]! l % 2 ^ 64 = hi' c l % 2 ^ 64 ∧ |hi' c l| ≤ 2 ^ 48)
    (o : alloc.vec.Vec (Std.Array field.Fe 13#usize)) (ho : o.val.length = A.val) :
    seeds.Seeds.bit_points_loop1 ⟨0#usize, A⟩ s v u o ⦃ r => r.val.length = A.val ∧ ∀ a < A.val, ∀ i < 13,
      Is (r.val[a]!).val[i]! ((∑ l ∈ range 4, (lo (13 * a + i) l + 2 ^ 32 * hi' (13 * a + i) l) : ℤ) * fe s.unscale) ⦄ := by
  unfold seeds.Seeds.bit_points_loop1
  generalize hG : (fun c : ℕ => ((∑ l ∈ range 4, (lo c l + 2 ^ 32 * hi' c l) : ℤ) : F) * fe s.unscale) = G
  have hG' : ∀ c, ((∑ l ∈ range 4, (lo c l + 2 ^ 32 * hi' c l) : ℤ) : F) * fe s.unscale = G c := fun c => congrFun hG c
  simp only [hG']
  have e := score_bits
  refine index_loop _ (fun k (y : seeds.Seeds × alloc.vec.Vec (Std.Array field.Fe 13#usize)) => y.1 = s ∧ y.2.val.length = A.val ∧
    ∀ a < k, ∀ i < 13, Is (y.2.val[a]!).val[i]! (G (13 * a + i))) _ _ _ _ (by simp) ⟨rfl, ho, by simp⟩ ?_ ?_
  · rintro a it it' ⟨s', x⟩ ha hn ⟨rfl, l1, g⟩
    simp only [seeds.Seeds.bit_points_loop1.body, hn, bind_tc_ok] at *
    have inner : seeds.Seeds.bit_points_loop1_loop0 ⟨0#usize, params.SCORE_BITS⟩ s' v u x a ⦃ s'' r => s'' = s' ∧ r.val.length = A.val ∧
        ∀ b < a.val + 1, ∀ i < 13, Is (r.val[b]!).val[i]! (G (13 * b + i)) ⦄ := by
      unfold seeds.Seeds.bit_points_loop1_loop0
      refine index_loop _ (fun k (y : alloc.vec.Vec (Std.Array field.Fe 13#usize)) => y.val.length = A.val ∧
        ∀ b, ∀ i < 13, b < a.val ∨ (b = a.val ∧ i < k) → Is (y.val[b]!).val[i]! (G (13 * b + i))) _ _ _ _ (by simp)
        ⟨l1, fun b i hi c => g b (by simpa using c) i hi⟩ ?_ ?_
      · rintro i jt jt' y hi hm ⟨l2, g2⟩
        have hi : i.val < 13 := by omega
        simp only [seeds.Seeds.bit_points_loop1_loop0.body, hm, bind_tc_ok]
        step with four_cells v u a i hi (by omega) (by omega) _ _ (h1 _) (h2 _) as ⟨t, ht⟩
        step as ⟨p, hp⟩
        step as ⟨q, hq⟩
        step as ⟨a1, back, ha1, hback⟩
        step as ⟨a2, ha2⟩
        refine ⟨_, rfl, by simp [hback, l2], fun b j hj c => ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega)]
        split
        · rename_i d
          rw [ha2, Array.set_val_eq, set_get _ _ _ _ (by simpa using hi)]
          split
          · rename_i d'
            rw [d, d', ← hG', ← ht, ← hp.2]; exact hq
          · rw [ha1, ← bang _ _ (by omega), ← d]; exact g2 b j hj (by omega)
        · exact g2 b j hj (by omega)
      · rintro jt jt' y hm ⟨l2, g2⟩
        simp only [seeds.Seeds.bit_points_loop1_loop0.body, hm, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, l2, fun b hb i hi => g2 b i hi (by omega)⟩
    step with inner as ⟨s2, r, k1, k2, k3⟩
    exact ⟨_, rfl, k1, k2, k3⟩
  · rintro it it' ⟨s', x⟩ hn ⟨-, l1, g⟩
    simp only [seeds.Seeds.bit_points_loop1.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, g⟩

theorem all_batches (hx : Laws) (hw : Words64) (s : seeds.Seeds) (hs : Wf s) (y : Slice Usize) (hy : ∀ p ∈ y.val, p.val < 32) (hl : y.length ≤ 17)
    (k : Usize) (hk : k.val < 2 ^ 16) (bs : alloc.vec.Vec seeds.Batch) (fb : ∀ b ∈ bs.val, Fine s b) (r : seeds.Room) {l x c} (h1 : Starts r.start l x)
    (h2 : r.words.length = 17 * c + 1) (hn : y.length * (k.val + 1) ≤ 4 * (17 * c)) (v u : alloc.vec.Vec Lanes) (hv : v.val.length = 13 * y.length)
    (hu : u.val.length = 13 * y.length) : seeds.Seeds.bit_points_loop0 ⟨0#usize, bs.len⟩ s y k bs y.len r v u ⦃ v' u' =>
      Adds v.val v'.val (fun c i => (bs.val.map fun b => gain (· % 2 ^ 32) s y.val (fun i => bitsOf (flowOf s l x i)) (k.val * y.length) y.length b c i).sum) ∧
      Adds u.val u'.val (fun c i => (bs.val.map fun b => gain (· / 2 ^ 32) s y.val (fun i => bitsOf (flowOf s l x i)) (k.val * y.length) y.length b c i).sum) ⦄ := by
  unfold seeds.Seeds.bit_points_loop0
  generalize hst : (fun i => bitsOf (flowOf s l x i)) = st
  refine index_loop _ (fun n (z : seeds.Room × alloc.vec.Vec Lanes × alloc.vec.Vec Lanes) => Starts z.1.start l x ∧ z.1.words.length = 17 * c + 1 ∧
    Adds v.val z.2.1.val (fun c i => ((bs.val.take n).map fun b => gain (· % 2 ^ 32) s y.val st (k.val * y.length) y.length b c i).sum) ∧
    Adds u.val z.2.2.val (fun c i => ((bs.val.take n).map fun b => gain (· / 2 ^ 32) s y.val st (k.val * y.length) y.length b c i).sum))
    _ _ _ _ (by simp) ⟨h1, h2, Adds.refl _ (by simp), Adds.refl _ (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨q, a, b⟩ hi hm ⟨g1, g2, g3, g4⟩
    have hi : i.val < bs.val.length := by simpa using hi
    simp only [seeds.Seeds.bit_points_loop0.body, hm, bind_tc_ok] at *
    step as ⟨z, hz⟩
    have fz : Fine s z := fb z (hz ▸ List.getElem_mem hi)
    step with read_spec hx s hs z fz q g1 g2 as ⟨q1, m1, m2, m3⟩
    have len : q1.words.val.length = 17 * c + 1 := m2.trans g2
    step with batch_spec hw s y hy hl k hk bs i hi (hz ▸ fz) q1 (st := st) (c := 17 * c) (by rw [← hz, ← hst]; exact m3) (by omega) hn a b
      (g3.1.trans hv) (g4.1.trans hu) as ⟨q2, a', b', n1, n2, n3⟩
    subst n1
    refine ⟨_, rfl, m1 ▸ g1, len, g3.trans n2 fun c i _ => ?_, g4.trans n3 fun c i _ => ?_⟩ <;>
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append] <;> simp
  · rintro it it' ⟨q, a, b⟩ hm ⟨-, -, g3, g4⟩
    simp only [seeds.Seeds.bit_points_loop0.body, hm, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at g3 g4
    exact (spec_ok _).2 ⟨_, rfl, g3, g4⟩

end Sd
namespace Sd
open Finset
theorem bit_named : Named seeds.BIT "pingo/bit" := by
  unfold seeds.BIT; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem clone_row : (core.clone.CloneArray 13#usize field.Fe.Insts.CoreCloneClone).clone (Array.repeat 13#usize field.Fe.ZERO) =
    ok (Array.repeat 13#usize field.Fe.ZERO) := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec field.Fe.Insts.CoreCloneClone
    (Array.repeat 13#usize field.Fe.ZERO) fun _ _ => rfl)
  exact e
theorem zero_cell : ∀ (m c l : ℕ), l < 4 → word4 (List.replicate m (Array.repeat 4#usize 0#u64))[c]! l = 0 := fun m c l hl => by
  by_cases d : c < m
  · rw [bang _ _ (by simpa using d), List.getElem_replicate, word4, rep_four _ _ hl]; rfl
  · rw [getElem!_neg _ _ (by simpa using d)]
    interval_cases l <;> rfl
theorem cell_point {T f} {π : Places T F} {s j} {g : Sets T f → ℕ} {σ ls} (hs : Listed π s j g σ ls) {bs} (hb : Batched s (fun i => setOf s i &&& 0 = 0) bs)
    (x : Bytes) (p : Fin T) (n a : ℕ) (i : Fin 13) :
    ((across bs fun m => toward s p.val m * bitAt (fun i => bitsOf (flowOf s "pingo/bit" x i)) n (13 * a + i.val) m : ℤ) : F) * fe s.unscale =
      π.point (without p fun U => ((bitsOf (seeded "pingo/bit" (σ U) (g U) x) (16 * (n + a) + i)).toNat : F)) j := by
  have d1 : (13 * a + i.val) / 13 = a := by omega
  have d2 : (13 * a + i.val) % 13 = i := by omega
  have e := hs.point (p := fun n => ¬ (setOf s n).testBit p.val) (q := fun U => p ∈ U.1)
    (fun n hn => by rw [hs.set n hn, testBit_word]) "pingo/bit" x fun u => ((bitsOf u (16 * (n + a) + i)).toNat : ℕ)
  rw [hb.2]
  refine Eq.trans (congrArg (fun z : ℤ => (z : F) * fe s.unscale) ?_) (e.trans ?_)
  · rw [sum_filter, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [toward, bitAt, d1, d2]
    by_cases c : (setOf s n).testBit p.val <;> simp [c]
  · congr 1; funext U; rw [without]; split <;> simp
end Sd
open Sd Finset

theorem bit_points_spec (hx : Laws) (hw : Words64) {T f} {π : Places T F} {s j} {g : Sets T f → ℕ} {σ} (h : IsSeeds π s j g σ)
    (x : Slice U8) (hi : x.length ≤ 95) (y : Slice Usize) (actives : List (Fin T)) (k : Usize) (hy : nats y.val = actives.map (·.val))
    (_ : 0 < actives.length) (hl : actives.length ≤ 17) (hk : k.val < 2 ^ 16) :
    seeds.Seeds.bit_points s x y k ⦃ r => List.Forall₂ (fun a b => Holds a.val b) r.val (actives.mapIdx fun a i =>
      List.ofFn fun l : Fin 13 => π.point (without i fun U =>
        ((bitsOf (seeded "pingo/bit" (σ U) (g U) (bytes x.val)) (16 * (k.val * actives.length + a) + l)).toNat : F)) j) ⦄ := by
  obtain ⟨wf, ls, hs⟩ := h.listed
  have hT : T ≤ 17 := h.2.2.2.2.1
  have mx := hw.max
  have e13 := score_bits
  have len : y.val.length = actives.length := by simpa using congrArg List.length hy
  have ey : y.len.val = y.val.length := by simp
  have get : ∀ a (ha : a < actives.length), (y.val[a]!).val = actives[a].val := fun a ha => map_get hy a ha
  have small : ∀ p ∈ y.val, p.val < 32 := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
    rw [← bang, get a (by omega)]; omega
  unfold seeds.Seeds.bit_points seeds.Room.bits
  step with batches_spec s wf as ⟨bs, hbs⟩
  step as ⟨i, hi1⟩
  have : y.len.val * i.val ≤ 17 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  step as ⟨w, hw1⟩
  step with room_new_spec hw bit_named x hi w (by omega) as ⟨r, r1, r2⟩
  step as ⟨c, hc⟩
  step with alloc.vec.from_elem_spec _ _ c (clone_lanes _) as ⟨v, v1, v2⟩
  step as ⟨c', hc'⟩
  step with alloc.vec.from_elem_spec _ _ c' (clone_lanes _) as ⟨u, u1, u2⟩
  step with all_batches hx hw s wf y small (by show y.val.length ≤ _; omega) k hk bs hbs.1 r r1 r2
    (by show y.val.length * _ ≤ _; rw [← hi1, ← ey, ← hn]; omega) v u (by show _ = 13 * y.val.length; scalar_tac)
    (by show _ = 13 * y.val.length; scalar_tac) as ⟨v', u', a1, a2⟩
  step with alloc.vec.from_elem_spec _ _ y.len clone_row as ⟨o, o1, o2⟩
  have cnt := hbs.count_le wf bs.val.length
  rw [List.take_length] at cnt
  have bound (half : ℤ → ℤ) (h0 : half 0 = 0) (hh : ∀ w, |w| ≤ 2 ^ 63 → |half w| ≤ 2 ^ 32) (st n A c l) (hl : l < 4) :
      |(bs.val.map fun b => gain half s y.val st n A b c l).sum| ≤ 2 ^ 48 :=
    (lane_bound hbs.1 _ _ (by norm_num) l hl fun b hb => gain_bound (hbs.1 b hb) hl half h0 hh).trans (by omega)
  generalize hst : (fun i => bitsOf (flowOf s "pingo/bit" (bytes x.val) i)) = st at a1 a2
  generalize hlo : (fun c i => (bs.val.map fun b => gain (· % 2 ^ 32) s y.val st (k.val * y.length) y.length b c i).sum) = lo at a1
  generalize hhi : (fun c i => (bs.val.map fun b => gain (· / 2 ^ 32) s y.val st (k.val * y.length) y.length b c i).sum) = hi' at a2
  have h1 : ∀ c : ℕ, ∀ l < 4, word4 v'.val[c]! l % 2 ^ 64 = lo c l % 2 ^ 64 ∧ 0 ≤ lo c l ∧ lo c l ≤ 2 ^ 48 := fun c l hl => by
    refine ⟨by rw [a1.2 c l hl, v1, zero_cell _ _ _ hl, zero_add], ?_, ?_⟩ <;> rw [← hlo]
    · refine List.sum_nonneg fun z hz => ?_
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
      unfold gain
      split
      · exact mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ (by norm_num))
      · exact le_rfl
    · exact (le_abs_self _).trans (bound (· % 2 ^ 32) (by simp) (fun w _ => by rw [abs_le]; omega) _ _ _ c l hl)
  have h2 : ∀ c : ℕ, ∀ l < 4, word4 u'.val[c]! l % 2 ^ 64 = hi' c l % 2 ^ 64 ∧ |hi' c l| ≤ 2 ^ 48 := fun c l hl => by
    refine ⟨by rw [a2.2 c l hl, u1, zero_cell _ _ _ hl, zero_add], ?_⟩
    rw [← hhi]
    exact bound (· / 2 ^ 32) (by simp) (fun w hw => by rw [abs_le] at hw ⊢; omega) _ _ _ c l hl
  refine spec_mono (out_spec s wf.unscale v' u' y.len (by rw [a1.1]; scalar_tac) (by rw [a2.1]; scalar_tac) lo hi' h1 h2 o
    (by scalar_tac)) fun r hr => ?_
  obtain ⟨k1, k2⟩ := hr
  subst hlo hhi hst
  rw [ey, len] at k1 k2
  refine List.forall₂_of_length_eq_of_get (by simpa using k1) fun a ha ha' => ?_
  have ha2 : a < actives.length := by omega
  have pt : ∀ i : Fin 13, Is (r.val[a]).val[i.val]! (π.point (without actives[a] fun U =>
      ((bitsOf (seeded "pingo/bit" (σ U) (g U) (bytes x.val)) (16 * (k.val * actives.length + a) + i)).toNat : F)) j) := fun i => by
    have := k2 a ha2 i i.2
    rw [bang _ _ ha, halves_join _ _ _ _ _ _ _ (by show _ < y.val.length; omega), show (13 * a + i.val) / 13 = a by omega, get a ha2,
      cell_point hs hbs, show y.length = actives.length from len] at this
    exact this
  simp only [List.get_eq_getElem, List.getElem_mapIdx]
  refine ⟨fun w hw => ?_, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := (pt ⟨i, by simpa using hi⟩).1
    rwa [bang _ _ hi] at this
  · have hi : i < 13 := by simpa using h2
    have := (pt ⟨i, hi⟩).2
    rw [bang _ _ (by simpa using hi)] at this
    rw [List.getElem_map, List.getElem_ofFn]; exact this

end Refine.Pingo
