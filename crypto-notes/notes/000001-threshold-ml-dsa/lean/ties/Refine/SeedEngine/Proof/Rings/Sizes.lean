import Refine.SeedEngine.Proof.Rings.BundleClaims
import Refine.SeedEngine.Proof.Plan.Calls
import Refine.SeedEngine.Proof.Fq.Base
/-! # The list of bundles modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Classical
variable {P : Plan} {r : ℕ}

theorem lanesZ_append (n s : ℕ) (l : List ℕ) (p : ℕ) : lanesZ P n s (l ++ [p]) = lanesZ P n s l +
    if bitsIn (step P p).ring = n ∧ (step P p).packed.map (·.val) = some s then (step P p).count.val else 0 := by
  simp only [lanesZ, packedZ, List.filter_append, List.map_append, List.sum_append, List.filter_singleton]
  split <;> rename_i c
  · rw [decide_eq_true c]; simp
  · rw [decide_eq_false c]; simp
theorem lanesZ_mono (n s : ℕ) {l l' : List ℕ} (h : l.Sublist l') : lanesZ P n s l ≤ lanesZ P n s l' :=
  ((h.filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem lanesZ_lt (h : RoundOk P r) (n s : ℕ) {l : List ℕ} (hl : l.Sublist (places P r)) : lanesZ P n s l < cap :=
  lt_of_le_of_lt (((List.filter_sublist.trans hl).map _).sum_le_sum fun _ _ => Nat.zero_le _) h.size.2
theorem mostZ_lt (h : RoundOk P r) (n : ℕ) : mostZ P r n < cap :=
  (Finset.sup_lt_iff (by rw [cap_eq]; exact Nat.succ_pos _)).2 fun s _ => lanesZ_lt h n s (.refl _)
theorem dim_bounds (h : RoundOk P r) : 2 ≤ degreeOf P.terms ∧ degreeOf P.terms ≤ 8 :=
  ⟨(degree_of h.terms).1.bounds.1, (degree_of h.terms).1.bounds.2.1⟩
theorem ceil_bounds {a m : ℕ} (ha : 0 < a) (hm : 0 < m) : 0 < (a + m - 1) / m ∧ (a + m - 1) / m ≤ a ∧ a ≤ m * ((a + m - 1) / m) ∧
    m * ((a + m - 1) / m) < a + m := by
  have e := Nat.div_add_mod (a + m - 1) m
  have l := Nat.mod_lt (a + m - 1) hm
  refine ⟨Nat.div_pos (by omega) hm, Nat.div_le_of_le_mul ?_, by omega, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have := Nat.le_mul_of_pos_left b hm
  rw [Nat.mul_succ]; omega
theorem bundle_shape (h : RoundOk P r) {b : ℕ × ℕ} (hb : b ∈ ringBundles P r) : 1 ≤ b.1 ∧ b.1 ≤ 41 ∧ 0 < b.2 ∧ b.2 < cap ∧
    mostZ P r b.1 ≤ degreeOf P.terms * b.2 ∧ degreeOf P.terms * b.2 < cap + 8 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hn
  have h1 := List.mem_range'_1.1 (List.mem_reverse.1 h1)
  have := ceil_bounds (of_decide_eq_true h2) (m := degreeOf P.terms) (by have := dim_bounds h; omega)
  have := mostZ_lt h n
  have := dim_bounds h
  dsimp only
  omega
/-- What each bundle meets. -/
theorem bundle_facts (h : RoundOk P r) {b : ℕ × ℕ} (hb : b ∈ ringBundles P r) : 1 ≤ b.1 ∧ b.1 ≤ 41 ∧ 0 < b.2 ∧ b.2 < cap ∧
    ∀ s < P.terms.slots.val, lanesZ P b.1 s (places P r) ≤ degreeOf P.terms * b.2 :=
  let ⟨h1, h2, h3, h4, h5, _⟩ := bundle_shape h hb
  ⟨h1, h2, h3, h4, fun s hs => (Finset.le_sup (f := fun s => lanesZ P b.1 s (places P r)) (mem_range.2 hs)).trans h5⟩
theorem bundles_length : (ringBundles P r).length ≤ 41 := by
  rw [ringBundles, List.length_map]
  exact (List.length_filter_le ..).trans (by simp)
theorem bundles_nodup : ((ringBundles P r).map (·.1)).Nodup := by
  rw [ringBundles, List.map_map]
  exact (List.map_id _).symm ▸ (List.nodup_reverse.2 (List.nodup_range' ..)).filter _
theorem bundle_bytes (h : RoundOk P r) {b : ℕ × ℕ} (hb : b ∈ ringBundles P r) : (degreeOf P.terms * b.2 * b.1 + 7) / 8 ≤ 2 ^ 38 := by
  obtain ⟨-, h2, -, -, -, h6⟩ := bundle_shape h hb
  have := Nat.mul_le_mul h6.le h2
  rw [cap_eq] at this
  omega
theorem ringLen_lt (h : RoundOk P r) (k : ℕ) : ringLen (degreeOf P.terms) ((ringBundles P r).take k) < 2 ^ 44 := by
  have := List.sum_le_card_nsmul (((ringBundles P r).take k).map fun b => (degreeOf P.terms * b.2 * b.1 + 7) / 8) (2 ^ 38) fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact bundle_bytes h (List.mem_of_mem_take hb)
  have l := bundles_length (P := P) (r := r)
  rw [List.length_map, List.length_take, smul_eq_mul] at this
  unfold ringLen
  omega
theorem ringLen_succ (m : ℕ) {l : List (ℕ × ℕ)} {k : ℕ} (hk : k < l.length) :
    ringLen m (l.take (k + 1)) = ringLen m (l.take k) + (m * l[k].2 * l[k].1 + 7) / 8 := by
  rw [List.take_succ_eq_append_getElem hk, ringLen, List.map_append, List.sum_append]
  simp [ringLen]
theorem ringLen_mono (m : ℕ) (l : List (ℕ × ℕ)) (k : ℕ) : ringLen m (l.take k) ≤ ringLen m l :=
  ((List.take_sublist k l).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- Place number i of round r, as the loops over a round read it. -/
theorem place_ok {β : Type} {r : Usize} (h : RoundOk P r.val) (i : Usize) (hi : i.val < (places P r.val).length)
    {f : Usize → Result β} {post : β → Prop}
    (hf : ∀ p : Usize, p.val = (places P r.val)[i.val] → p.val ∈ places P r.val → f p ⦃ post ⦄) :
    (do let a ← r - 1#usize; let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) P.rounds a
        let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i; f p) ⦃ post ⦄ := by
  obtain ⟨h1, h2⟩ := h.round
  step as ⟨a, ha⟩
  step with places_at a ha h1 h2 as ⟨v, hv⟩
  have hl : i.val < v.val.length := by rwa [← hv, nats_length] at hi
  step as ⟨p, hp⟩
  have e : p.val = (places P r.val)[i.val] := by simp [← hv, hp, nats]
  exact hf p e (e ▸ List.getElem_mem hi)
theorem set_get {T : Type} [Inhabited T] (l : List T) {s : ℕ} (h : s < l.length) (a : T) (t : ℕ) : (l.set s a)[t]! = if t = s then a else l[t]! := by
  split
  · subst t; simp [h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem cell_mut_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun y => by simp [h2]⟩
theorem bitsIn_other {ring : Ring} (h : ¬ ∃ n, ring = .Z n) : bitsIn ring = 0 := by
  cases ring <;> first | rfl | exact absurd ⟨_, rfl⟩ h

/-- The table of lanes, by bits and slots. -/
def Counted (P : Plan) (l : List ℕ) (v : List (alloc.vec.Vec Usize)) : Prop := v.length = 42 ∧ ∀ n < 42,
  (v[n]!).val.length = P.terms.slots.val ∧ ∀ s < P.terms.slots.val, ((v[n]!).val[s]!).val = if n = 0 then 0 else lanesZ P n s l
theorem Counted.same {l : List ℕ} {v} {p : ℕ} (h : Counted P l v) (c : bitsIn (step P p).ring = 0 ∨ (step P p).packed = none) :
    Counted P (l ++ [p]) v := ⟨h.1, fun n hn => ⟨(h.2 n hn).1, fun s hs => by
  rw [(h.2 n hn).2 s hs]
  refine if_ctx_congr Iff.rfl (fun _ => rfl) fun n0 => ?_
  rw [lanesZ_append, if_neg, add_zero]
  rintro ⟨a, b⟩
  rcases c with c | c
  · omega
  · simp [c] at b⟩⟩

theorem counts_spec (W : Words64) (r len : Usize) (h : RoundOk P r.val) (a : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hl : len.val = (places P r.val).length) (ha : Counted P [] a.val) :
    Plan.ring_bundles_loop0 ⟨0#usize, len⟩ P.steps P.rounds r a ⦃ x => Counted P (places P r.val) x.val ⦄ := by
  have M := umax W
  unfold Plan.ring_bundles_loop0
  refine list_loop (places P r.val) _ (fun l (x : alloc.vec.Vec (alloc.vec.Vec Usize)) => Counted P l x.val) _ _ _ hl ha ?_ ?_
  · rintro i it it' v hi e hv sub
    simp only [Plan.ring_bundles_loop0.body, e, bind_tc_ok]
    refine place_ok h i hi fun p e1 hp => spec_bind (step_at p (h.steps _ hp).1) ?_
    rintro _ rfl
    rw [← e1] at sub ⊢
    obtain ⟨-, slot, bits⟩ := h.steps _ hp
    split
    · rename_i k
      exact (spec_ok _).2 ⟨_, rfl, hv.same (.inr k)⟩
    rename_i s k
    by_cases z : ∃ n, (step P p.val).ring = .Z n
    · obtain ⟨n, hn⟩ := z
      obtain ⟨n1, n41⟩ := bits n hn
      have sl := slot s k
      obtain ⟨l1, old⟩ := hv.2 n.val (by omega)
      have old := old s.val sl
      have lt := lanesZ_lt h n.val s.val sub
      have bn : bitsIn (step P p.val).ring = n.val := by rw [hn]; rfl
      rw [lanesZ_append, if_pos ⟨bn, by rw [k]; rfl⟩, cap_eq] at lt
      rw [if_neg (by omega)] at old
      simp only [hn, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (cell_mut_spec v n (by rw [hv.1]; omega)) ?_
      rintro ⟨u, back⟩ ⟨rfl, hb⟩
      refine spec_bind (cell_mut_spec _ s (by rw [l1]; exact sl)) ?_
      rintro ⟨x, back'⟩ ⟨rfl, hb'⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by rw [hb, List.length_set, hv.1], fun t ht => ?_⟩
      rw [hb, set_get _ (by rw [hv.1]; omega)]
      split
      · subst t
        refine ⟨by rw [hb', List.length_set, l1], fun c hc => ?_⟩
        rw [hb', set_get _ (by rw [l1]; exact sl), if_neg (show n.val ≠ 0 by omega), lanesZ_append, k, bn]
        split
        · subst c; rw [hy, old]; simp
        · rename_i ne
          rw [(hv.2 n.val ht).2 c hc, if_neg (show n.val ≠ 0 by omega)]; simp [Ne.symm ne]
      · rename_i ne
        refine ⟨(hv.2 t ht).1, fun c hc => ?_⟩
        rw [(hv.2 t ht).2 c hc, lanesZ_append, bn, if_neg (show ¬ (n.val = t ∧ _) from fun u => ne u.1.symm), add_zero]
    · have same := hv.same (p := p.val) (.inl (bitsIn_other z))
      cases hr : (step P p.val).ring <;> first | exact (z ⟨_, hr⟩).elim | exact (spec_ok _).2 ⟨_, rfl, same⟩
  · rintro it it' v e hv
    simp only [Plan.ring_bundles_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem mostZ_spec {v : alloc.vec.Vec (alloc.vec.Vec Usize)} (hv : Counted P (places P r) v.val) (i : Usize) (hi : i.val < 42) :
    Plan.ring_bundles_loop1_loop0 ⟨0#usize, P.terms.slots⟩ v i 0#usize ⦃ x => x.val = if i.val = 41 then 0 else mostZ P r (41 - i.val) ⦄ := by
  unfold Plan.ring_bundles_loop1_loop0
  refine index_loop _ (fun k (x : Usize) => x.val = if i.val = 41 then 0 else (range k).sup fun s => lanesZ P (41 - i.val) s (places P r))
    _ _ _ _ (by simp) (by simp) (fun j jt jt' m hj e hm => ?_) fun jt jt' m e hm => ?_
  · simp only [Plan.ring_bundles_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨u, hu⟩
    have hu : u.val = 41 - i.val := hu
    obtain ⟨l1, old⟩ := hv.2 u.val (by omega)
    refine spec_bind (cell_spec v u (by rw [hv.1]; omega)) ?_
    rintro _ rfl
    refine spec_bind (cell_spec _ j (by rw [l1]; exact hj)) ?_
    rintro _ rfl
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hm, old j.val hj, hu, range_add_one, sup_insert]
    by_cases c : i.val = 41
    · simp [c]
    · rw [if_neg c, if_neg c, if_neg (by omega), max_comm]
  · simp only [Plan.ring_bundles_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm⟩

theorem bundles_spec (W : Words64) (r : Usize) (h : RoundOk P r.val) :
    Plan.ring_bundles P r ⦃ v => v.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r.val ⦄ := by
  have M := umax W
  obtain ⟨h1, h2⟩ := h.round
  have dm := dim_bounds h
  unfold Plan.ring_bundles
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => spec_bind (fromElem_spec _ _ (vecClone_eq _ (fun _ => rfl) v) _) fun a ha => ?_
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => spec_bind (counts_spec W r _ h a (len_nats hl) ⟨by simp [ha], fun n hn => ?_⟩) fun c hc => ?_
  · have : a.val[n]! = v := by rw [ha, getElem!_pos _ _ (by simpa using hn), List.getElem_replicate]
    rw [this, hv]
    exact ⟨by simp, fun s hs => by rw [Residue.replicate_zero rfl]; simp [lanesZ, packedZ]⟩
  unfold Plan.ring_bundles_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (Usize × Usize)) => x.val.length ≤ k ∧ x.val.map (fun b => (b.1.val, b.2.val)) =
    (((List.range k).map (41 - ·)).filter fun n => 0 < n ∧ 0 < mostZ P r.val n).map fun n =>
      (n, (mostZ P r.val n + degreeOf P.terms - 1) / degreeOf P.terms)) _ _ _ _ (by simp) ⟨by simp, rfl⟩
    (fun i it it' s hi e ⟨ls, hs⟩ => ?_) fun it it' s e ⟨_, hs⟩ => ?_
  · have hi : i.val < 42 := hi
    simp only [Plan.ring_bundles_loop1.body, e, bind_tc_ok]
    refine spec_bind (mostZ_spec hc i hi) fun x hx => ?_
    rw [List.range_succ, List.map_append, List.filter_append, List.map_append, ← hs, List.map_singleton]
    split
    · have pos : 0 < x.val := by scalar_tac
      have ne : i.val ≠ 41 := fun c => by rw [if_pos c] at hx; omega
      rw [if_neg ne] at hx
      step as ⟨n, hn⟩
      have hn : n.val = 41 - i.val := hn
      refine spec_bind (small_spec _ h.terms) fun sm hm => ?_
      have hm : sm.m.val = degreeOf P.terms := hm.2.1
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun y hy => ?_
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by rw [ho, List.length_append]; simpa using ls, ?_⟩
      rw [ho, List.map_append, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]
      simp [hn, hy, hx, hm]
    · have z : x.val = 0 := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; split at hx <;> omega)]
      simp
  · simp only [Plan.ring_bundles_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.trans ?_⟩
    rw [show (List.range (42#usize).val).map (41 - ·) = (List.range' 1 41).reverse ++ [0] by decide, List.filter_append,
      List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil, ringBundles]
    refine congrArg _ (List.filter_congr fun n hn => ?_)
    have := List.mem_range'_1.1 (List.mem_reverse.1 hn)
    simp only [decide_eq_decide]; omega

/-- Bundle number k, as the code holds it. -/
theorem bundle_at {l : List (Usize × Usize)} {L : List (ℕ × ℕ)} (e : l.map (fun b => (b.1.val, b.2.val)) = L) {k : ℕ} (hk : k < l.length) :
    ∃ h : k < L.length, L[k] = (l[k].1.val, l[k].2.val) := by
  subst e; exact ⟨by simpa using hk, by simp⟩

theorem bundled_spec' (W : Words64) (r : Usize) (h : RoundOk P r.val) :
    Plan.ring_bundled P r ⦃ v => v.val = ringLen (degreeOf P.terms) (ringBundles P r.val) ⦄ := by
  have M := umax W
  unfold Plan.ring_bundled Plan.ring_bundled_loop
  refine spec_bind (small_spec _ h.terms) fun sm hm => spec_bind (bundles_spec W r h) fun x hx => ?_
  have hm : sm.m.val = degreeOf P.terms := hm.2.1
  refine index_loop _ (fun k (o : Usize) => o.val = ringLen (degreeOf P.terms) ((ringBundles P r.val).take k)) _ _ _ _ (by simp) rfl
    (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · have hi : i.val < x.val.length := by simpa using hi
    obtain ⟨hk, ek⟩ := bundle_at hx hi
    obtain ⟨-, h2, -, -, -, h6⟩ := bundle_shape h (List.getElem_mem hk)
    have next := ringLen_succ (degreeOf P.terms) hk
    have lt := ringLen_lt h (i.val + 1)
    rw [ek] at h2 h6 next
    dsimp only at h2 h6 next
    rw [cap_eq] at h6
    simp only [Plan.ring_bundled_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec x i hi) ?_
    rintro ⟨a, b⟩ eb
    rw [← eb] at h2 h6 next
    dsimp only at h2 h6 next
    refine spec_bind (Usize.mul_spec (x := sm.m) (y := b) (by rw [hm]; omega)) fun c hc => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec x i hi) ?_
    rintro ⟨a', b'⟩ eb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eb'.trans eb.symm)
    rw [hm] at hc
    refine spec_bind (Wide.bytes_spec W c a' (by omega) (by omega)) fun d hd => ?_
    rw [hc] at hd
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · simp only [Plan.ring_bundled_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.trans ?_⟩
    rw [List.take_of_length_le (by rw [← hx]; simp)]

theorem ringSizes_holds : RingSizes := fun W _ r h => ⟨bundles_spec W r h, bundled_spec' W r h⟩

end Refine.SeedEngine.Batch.Words.Rings
