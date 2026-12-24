import Refine.MoulinHelped.Proof.Batch.Coins
open Refine.Moulin Moulin MoulinHelped
/-! # The coins take the products of a step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp}
variable {c : coins.Coins} {K : ℕ} {b : ℕ → ℕ → S} {L : List (List (S × S))} {M : ℕ → ℕ → S} {m : ℕ}

theorem log2_facts : ∀ n < 128, ∀ k < 7, (n = 2 ^ k → n.log2 = k) ∧ (n ≠ 2 ^ k → ¬ (n = 2 ^ n.log2 ∧ n.log2 = k)) := by decide +kernel
theorem CoinsIs.with_tests (h : CoinsIs a c K b L M m) {t L'} (ht : ComparesIs a t L') : CoinsIs a { c with tests := t } K b L' M m :=
  ⟨h.small, h.bits, h.bounds, ht, h.sets⟩
variable (E : Evals a) (p : ℕ → ℕ → S)
include E
theorem start_noise {i : Usize} (hi : i.val < K) (h : CoinsIs a c K b ((List.range (15 * i.val)).map (testOf b p)) M m)
    (pairs : Slice U64) (hp : Fps pairs.val 320 fun j => a (p i.val j)) (n : Usize) (hn : n.val = 13) :
    coins.Coins.start_loop0 ⟨0#usize, n⟩ c i pairs ⦃ c' => CoinsIs a c' K b ((List.range (15 * i.val + 13)).map (testOf b p)) M m ⦄ := by
  have := h.small; have cb := coin_bits; have nb := number_bits; have cd := coin_digits
  unfold coins.Coins.start_loop0
  refine span_loop _ (fun u c' => CoinsIs a c' K b ((List.range (15 * i.val + u)).map (testOf b p)) M m) _ _ _ _ (by simp) h
    (fun u it it' s _ hu e I => ?_) fun it it' s e I => ?_
  · unfold coins.Coins.start_loop0.body
    simp only [e, bind_tc_ok, secret_deref]
    refine spec_bind (threshold_spec u (by omega)) fun ⟨x, y, z⟩ ⟨hx, _, _⟩ => ?_
    dsimp only at hx
    have xl : x.val ≤ 11 := by omega
    step as ⟨bound, hb⟩
    have eb : bound.val = th (.ofNat 13 u.val) := by rw [← I.bounds u.val (by omega), hb, getElem!_pos _ _ (by simp; omega)]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
    rw [cb] at h1 h4; rw [nb] at h2 h6
    refine spec_bind (I.range i3 i7 (i := i.val) (p := 46 * x.val) (k := 2 * 23) hi (by omega) (by omega) (by omega)) fun bits hbits => ?_
    step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; step as ⟨i10, h10⟩
    rw [cd] at h8 h10
    refine spec_bind (fps_slice_range hp i8 i10 23 (by omega) (by omega)) fun ps hps => ?_
    refine spec_bind (push_spec E I.tests bits ps bound ⟨23, after (46 * x.val) (b i.val), after (23 * x.val) (p i.val)⟩ (by simp) (by simp)
      hbits (by rw [h8] at hps; exact hps) (by simp; omega)) fun t ht => (spec_ok _).2 ⟨_, rfl, I.with_tests ?_⟩
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton]
    convert ht using 3
    simp only [testOf, show (15 * i.val + u.val) / 15 = i.val by omega, show (15 * i.val + u.val) % 15 = u.val by omega,
      if_pos (show u.val < 13 by omega), hx, eb]
  · unfold coins.Coins.start_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I⟩
theorem top_sets (h : CoinsIs a c K b L M m) {i q : ℕ} (hi : i < K) (hq : q + 44 ≤ 764) (at' n : Usize) (ha : at'.val = 764 * i + q)
    (hn : n.val = 7) (s : Array U64 128#usize) (hs : Fps s.val 128 0) : coins.Coins.start_loop1_loop0 ⟨0#usize, n⟩ c.bits at' s ⦃ r =>
      Fps (show Array U64 128#usize from r).val 128 fun j => if j = 2 ^ j.log2 then a (b i (q + (37 + j.log2))) else 0 ⦄ := by
  have := h.small
  unfold coins.Coins.start_loop1_loop0
  refine span_loop _ (fun k (r : Array U64 128#usize) => Fps r.val 128 fun j => if j = 2 ^ j.log2 ∧ j.log2 < k then a (b i (q + (37 + j.log2))) else 0)
    _ _ _ _ (by simp) (hs.congr fun _ _ => by simp) (fun k it it' s _ hk e I => ?_) fun it it' s e I => ?_
  · unfold coins.Coins.start_loop1_loop0.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, Std.lift]
    have cl : (UScalar.cast .Usize dist.CELL_LOG).val = 37 := by unfold dist.CELL_LOG; simp
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (fps_vec h.bits i2 (by omega)) fun f hf => ?_
    refine spec_bind (shift_one k (by omega)) fun i3 h3 => ?_
    have lt : i3.val < 128 := by rw [h3]; exact (Nat.pow_lt_pow_right (by omega) (show k.val < 7 by omega)).trans_le (by norm_num)
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', Array.set_val_eq]
    have lg := (log2_facts i3.val lt k.val (by omega)).1 h3
    refine I.put ?_ fun j hj ne => ?_
    · rw [if_pos ⟨by rw [lg, h3], by omega⟩, lg]
      rwa [show i2.val / 764 = i by omega, show i2.val % 764 = q + (37 + k.val) by omega] at hf
    · have := (log2_facts j hj k.val (by omega)).2 (h3 ▸ ne)
      exact if_congr ⟨fun x => ⟨x.1, by omega⟩, fun x => ⟨x.1, by
        have : j.log2 ≠ k.val := fun e => this ⟨x.1, e⟩
        omega⟩⟩ rfl rfl
  · unfold coins.Coins.start_loop1_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.congr fun j hj => if_congr ⟨fun x => x.1, fun x => ⟨x, ?_⟩⟩ rfl rfl⟩
    rw [hn]; exact (Nat.log2_lt (by rw [x]; positivity)).2 hj
theorem start_masks {i : Usize} (hi : i.val < K) (h : CoinsIs a c K b ((List.range (15 * i.val + 13)).map (testOf b p))
      (fun k => startSets (gateOf b p k)) (2 * i.val)) (pairs : Slice U64) (hp : Fps pairs.val 320 fun j => a (p i.val j)) :
    coins.Coins.start_loop1 ⟨0#usize, 2#usize⟩ c i pairs ⦃ c' => CoinsIs a c' K b ((List.range (15 * (i.val + 1))).map (testOf b p))
      (fun k => startSets (gateOf b p k)) (2 * (i.val + 1)) ⦄ := by
  have := h.small; have cb := coin_bits; have nb := candidate_bits
  unfold coins.Coins.start_loop1
  refine span_loop _ (fun u c' => CoinsIs a c' K b ((List.range (15 * i.val + 13 + u)).map (testOf b p))
    (fun k => startSets (gateOf b p k)) (2 * i.val + u)) _ _ _ _ (by simp) h (fun u it it' s _ hu e I => ?_) fun it it' s e I => ?_
  · have hu : u.val < 2 := hu
    unfold coins.Coins.start_loop1.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, secret_new]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨at', hat⟩
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨i11, h11⟩
    rw [cb] at h1; rw [nb] at h4
    refine spec_bind (fps_slice_range hp i7 i11 22 (by omega) (by omega)) fun ps hps => ?_
    step as ⟨i12, h12⟩
    rw [nb] at h12
    refine spec_bind (I.range at' i12 (i := i.val) (p := 676 + 44 * u.val) (k := 2 * 22) hi (by omega) (by omega) (by omega)) fun bits hbits => ?_
    step as ⟨pm, hpm⟩
    have g : gateOf b p (2 * i.val + u.val) = ⟨22, after (676 + 44 * u.val) (b i.val), after (276 + 22 * u.val) (p i.val)⟩ := by
      simp only [gateOf, show (2 * i.val + u.val) / 2 = i.val by omega, show (2 * i.val + u.val) % 2 = u.val by omega]
    have hps' : Fps ps.val 22 fun j => a (p i.val (276 + 22 * u.val + j)) := by rwa [show i7.val = 276 + 22 * u.val by omega] at hps
    refine spec_bind (push_spec E I.tests bits ps pm (gateOf b p (2 * i.val + u.val)) (by simp [gateOf]) (by simp [gateOf])
      (by rw [g]; exact hbits) (by rw [g]; exact hps') (by simp; omega)) fun t ht => ?_
    step as ⟨n, hn⟩
    refine spec_bind (top_sets E I hi (q := 676 + 44 * u.val) (by omega) at' n (by omega) hn _ (by simpa using Fps.zeros 128)) fun s1 hs1 => ?_
    refine spec_bind (fps_slice hps' 19#usize (by simp)) fun f0 h19 => spec_bind (fps_slice hps' 20#usize (by simp)) fun f1 h20 =>
      spec_bind (fps_slice hps' 21#usize (by simp)) fun f2 h21 => ?_
    step as ⟨a2, ha2⟩; step as ⟨a4, ha4⟩; step as ⟨a6, ha6⟩; step as ⟨a8, ha8⟩
    have hs8 : Fps a8.val 128 fun j => a (startSets (gateOf b p (2 * i.val + u.val)) j) := by
      rw [ha8, Array.set_val_eq, ha6, Array.set_val_eq, ha4, Array.set_val_eq, ha2, Array.set_val_eq]
      let F (n j : ℕ) : Fp := if j ∈ [0, 6, 24, 96].take n then a (startSets (gateOf b p (2 * i.val + u.val)) j)
        else if j = 2 ^ j.log2 then a (b i.val (676 + 44 * u.val + (37 + j.log2))) else 0
      have s0 : Fps _ 128 (F 1) := Fps.put (i := 0) hs1 (by simpa [F, startSets, firstSets, Based, E.one] using one_fp) fun j _ c => by simp [F, c]
      have s6 : Fps _ 128 (F 2) := Fps.put (i := 6) s0 (by simpa [F, startSets, firstSets, Based, g, after] using h19) fun j _ c => by simp [F, c]
      have s24 : Fps _ 128 (F 3) := Fps.put (i := 24) s6 (by simpa [F, startSets, firstSets, Based, g, after] using h20) fun j _ c => by simp [F, c]
      have s96 : Fps _ 128 (F 4) := Fps.put (i := 96) s24 (by simpa [F, startSets, firstSets, Based, g, after] using h21) fun j _ c => by simp [F, c]
      refine s96.congr fun j _ => ?_
      simp only [F]
      split
      · rfl
      · next c =>
        have c : j ≠ 0 ∧ j ≠ 6 ∧ j ≠ 24 ∧ j ≠ 96 := by simpa using c
        simp only [startSets, firstSets, Based, c, false_or, if_false, g, after]
        split <;> simp [E.zero]
    refine spec_bind (Pₘ := fun s2 => s2.val = a8.val) ((spec_ok a8.to_slice).2 (to_slice_val a8)) fun s2 hs2 => ?_
    refine spec_bind (secret_extend _ (fun _ => rfl) s.sets s2 (by
      have l1 : (show alloc.vec.Vec U64 from s.sets).val.length = _ := I.sets.1
      have := hs8.1; have := usize_big; have := I.small
      show (show alloc.vec.Vec U64 from s.sets).val.length + _ ≤ _
      rw [l1, hs2]; omega))
      fun s3 hs3 => (spec_ok _).2 ⟨_, rfl, I.small, I.bits, I.bounds, ?_, ?_⟩
    · rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton]
      convert ht using 3
      simp only [testOf, show (15 * i.val + 13 + u.val) / 15 = i.val by omega, show (15 * i.val + 13 + u.val) % 15 = 13 + u.val by omega,
        if_neg (show ¬ 13 + u.val < 13 by omega), show 2 * i.val + (13 + u.val) - 13 = 2 * i.val + u.val by omega, hpm]
    · show Fps (show alloc.vec.Vec U64 from s3).val _ _
      rw [hs3, hs2, show 128 * (2 * i.val + (u.val + 1)) = 128 * (2 * i.val + u.val) + 128 by ring]
      refine I.sets.append (Fps.congr (by simpa using hs8) fun j hj => ?_)
      rw [show (128 * (2 * i.val + u.val) + j) / 128 = 2 * i.val + u.val by omega, show (128 * (2 * i.val + u.val) + j) % 128 = j by omega]
  · unfold coins.Coins.start_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
/-- The first products give the comparisons and the first products of top bits. -/
theorem coins_land_first (h : CoinsIs a c K b [] M 0) (products : Slice U64)
    (hp : Fps products.val (320 * K) fun n => a (p (n / 320) (n % 320))) : coins.Coins.land c 0#usize products ⦃ c' =>
      CoinsIs a c' K b ((List.range (15 * K)).map (testOf b p)) (fun k => startSets (gateOf b p k)) (2 * K) ⦄ := by
  have := h.small; have cp := coin_pairs; have lp := hp.1
  unfold coins.Coins.land coins.Coins.land_loop0
  simp only [if_true]
  step as ⟨n, hn⟩
  have hn' : n.val = K := by rw [hn, cp]; simp [lp]
  refine spec_bind (span_loop _ (fun i c' => CoinsIs a c' K b ((List.range (15 * i)).map (testOf b p)) (fun k => startSets (gateOf b p k)) (2 * i))
    (fun c' => CoinsIs a c' K b ((List.range (15 * K)).map (testOf b p)) (fun k => startSets (gateOf b p k)) (2 * K)) _ _ _ (by simp)
    ⟨h.small, h.bits, h.bounds, h.tests, h.sets.congr fun _ x => absurd x (by simp)⟩ (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_)
    fun c' hc => ?_
  · unfold coins.Coins.land_loop0.body coins.Coins.start
    simp only [e, bind_tc_ok, Std.lift, bind_assoc_eq]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
    rw [cp] at h1 h3
    refine spec_bind (fps_slice_range hp i1 i3 320 (by omega) (by omega)) fun ps hps => ?_
    have hps' : Fps ps.val 320 fun j => a (p i.val j) := hps.congr fun j hj => by
      rw [show (i1.val + j) / 320 = i.val by omega, show (i1.val + j) % 320 = j by omega]
    refine spec_bind (start_noise E p (by omega) I ps hps' _ (by simp)) fun c1 hc1 => ?_
    exact spec_bind (start_masks E p (by omega) hc1 ps hps') fun c2 hc2 => (spec_ok _).2 ⟨_, rfl, hc2⟩
  · unfold coins.Coins.land_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn' ▸ I⟩
  · rw [if_neg (by simp)]; exact (spec_ok _).2 hc
omit E in
theorem cutFor_take {ι α : Type} (n : ι → ℕ) : ∀ (l : List ι) (r : List α) (k : ℕ), (l.map n).sum ≤ k → cutFor n l (r.take k) = cutFor n l r
  | [], _, _, _ => rfl
  | x :: l, r, k, h => by
    simp only [List.map_cons, List.sum_cons] at h
    rw [cutFor, cutFor, List.take_take, min_eq_left (by omega), List.drop_take, cutFor_take n l _ _ (by omega)]
/-- The products of a later step join the segments and fill in the products of sets. -/
theorem coins_land_mid (h : CoinsIs a c K b L M (2 * K)) (s : Usize) (hs : s.val ≠ 0) (products : Slice U64)
    (r : List (Fp × S)) (hr : r.length = (midClaims K s.val L M).length) (hp : Fps products.val r.length fun n => a (heldOf r n)) :
    coins.Coins.land c s products ⦃ c' => CoinsIs a c' K b (joinAll L ((r.take (L.flatMap roundClaims).length).map (·.2)))
      (setsAfter s.val (L.flatMap roundClaims).length M r) (2 * K) ⦄ := by
  have := h.small; have lp := hp.1
  have len : r.length = (L.flatMap roundClaims).length + (stageSets s.val).length * (2 * K) := by
    rw [hr, midClaims, List.length_append, length_flatMap_same (m := (stageSets s.val).length) fun _ _ => by simp [joinClaims]]
  have tl := tests_length L
  generalize hf : (L.flatMap roundClaims).length = first at *
  obtain ⟨sl, sf⟩ := stage_facts s.val
  generalize hw : (stageSets s.val).length = w at len sl
  unfold coins.Coins.land coins.Coins.land_loop0
  rw [if_neg fun e => hs (by rw [e]; rfl)]
  simp only [bind_tc_ok]
  refine spec_bind (span_loop _ (fun _ c' => c' = c) (· = c) _ _ _ le_rfl rfl (fun i it it' s _ hi => absurd hi (by simp))
    fun it it' s e I => ?_) fun c' e => ?_
  · unfold coins.Coins.land_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  subst e
  rw [if_pos (by show 0 < s.val; omega)]
  refine spec_bind (compares_join_spec E h.tests products (r.map (·.2)) (hp.congr fun i _ => by rw [getD_snd]) (by omega)) fun ⟨f, t⟩ ⟨hf', ht⟩ => ?_
  dsimp only at hf' ht
  refine spec_bind (joins_spec _) fun joins hj => ?_
  have lj : joins.val.length = w := by rw [← hw, ← hj]; simp [pairsIn]
  step as ⟨n, hn⟩
  have hn' : n.val = w * (2 * K) := by rw [hn]; simp [lp]; omega
  unfold coins.Coins.land_loop1
  let part (n k x : ℕ) : S := match (stageSets s.val).findIdx? fun y => y.1 ||| y.2 = x with
    | some j => if w * k + j < n then heldOf r (first + (w * k + j)) else M k x
    | none => M k x
  refine spec_bind (span_loop _ (fun i (v : alloc.vec.Vec U64) => Fps v.val (128 * (2 * K)) fun q => a (part i (q / 128) (q % 128)))
    (fun v : alloc.vec.Vec U64 => Fps v.val (128 * (2 * K)) fun q => a (part (w * (2 * K)) (q / 128) (q % 128))) _ _ _ (by simp)
    (h.sets.congr fun q _ => ?_) (fun i it it' v _ hi e I => ?_) fun it it' v e I => ?_) fun v hv => (spec_ok _).2 ⟨h.small, h.bits, h.bounds, ?_, hv.congr fun q hq => ?_⟩
  · simp only [part]; split <;> simp
  · have w0 : 0 < w := by rcases Nat.eq_zero_or_pos w with z | z; · rw [z] at hn'; omega
                          · exact z
    have kl : i.val / w < 2 * K := (Nat.div_lt_iff_lt_mul w0).2 (by rw [Nat.mul_comm]; omega)
    have jl : i.val % w < (stageSets s.val).length := by rw [hw]; exact Nat.mod_lt _ w0
    have dm : w * (i.val / w) + i.val % w = i.val := Nat.div_add_mod _ _
    obtain ⟨-, -, f3, f4⟩ := sf _ jl
    have lv := I.1
    unfold coins.Coins.land_loop1.body
    simp only [e, bind_tc_ok, secret_deref_mut, Std.lift]
    step as ⟨k, hk⟩; step as ⟨j, hj'⟩
    have ek : k.val = i.val / w := by rw [hk]; simp [lj]
    have ej : j.val = i.val % w := by rw [hj']; simp [lj]
    refine spec_bind (pair_at hj j (ej ▸ jl)) fun x hx => spec_bind hx.1 fun y hy => spec_bind hx.2 fun z hz => ?_
    step as ⟨i3, h3⟩
    refine spec_bind (fps_slice hp i3 (by omega)) fun g hg => ?_
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    have eo : (y ||| z).val = (stageSets s.val)[i.val % w].1 ||| (stageSets s.val)[i.val % w].2 := by
      rw [UScalar.val_or, hy, hz]; simp only [ej]
    step as ⟨i7, h7⟩
    rw [h5, h4, ek, eo] at h7
    step as ⟨old, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    have d7 : i7.val / 128 = i.val / w := by omega
    have m7 : i7.val % 128 = (stageSets s.val)[i.val % w].1 ||| (stageSets s.val)[i.val % w].2 := by omega
    refine I.put ?_ fun q hq ne => ?_
    · simp only [part, d7, m7, f4, dm, Nat.lt_succ_self, if_true]
      rwa [h3, hf', ← tl] at hg
    · simp only [part]
      split
      · next j' e' =>
        have hj' := List.findIdx?_eq_some_iff_getElem.1 e'
        obtain ⟨lt, eq, -⟩ := hj'
        refine congrArg a (if_congr ⟨fun u => by omega, fun u => ?_⟩ rfl rfl)
        by_contra c
        have e1 : w * (q / 128) + j' = w * (i.val / w) + i.val % w := by omega
        have e2 : q / 128 = i.val / w ∧ j' = i.val % w := by
          have l1 : j' < w := hw ▸ lt
          have l2 := Nat.mod_lt i.val w0
          have := (Nat.div_mod_unique w0).2 ⟨show j' + w * (q / 128) = i.val by omega, l1⟩
          exact ⟨this.1.symm, this.2.symm⟩
        obtain ⟨e2, rfl⟩ := e2
        have : q % 128 = i7.val % 128 := by rw [m7]; simpa using (of_decide_eq_true eq).symm
        omega
      · rfl
  · unfold coins.Coins.land_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn' ▸ I⟩
  · rw [joinAll, List.map_take, cutFor_take _ _ _ _ tl.ge]; exact ht
  · simp only [part, setsAfter, joinedBy, hw]
    split
    · next j e' =>
      have lt : j < w := hw ▸ (List.findIdx?_eq_some_iff_getElem.1 e').1
      have : w * (q / 128) + j < w * (2 * K) := by
        have : w * (q / 128 + 1) ≤ w * (2 * K) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; omega
      rw [e', if_pos this, Option.elim, heldOf_piece _ _ _ _ lt, heldOf_drop]
    · next e' => rw [e']; rfl

/-! ## The results -/
omit E in
theorem coin_less (h : CoinsIs a c K b L M m) (hL : ∀ l ∈ L, 0 < l.length) (i : Usize) (hi : i.val < L.length) :
    coins.Comparisons.segment c.tests i 0#usize ⦃ x => Array.index_usize x 0#usize ⦃ y => Fp1 y (a ((L.map lessOf).getD i.val 0)) ⦄ ⦄ := by
  have e : L.getD i.val [] = L[i.val] := List.getD_eq_getElem _ _ hi
  refine spec_mono (segment_spec h.tests i 0#usize hi (by rw [e]; exact hL _ (List.getElem_mem hi))) fun x hx => ?_
  step as ⟨y, hy⟩
  have := hx.at (i := 0) (by simp)
  have e2 : (L.map lessOf).getD i.val 0 = (segAt L i.val 0).1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, segAt, e, lessOf]; cases L[i.val] <;> rfl
  rw [e2, hy]; simpa using this
omit E in
/-- The bit that says whether candidate k lies below P. -/
theorem in_range_spec (h : CoinsIs a c K b L M m) (hL : ∀ l ∈ L, 0 < l.length) (hl : L.length = 15 * K) (k : Usize) (hk : k.val < 2 * K) :
    coins.Coins.in_range c k ⦃ y => Fp1 y (a ((L.map lessOf).getD (15 * (k.val / 2) + 13 + k.val % 2) 0)) ⦄ := by
  have := h.small; have ct := coin_tests
  unfold coins.Coins.in_range
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  have e5 : i5.val = 15 * (k.val / 2) + 13 + k.val % 2 := by rw [h5, h3, h1, h4, hi, ct]; simp
  exact spec_bind (coin_less h hL i5 (by omega)) fun x hx => e5 ▸ hx
/-- The values that candidate k ties to kept masks. -/
theorem tied_spec (h : CoinsIs a c K b L M (2 * K)) (hL : ∀ l ∈ L, 0 < l.length) (hl : L.length = 15 * K) (k : Usize) (hk : k.val < 2 * K) :
    coins.Coins.tied c k ⦃ v => Fps (show alloc.vec.Vec U64 from v).val 121 fun j =>
      a (tiedOf b (fun i => (L.map lessOf).getD i 0) (fun k => if k < 2 * K then oneHot (M k) else 0) k.val j) ⦄ := by
  have := h.small; have ct := coin_tests; have cb := coin_bits; have nb := candidate_bits
  unfold coins.Coins.tied coins.Coins.candidate coins.Coins.tied_loop
  simp only [Std.lift, bind_tc_ok, secret_deref, secret_deref_mut, secret_new, bind_assoc_eq]
  step as ⟨i, hi⟩; step as ⟨at', hat⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  rw [cb] at hat
  refine spec_bind (h.range i2 i4 (i := k.val / 2) (p := 552) (k := 124) (by omega) (by omega) (by omega) (by omega)) fun s hs => ?_
  have np : dist.NOISE_PERIOD.val = 31 := by unfold dist.NOISE_PERIOD; rfl
  refine spec_bind (number_spec s _ hs (by omega) (by omega)) fun f hf => ?_
  step as ⟨j, hj⟩; step as ⟨j1, g1⟩; step as ⟨j2, g2⟩; step as ⟨j3, g3⟩; step as ⟨j4, g4⟩; step as ⟨j5, g5⟩; step as ⟨bt, gt⟩; step as ⟨j6, g6⟩
  rw [cb] at g1; rw [nb] at g5 g6
  refine spec_bind (h.range bt j6 (i := k.val / 2) (p := 676 + 44 * (k.val % 2)) (k := 44) (by omega) (by omega) (by omega) (by omega)) fun s1 hs1 => ?_
  refine spec_bind (number_spec s1 _ hs1 (by omega) (by omega)) fun f1 hf1 => ?_
  refine spec_bind (add_spec _ _ _ _ hf hf1) fun sum hsum => ?_
  generalize e0 : (∑ j ∈ range 124, _ : Fp) + _ = base at hsum
  refine spec_bind (span_loop _ (fun u x => Fp1 x (base + ∑ v ∈ range u, (2 : Fp) ^ (31 + min v 11) * a ((L.map lessOf).getD (15 * (k.val / 2) + v) 0)))
    (fun x => Fp1 x (base + ∑ v ∈ range 13, (2 : Fp) ^ (31 + min v 11) * a ((L.map lessOf).getD (15 * (k.val / 2) + v) 0))) _ _ _ (by simp)
    (by simpa using hsum) (fun u it it' x _ hu e I => ?_) fun it it' x e I => ?_) fun sum1 hsum1 => ?_
  · have hu : u.val < 13 := by simpa using hu
    unfold coins.Coins.tied_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (threshold_spec u hu) fun ⟨x0, y0, z⟩ ⟨_, _, hz⟩ => ?_
    dsimp only at hz
    have zl : z.val ≤ 42 := by omega
    step as ⟨w, hw⟩
    have ew : w.val = 2 ^ z.val := by
      have b1 : (2 : ℤ) ^ z.val ≤ 2 ^ 42 := pow_le_pow_right₀ (by norm_num) zl
      have b0 : (0 : ℤ) < 2 ^ z.val := by positivity
      have sz : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
      rw [hw, Int.shiftLeft_eq, one_mul, sz]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    refine spec_bind (from_i64_spec w) fun g hg => ?_
    step as ⟨q2, r2⟩; step as ⟨q3, r3⟩; step as ⟨q4, r4⟩
    have e4 : q4.val = 15 * (k.val / 2) + u.val := by rw [r4, r3, r2, ct]
    refine spec_bind (coin_less h hL q4 (by omega)) fun y hy => spec_bind hy fun l1 hl1 => ?_
    refine spec_bind (mul_spec _ _ _ _ hg hl1) fun f2 hf2 => spec_bind (add_spec _ _ _ _ I hf2) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ, ← add_assoc, ← hz, ← e4]
    rwa [ew, Int.cast_pow, Int.cast_ofNat] at hx'
  · unfold coins.Coins.tied_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; step as ⟨i10, h10⟩
  rw [h6] at h7; rw [h9, h8] at h10
  refine spec_bind (fps_vec_range h.sets i7 i10 128 (by omega) (by omega)) fun s3 hs3 => ?_
  refine spec_bind (fp_to_vec s3) fun v2 hv2 => ?_
  refine spec_bind (one_hot_spec _ (fun j => a (M k.val j)) (by
    refine Fps.congr (show Fps v2.val 128 _ from hv2 ▸ hs3) fun j hj => ?_
    rw [show (i7.val + j) / 128 = k.val by omega, show (i7.val + j) % 128 = j by omega])) fun s5 hs5 => ?_
  refine spec_bind (secret_push _ _ sum1 (by have := usize_big; simp; omega)) fun out1 ho => ?_
  have cells : dist.CELLS.val = 120 := by unfold dist.CELLS; rfl
  have l5 := hs5.1
  refine spec_bind (Pts.vec_to _ _ (by simp [alloc.vec.Vec.deref_mut, l5, cells])) fun s6 hs6 => ?_
  refine spec_mono (secret_extend _ (fun _ => rfl) out1 s6 (by have := usize_big; simp [ho, hs6, cells]; omega)) fun v hv => ?_
  rw [hv, ho, hs6, cells, show 121 = 1 + 120 from rfl]
  refine Fps.append ((Fps.nil _).push ?_) (Fps.congr (Fps.take (by simpa [alloc.vec.Vec.deref_mut] using hs5) (by omega)) fun j hj => ?_)
  · refine Pts.fp1_congr hsum1 ?_
    simp only [tiedOf, E.add, E.sum, E.smul, E.numVal, gateOf, after, ← e0, np, nb]
    rw [sum_congr rfl (s₁ := range 44) fun j hj => by rw [Nat.mod_eq_of_lt (mem_range.1 hj)]]
    ring
  · rw [Nat.add_comm 1 j]
    simp only [tiedOf, if_pos hk, oneHot, E.sum, E.smul]
end Refine.Helped
