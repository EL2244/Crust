import Refine.RimeEarned.Proof.FixedSet.Check.Norms
import Refine.RimeEarned.Proof.Frame
/-! # What Sampled::new keeps of a piece -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {x : params.Row} {ρ : Row} {X : ℕ → ℤ}
/-- The sums of the first part, of row 0 and of the scored rows, and the scored rows in 16 bits. -/
structure Kept (s : check.Sampled) (ρ : Row) (X : ℕ → ℤ) : Prop where
  (row : IsRow s.row ρ) (short : Short ρ X)
  (gram : s.gram.val.length = 384 ∧ ∀ j < 128, (s.gram.val[j]!).val = gram X 0 ρ.l j ∧ (s.gram.val[128 + j]!).val = gram X ρ.l 1 j ∧
    (s.gram.val[256 + j]!).val = gram X (ρ.l + 1) ρ.l j)
  (two : Holds ρ.l s.two.val fun p => X (256 * (ρ.l + 1) + p))
theorem short_one (h : ρ ∈ rows) (hX : Short ρ X) : ∀ p < 256 * ρ.l, |X p| ≤ (2 ^ 18 : ℕ) := fun p hp => by
  have : (2 : ℤ) ^ ρ.nb1 ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (rows_sizes ρ h).nb.2.2
  have := hX.1 p hp; rw [abs_le]; push_cast; omega
theorem short_two (h : ρ ∈ rows) (hX : Short ρ X) :
    ∀ p < 256 * (ρ.l + 1), -2 ^ 15 ≤ X (256 * ρ.l + p) ∧ X (256 * ρ.l + p) < 2 ^ 15 := fun p hp => by
  have : (2 : ℤ) ^ ρ.nb2 ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) (rows_sizes ρ h).nb.2.1
  have := (rows_sizes ρ h).k; have := (rows_sizes ρ h).nP
  have := hX.2.1 p (by omega); omega
theorem gram_succ (X : ℕ → ℤ) (a n j : ℕ) : gram X a (n + 1) j = gram X a n j + corr (fun i => X (256 * (a + n) + i)) j :=
  sum_range_succ _ _
theorem gram_small {a n j : ℕ} (h : ∀ p < 256 * n, |X (256 * a + p)| ≤ (2 ^ 18 : ℕ)) (hn : n ≤ 7) (hj : j < 256) : |gram X a n j| ≤ 2 ^ 47 :=
  (gram_le h hj).trans (by push_cast; omega)
variable {L : ℕ}
theorem copy_spec (v : Slice SignedPoly) (hL : L ≤ 7) (hv : Holds (L + (L + 1)) v.val X)
    (hX : ∀ p < 256 * (L + 1), -2 ^ 15 ≤ X (256 * L + p) ∧ X (256 * L + p) < 2 ^ 15) (l1 : Usize) (h1 : l1.val = L)
    (two : alloc.vec.Vec (Array I16 256#usize)) (ht : two.val.length = L) (l : Usize) (hl : l.val < L) :
    check.Sampled.new_loop1_loop0 ⟨0#usize, 256#usize⟩ v l1 two l ⦃ r => r.val.length = L ∧ (∀ k, k ≠ l.val → r.val[k]! = two.val[k]!) ∧
      ∀ j < 256, ((r.val[l.val]!).val[j]!).val = X (256 * (L + 1) + (256 * l.val + j)) ⦄ := by
  have := @usize_big
  unfold check.Sampled.new_loop1_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec (Array I16 256#usize)) => r.val.length = L ∧ (∀ k, k ≠ l.val → r.val[k]! = two.val[k]!) ∧
    ∀ j < n, ((r.val[l.val]!).val[j]!).val = X (256 * (L + 1) + (256 * l.val + j))) _ _ _ two (by simp) ⟨ht, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := hi
    unfold check.Sampled.new_loop1_loop0.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨k', hk'⟩
    step as ⟨k, hk⟩
    refine spec_bind (sget v k (by rw [hv.1]; omega)) fun a ha => spec_bind (aget a i hi) fun u hu => ?_
    have eu : u.val = X (256 * (L + 1) + (256 * l.val + i.val)) := by
      rw [hu, ha, Holds.at hv (by omega) hi]; congr 1; omega
    step as ⟨a1, back, e1, e2⟩
    step as ⟨a2, e3⟩
    have b := hX (256 + (256 * l.val + i.val)) (by omega)
    rw [show 256 * L + (256 + (256 * l.val + i.val)) = 256 * (L + 1) + (256 * l.val + i.val) by omega] at b
    have c : (IScalar.cast .I16 u).val = u.val := by
      rw [IScalar.cast_val_eq]; show Int.bmod _ (2 ^ 16) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
    refine ⟨_, rfl, by simp [e2, h1], fun m hm => ?_, fun j hj => ?_⟩
    · rw [e2, alloc.vec.Vec.set_val_eq, lset _ _ _ _ (by omega), if_neg hm, h2 m hm]
    · rw [e2, alloc.vec.Vec.set_val_eq, lset _ _ _ _ (by omega), if_pos rfl, e3, Array.set_val_eq, lset _ _ _ _ (by simp; omega)]
      by_cases q : j = i.val
      · rw [if_pos q, c, eu, q]
      · rw [if_neg q, ← h3 j (by omega), e1, getElem!_pos y.val l.val (by omega)]
  · rintro it it' y e h
    unfold check.Sampled.new_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem first_spec (v : Slice SignedPoly) (hL : L ≤ 7) (hv : Holds (L + (L + 1)) v.val X) (hX : ∀ p < 256 * L, |X p| ≤ (2 ^ 18 : ℕ))
    (l1 : Usize) (h1 : l1.val = L) (g : alloc.vec.Vec I64) (hg : g.val = List.replicate 384 0#i64) :
    check.Sampled.new_loop0 ⟨0#usize, l1⟩ v g ⦃ r =>
      r.val.length = 384 ∧ ∀ j < 128, (r.val[j]!).val = gram X 0 L j ∧ (r.val[128 + j]!).val = 0 ∧ (r.val[256 + j]!).val = 0 ⦄ := by
  unfold check.Sampled.new_loop0
  subst h1
  refine index_loop _ (fun n (r : alloc.vec.Vec I64) => r.val.length = 384 ∧
    ∀ j < 128, (r.val[j]!).val = gram X 0 n j ∧ (r.val[128 + j]!).val = 0 ∧ (r.val[256 + j]!).val = 0) _ _ _ g (by simp)
    ⟨by rw [hg, List.length_replicate], fun j hj => ?_⟩ ?_ ?_
  · have (k) (hk : k < 384) : g.val[k]! = 0#i64 := by
      rw [hg, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]; rfl
    rw [this j (by omega), this _ (by omega), this _ (by omega)]; exact ⟨by simp [gram], rfl, rfl⟩
  · rintro l it it' y hl e ⟨h1, h2⟩
    unfold check.Sampled.new_loop0.body
    simp only [e, bind_tc_ok, roots]
    refine spec_bind (sget v l (by rw [hv.1]; omega)) fun a ha => ?_
    step as ⟨s, back, e1, e2, e3⟩
    have es (j) (hj : j < 128) : s.val[j]! = y.val[j]! := by rw [e1, get_slice _ _ _ (by simpa using hj), zero_add]
    refine spec_bind (add_gram_spec (f := fun i => X (256 * (0 + l.val) + i)) (B := 2 ^ 18) a
      (fun i hi => by rw [ha, Holds.at hv (by omega) hi, zero_add]) (fun i hi => hX _ (by omega)) (by norm_num) s e2 fun j hj => ?_)
      fun t ⟨t1, t2⟩ => (spec_ok _).2 ⟨_, rfl, by rw [e3]; simp [h1], fun j hj => ?_⟩
    · rw [es j hj, (h2 j hj).1]
      exact (gram_small (fun p hp => hX _ (by omega)) (by omega) (by omega)).trans (by norm_num)
    · rw [e3, get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), Nat.sub_zero, t2 j hj, es j hj, (h2 j hj).1, gram_succ]
      exact ⟨rfl, (h2 j hj).2⟩
  · rintro it it' y e h
    unfold check.Sampled.new_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem second_spec (v : Slice SignedPoly) (hL : L ≤ 7) (hv : Holds (L + (L + 1)) v.val X)
    (hX : ∀ p < 256 * (L + 1), -2 ^ 15 ≤ X (256 * L + p) ∧ X (256 * L + p) < 2 ^ 15) (l1 n : Usize) (e1 : l1.val = L) (en : n.val = L)
    (g : alloc.vec.Vec I64) (hg : g.val.length = 384 ∧ ∀ j < 128, (g.val[j]!).val = gram X 0 L j ∧ (g.val[128 + j]!).val = gram X L 1 j ∧
      (g.val[256 + j]!).val = 0)
    (two : alloc.vec.Vec (Array I16 256#usize)) (ht : two.val.length = L) : check.Sampled.new_loop1 ⟨0#usize, n⟩ v l1 g two ⦃ r w =>
      (r.val.length = 384 ∧ ∀ j < 128, (r.val[j]!).val = gram X 0 L j ∧ (r.val[128 + j]!).val = gram X L 1 j ∧
        (r.val[256 + j]!).val = gram X (L + 1) L j) ∧ Holds L w.val fun p => X (256 * (L + 1) + p) ⦄ := by
  have := @usize_big
  have hB (p) (hp : p < 256 * L) : |X (256 * (L + 1) + p)| ≤ (2 ^ 18 : ℕ) := by
    have := hX (256 + p) (by omega)
    rw [show 256 * L + (256 + p) = 256 * (L + 1) + p by omega] at this
    rw [abs_le]; push_cast; omega
  unfold check.Sampled.new_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec I64 × alloc.vec.Vec (Array I16 256#usize)) => (r.1.val.length = 384 ∧
    ∀ j < 128, (r.1.val[j]!).val = gram X 0 L j ∧ (r.1.val[128 + j]!).val = gram X L 1 j ∧ (r.1.val[256 + j]!).val = gram X (L + 1) n j) ∧
    r.2.val.length = L ∧ ∀ l < n, ∀ j < 256, ((r.2.val[l]!).val[j]!).val = X (256 * (L + 1) + (256 * l + j))) _ _ _ (g, two) (by simp)
    ⟨⟨hg.1, fun j hj => ⟨(hg.2 j hj).1, (hg.2 j hj).2.1, by rw [(hg.2 j hj).2.2]; simp [gram]⟩⟩, ht, by simp⟩ ?_ ?_
  · rintro l it it' ⟨y, w⟩ hl e ⟨⟨h1, h2⟩, h3, h4⟩
    have hl : l.val < L := en ▸ hl
    dsimp only at h1 h2 h3 h4
    unfold check.Sampled.new_loop1.body
    simp only [e, bind_tc_ok, roots]
    step as ⟨k', hk'⟩
    step as ⟨k, hk⟩
    have hk : k.val = L + 1 + l.val := by omega
    refine spec_bind (sget v k (by rw [hv.1]; omega)) fun a ha => ?_
    step as ⟨n, hn⟩
    have hn : n.val = 256 := hn
    step as ⟨s, back, e1', e2, e3⟩
    rw [hn] at e1' e3
    have es (j) : s.val[j]! = y.val[256 + j]! := by rw [e1', get_drop]
    have ls : s.val.length = 128 := by rw [e1']; simp [h1]
    refine spec_bind (add_gram_spec (f := fun i => X (256 * (L + 1 + l.val) + i)) (B := 2 ^ 18) a
      (fun i hi => by rw [ha, Holds.at hv (by omega) hi, hk]) (fun i hi => by
        have := hB (256 * l.val + i) (by omega); rwa [show 256 * (L + 1) + (256 * l.val + i) = 256 * (L + 1 + l.val) + i by ring] at this)
      (by norm_num) s ls fun j hj => ?_) fun t ⟨t1, t2⟩ => spec_bind (copy_spec v hL hv hX l1 e1 w h3 l hl) fun z ⟨z1, z2, z3⟩ =>
      (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [e3]; simp [h1], fun j hj => ?_, z1, fun m hm j hj => ?_⟩
    · rw [es j, (h2 j hj).2.2]
      exact (gram_small (fun p hp => hB _ (by omega)) (by omega) (by omega)).trans (by norm_num)
    · dsimp only
      rw [e3, get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, t2 j hj, es j, (h2 j hj).2.2, gram_succ X (L + 1) l.val]
      exact ⟨(h2 j hj).1, (h2 j hj).2.1, rfl⟩
    · dsimp only
      by_cases q : m = l.val
      · rw [q, z3 j hj]
      · rw [z2 m q, h4 m (by omega) j hj]
  · rintro it it' ⟨y, w⟩ e ⟨h1, h3, h4⟩
    unfold check.Sampled.new_loop1.body
    simp only [e, bind_tc_ok]
    rw [en] at h1 h4
    refine (spec_ok _).2 ⟨_, rfl, h1, h3, fun p hp => ?_⟩
    have := h4 (p / 256) (by omega) (p % 256) (by omega)
    rwa [Nat.div_add_mod] at this
theorem new_spec (h : IsRow x ρ) (v : Slice SignedPoly) (hv : Holds (ρ.l + ρ.k) v.val X) (hX : Short ρ X) (k l) :
    check.Sampled.new x v k l ⦃ s => Kept s ρ X ∧ s.key = k ∧ s.label = l ⦄ := by
  have := h.sizes.nb; have := h.sizes.m; have := h.sizes.nc; have := h.nb2; have := h.m; have := h.nc
  have hk := h.sizes.k
  have hL : ρ.l ≤ 7 := by omega
  rw [← hk.2.2] at hv
  have mm : params.MOST_M.val = 41 := by unfold params.MOST_M; rfl
  have two := short_two h.1 hX
  unfold check.Sampled.new
  rw [roots]
  step
  step
  step as ⟨i, hi⟩
  step
  refine spec_bind (l1_spec h) fun l1 h1' => spec_bind (scored_spec h) fun sc hs => ?_
  have hs : sc.val = ρ.l := by omega
  step as ⟨n, hn⟩
  step as ⟨g, hg, _⟩
  step as ⟨g', hg'⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI16 (Array.repeat 256#usize 0#i16) fun _ _ => rfl)
    exact e)) fun w ⟨_, hw⟩ => ?_
  step as ⟨w', hw'⟩
  refine spec_bind (first_spec v hL hv (short_one h.1 hX) l1 h1' g' (by rw [hg', hg, hn])) fun g1 ⟨h0, h1⟩ => ?_
  refine spec_bind (sget v l1 (by rw [hv.1]; omega)) fun a ha => ?_
  step as ⟨n2, hn2⟩
  have hn2 : n2.val = 256 := hn2
  step as ⟨s, back, e1, e2, e3⟩
  rw [hn2] at e1 e2
  have es (j) (hj : j < 128) : s.val[j]! = g1.val[128 + j]! := by rw [e1, get_slice _ _ _ (by simpa using hj)]
  refine spec_bind (add_gram_spec (f := fun i => X (256 * (ρ.l + 0) + i)) (B := 2 ^ 18) a
    (fun i hi => by rw [ha, h1']; exact Holds.at hv (l := ρ.l) (by omega) hi) (fun i hi => by
      have := two i (by omega); rw [abs_le, Nat.add_zero]; push_cast; omega) (by norm_num) s e2 fun j hj => by rw [es j hj, (h1 j hj).2.1]; simp)
    fun t ⟨t1, t2⟩ => ?_
  refine spec_bind (second_spec v hL hv two l1 sc h1' hs (back t) ⟨by rw [e3]; simp [h0], fun j hj => ?_⟩ w' (by rw [hw']; exact hw.trans hs))
    fun ⟨g2, w2⟩ ⟨h2, h3⟩ => ?_
  · rw [e3, Basics.vec_setSlice_val, get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega),
      get_setSlice _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left, t2 j hj, es j hj,
      (h1 j hj).2.1, gram_succ X ρ.l 0]
    exact ⟨(h1 j hj).1, by simp [gram], (h1 j hj).2.2⟩
  step as ⟨r, hr⟩
  step as ⟨s, hs⟩
  step as ⟨c, hc⟩
  refine ⟨⟨hr ▸ h, hX, h2, h3⟩, ?_⟩
  refine (Array.eq_iff _ _).2 ?_
  rw [hc, hs]; simp [part]
end Refine.RimeEarned.FixedSet.Check
