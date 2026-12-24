import Refine.RimeEarned.Proof.Spectrum.Words
import Refine.Mldsa.Proof.Scalar
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Math.Samples
/-! # The terms and the places of a sample -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Samples
open Basics Drawn
theorem byte_at (b : List U8) {i : ℕ} (h : i < b.length) : (bytes b).drop i = byte b[i]! :: (bytes b).drop (i + 1) := by
  have hl : i < (bytes b).length := by simpa using h
  rw [List.drop_eq_getElem_cons hl, getElem!_pos b i h]; simp [bytes]
theorem scan_spec (b : Slice U8) {n : ℕ} (hn : b.val.length = n) (a last : Usize) : samples.scan b a last ⦃ r => a.val ≤ r.val ∧
    r.val ≤ max a.val n ∧ (r.val < n → (b.val[r.val]!).val ≤ last.val) ∧ upTo last.val ((bytes b.val).drop a.val) =
      if r.val < n then some ((b.val[r.val]!).val, (bytes b.val).drop (r.val + 1)) else none ⦄ := by
  subst hn
  have := b.property
  unfold samples.scan samples.scan_loop
  refine loop.spec_decr_nat (fun x : Usize => b.val.length - x.val) (fun x => a.val ≤ x.val ∧ x.val ≤ max a.val b.val.length ∧
    upTo last.val ((bytes b.val).drop a.val) = upTo last.val ((bytes b.val).drop x.val)) _ _ _ ?_ ⟨le_rfl, le_max_left .., rfl⟩
  rintro x ⟨h1, h2, h3⟩
  unfold samples.scan_loop.body
  dsimp only
  split
  · next c =>
    have c : x.val < b.val.length := by simpa using c
    refine spec_bind (slice_index b x c) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    split
    · next d =>
      have d : last.val < u.val := by simpa using d
      step as ⟨y, hy⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [h3, byte_at _ c, hy, upTo, upTo, List.dropWhile_cons, if_pos (by simpa [← hu] using d)]
    · next d =>
      have d : u.val ≤ last.val := by simpa using d
      refine (spec_ok _).2 ⟨h1, h2, fun _ => hu ▸ d, ?_⟩
      rw [h3, byte_at _ c, if_pos c, upTo, List.dropWhile_cons, if_neg (by simpa [← hu] using d)]; rfl
  · next c =>
    have c : ¬ x.val < b.val.length := by simpa using c
    refine (spec_ok _).2 ⟨h1, h2, fun d => absurd d c, ?_⟩
    rw [h3, if_neg c, List.drop_of_length_le (by simp; omega)]; rfl

/-! ## The terms -/
theorem terms_loop_spec (b : Array U8 136#usize) (t : Usize) (ht : t.val ≤ 64) :
    samples.terms_loop ⟨0#usize, t⟩ b t (Array.repeat 256#usize 0#i16) 8#usize ⦃ r => Stands 136 (bytes b.val)
      (((List.range' 0 t.val).foldlM (termStep t.val (bytes b.val)) (.replicate _ 0)).run ((bytes b.val).drop 8))
      r.2.val fun z => Ternary t.val z ∧ ∀ i < 256, (r.1.val[i]!).val = co z i ⦄ := by
  have := usize_big
  have c0 : ∀ i < 256, ((Array.repeat 256#usize 0#i16).val[i]!).val = co (.replicate _ 0) i := fun i hi => by
    rw [Word.repeat_at _ _ (by simpa using hi), co_zero i hi]; rfl
  unfold samples.terms_loop
  refine index_loop _ (fun k (x : Array I16 256#usize × Usize) => x.2.val ≤ 136 + k ∧ Stands 136 (bytes b.val)
    (((List.range' 0 k).foldlM (termStep t.val (bytes b.val)) (.replicate _ 0)).run ((bytes b.val).drop 8)) x.2.val
      fun z => Partly t.val k z ∧ ∀ i < 256, (x.1.val[i]!).val = co z i) _ _ _ _ (by simp) ⟨by simp, by simp, rfl, .zero, c0⟩ ?_ ?_
  · rintro n it it' ⟨c, a⟩ hn e ⟨h1, h2⟩
    have hn : n.val < t.val := hn
    dsimp only at h1 h2
    unfold samples.terms_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i0, hi0⟩
    step as ⟨i, hi⟩
    rw [hi0] at hi
    refine spec_bind (scan_spec b.to_slice (n := 136) (by simp) a i) fun r ⟨r1, r2, r3, r4⟩ => ?_
    rw [hi, Array.val_to_slice] at r3 r4
    split
    · next d =>
      have d : r.val < 136 := d
      obtain ⟨z, ez, pz, hz⟩ := h2.some (by omega)
      have := r3 d
      simp only [bind_assoc]
      refine spec_bind (array_index b r d) fun u hu => ?_
      have ej : (core.convert.num.FromUsizeU8.from u).val = (b.val[r.val]!).val := by rw [← hu]; simp
      generalize core.convert.num.FromUsizeU8.from u = j at ej
      step as ⟨i2, h2'⟩
      refine spec_bind (array_index c i2 (by simp; omega)) fun v hv => ?_
      step as ⟨i3', h3'⟩
      step as ⟨i3, h3⟩
      rw [h3'] at h3
      step as ⟨c2, h4⟩
      step as ⟨i4, h5⟩
      refine spec_bind (array_index b i4 (by simp; omega)) fun w hw => ?_
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      have h8 : (i7 &&& 1#u8).val = w.val / 2 ^ (n.val % 8) % 2 := by
        rw [Scalar.and_low (k := 1) rfl, h7, h6, Nat.shiftRight_eq_div_pow, pow_one]
      have h9 : (UScalar.hcast .I16 (i7 &&& 1#u8)).val = (w.val / 2 ^ (n.val % 8) % 2 : ℕ) := by
        rw [UScalar.hcast_val_eq, h8]; show Int.bmod _ (2 ^ 16) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
      generalize UScalar.hcast .I16 (i7 &&& 1#u8) = i9 at h9
      step as ⟨i10, h10⟩
      step as ⟨i11, h11⟩
      step as ⟨i13, h13'⟩
      step as ⟨c3, h12⟩
      step as ⟨a2, h13⟩
      have eb : (bytes b.val)[n.val / 8]!.val = w.val := by
        rw [hw, h5, getElem!_pos _ _ (by simp; omega), getElem!_pos b.val _ (by simp; omega)]; simp [bytes]
      have es : i11.val = if (bytesToBits (bytes b.val))[n.val]! then -1 else 1 := by
        rw [bit_at _ _ (by simp; omega), eb]; split_ifs with q <;> simp only [decide_eq_true_eq] at q <;> omega
      refine ⟨_, rfl, by dsimp only; omega, ?_⟩
      rw [fold_succ, ez, Option.bind_some, zero_add, termStep, StateT.run_bind]
      dsimp only [StateT.run]
      rw [r4, if_pos d, h13]
      refine ⟨by omega, rfl, pz.step ⟨hn, ht⟩ (by dsimp only; omega) (by split_ifs <;> simp), fun k hk => ?_⟩
      dsimp only
      rw [co_set _ _ _ hk, co_set _ _ _ hk, h12, h4, Array.set_val_eq, Array.set_val_eq, lset _ _ _ _ (by simp; omega),
        lset _ _ _ _ (by simp; omega), h13', ej, h3]
      split_ifs with p q <;> first | (rw [es]; simp [*]; done) | skip
      · rw [hv, h2', ej, hz _ (by omega)]
      · exact hz k hk
    · next d =>
      have d : ¬ r.val < 136 := d
      simp only [bind_tc_ok]
      refine spec_bind (Usize.add_spec (x := r) (y := 1#usize) (by have := usize_big; simp; omega)) fun a2 h13 => ?_
      have h13 : a2.val = r.val + 1 := h13
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
      rw [fold_succ]
      refine h2.fail (by dsimp only; omega) fun y => ?_
      rw [zero_add, termStep, StateT.run_bind]
      dsimp only [StateT.run]
      rw [r4, if_neg d]; rfl
  · rintro it it' ⟨c, a⟩ e ⟨h1, h2⟩
    unfold samples.terms_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    exact h2.mono fun z hz => ⟨⟨hz.1.1, hz.1.2.2⟩, hz.2⟩
theorem terms_spec (b : Array U8 136#usize) (t : Usize) (ht : t.val ≤ 64) : samples.terms b t
    ⦃ (Option.Rel (fun c z => Ternary t.val z ∧ ∀ i < 256, (c.val[i]!).val = co z i) · (terms t.val (bytes b.val))) ⦄ := by
  unfold samples.terms
  refine spec_bind (terms_loop_spec b t ht) fun ⟨c, a⟩ h => ?_
  rw [terms_eq]
  show (if a ≤ 136#usize then _ else _) ⦃ _ ⦄
  split
  · next d =>
    obtain ⟨z, e, hz⟩ := h.some d
    rw [e, spec_ok]; exact .some hz
  · next d => rw [h.none d, spec_ok]; exact .none

/-! ## The places -/
theorem read_set_spec (b : Slice U8) (hb : b.val.length = 408) (a : Usize) (ha : a.val ≤ 2 ^ 20) (set : Slice U8) {m : ℕ}
    (hm : set.val.length = m) (h256 : m ≤ 256) :
    samples.read_set b a set ⦃ r s => s.val.length = m ∧ a.val ≤ r.val ∧ r.val ≤ max a.val 408 + m ∧ (a.val ≤ 408 → Stands 408 (bytes b.val)
      (((List.range' (256 - m) m).foldlM setStep []).run ((bytes b.val).drop a.val)) r.val
        fun I => nats s.val = I ∧ I.Nodup ∧ ∀ y ∈ I, y < 256) ⦄ := by
  have t0 : ∀ y < 256, ((Array.repeat 256#usize false).val[y]! = true ↔ y ∈ ([] : List ℕ)) := fun y hy => by
    rw [Word.repeat_at _ _ (by simpa using hy)]; simp
  have lm : (Slice.len set).val = m := by rw [← hm]; simp
  have lb : (Slice.len b).val = 408 := by rw [← hb]; simp
  unfold samples.read_set samples.read_set_loop
  refine index_loop _ (fun k (x : Usize × Slice U8 × Array Bool 256#usize) => x.2.1.val.length = m ∧ a.val ≤ x.1.val ∧
    x.1.val ≤ max a.val 408 + k ∧ (a.val ≤ 408 → Stands 408 (bytes b.val)
      (((List.range' (256 - m) k).foldlM setStep []).run ((bytes b.val).drop a.val)) x.1.val fun I => I.length = k ∧
        (∀ n < k, (x.2.1.val[n]!).val = I[n]!) ∧ (∀ y < 256, (x.2.2.val[y]! = true ↔ y ∈ I)) ∧ I.Nodup ∧ ∀ y ∈ I, y < 256 - m + k))
    _ _ _ _ (by simp) ⟨hm, le_rfl, by simp, fun h => ⟨h, rfl, rfl, by simp, t0, by simp, by simp⟩⟩ ?_ ?_
  · rintro n it it' ⟨c, s, t⟩ hn e ⟨h0, h1, h2, h3⟩
    rw [lm] at hn
    dsimp only at h0 h1 h2 h3
    have := usize_big
    unfold samples.read_set_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hi1 : i1.val = 256 - m + n.val := by rw [hi1, hi, lm]
    refine spec_bind (scan_spec b hb c i1) fun r ⟨r1, r2, r3, r4⟩ => ?_
    rw [hi1] at r3 r4
    split
    · next d =>
      have d : r.val < 408 := lb ▸ d
      obtain ⟨I, eI, l1, l2, l3, l4, l5⟩ := (h3 (by omega)).some (by omega)
      have := r3 d
      simp only [bind_assoc, lift, bind_tc_ok]
      refine spec_bind (slice_index b r (by omega)) fun u hu => ?_
      have ej : (core.convert.num.FromUsizeU8.from u).val = (b.val[r.val]!).val := by rw [← hu]; simp
      generalize core.convert.num.FromUsizeU8.from u = j at ej
      refine spec_bind (array_index t j (by simp; omega)) fun v hv => ?_
      refine spec_bind (Pₘ := fun w => w.val = if j.val ∈ I then 256 - m + n.val else j.val) ?_ fun w hw => ?_
      · have := l3 j.val (by omega)
        split
        · next q => rw [spec_ok, if_pos (this.1 (hv ▸ q)), hi1]
        · next q => rw [spec_ok, if_neg fun c => q (hv ▸ this.2 c)]
      have w1 : w.val ≤ 256 - m + n.val := by rw [hw]; split_ifs <;> omega
      have w2 : w.val ∉ I := by
        rw [hw]; split_ifs with q
        · exact fun c => absurd (l5 _ c) (lt_irrefl _)
        · exact q
      step as ⟨t', ht'⟩
      step as ⟨s', hs'⟩
      step as ⟨a2, h13⟩
      refine ⟨_, rfl, by simp [hs', h0], by dsimp only; omega, by dsimp only; omega, fun _ => ?_⟩
      rw [fold_succ, eI, Option.bind_some, setStep, StateT.run_bind]
      dsimp only [StateT.run]
      rw [r4, if_pos d, h13, ← ej]
      refine ⟨by omega, rfl, ?_⟩
      change (fun I : List ℕ => _) (I ++ [if j.val ∈ I then 256 - m + n.val else j.val])
      rw [← hw]
      refine ⟨by simp [l1], fun k hk => ?_, fun y hy => ?_, ?_, fun y hy => ?_⟩
      · rw [hs', Slice.set_val_eq, lset _ _ _ _ (by omega), get_append, l1]
        split_ifs with p q <;> first | omega | skip
        · rw [p, Nat.sub_self, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
        · exact l2 k ‹_›
      · rw [ht', Array.set_val_eq, lset _ _ _ _ (by simp; omega), List.mem_append, List.mem_singleton]
        split_ifs with p
        · simp [p]
        · rw [l3 y hy]; simp [p]
      · exact List.Nodup.append l4 (by simp) (by simpa using w2)
      · rcases List.mem_append.1 hy with p | p
        · have := l5 y p; omega
        · rw [List.mem_singleton.1 p]; omega
    · next d =>
      have d : ¬ r.val < 408 := lb ▸ d
      simp only [bind_tc_ok]
      refine spec_bind (Usize.add_spec (x := r) (y := 1#usize) (by simp; omega)) fun a2 h13 => ?_
      have h13 : a2.val = r.val + 1 := h13
      refine (spec_ok _).2 ⟨_, rfl, h0, by dsimp only; omega, by dsimp only; omega, fun q => ?_⟩
      rw [fold_succ]
      refine (h3 q).fail (by dsimp only; omega) fun y => ?_
      rw [setStep, StateT.run_bind]
      dsimp only [StateT.run]
      rw [r4, if_neg d]; rfl
  · rintro it it' ⟨c, s, t⟩ e ⟨h0, h1, h2, h3⟩
    rw [lm] at h2 h3
    unfold samples.read_set_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h0, h1, h2, fun q => (h3 q).mono fun I ⟨l1, l2, _, l4, l5⟩ => ⟨?_, l4, fun y hy => ?_⟩⟩
    · have h0 : s.val.length = m := h0
      refine List.ext_getElem (by simp [h0, l1]) fun i p1 p2 => ?_
      have := l2 i (l1 ▸ p2)
      rw [getElem!_pos I i p2, getElem!_pos s.val i (by omega)] at this
      simpa [nats] using this
    · have := l5 y hy; omega
theorem read_sets_loop_spec (b : Array U8 408#usize) {m : Usize} (em : x.m = m) (hm : m.val ≤ 41) (K : Usize) (hK : K.val ≤ 7)
    (sets : Array U8 287#usize) : samples.read_sets_loop1 x ⟨0#usize, K⟩ b sets 0#usize ⦃ r => Stands 408 (bytes b.val)
      (((List.range' 1 K.val).mapM (rowSet m.val)).run (bytes b.val)) r.2.val
        fun L => L.flatten = placesOf m.val K.val r.1.val ∧ L.flatten.Nodup ∧ ∀ y ∈ L.flatten, 256 ≤ y ∧ y < 256 * (K.val + 1) ⦄ := by
  unfold samples.read_sets_loop1
  refine index_loop _ (fun k (x : Array U8 287#usize × Usize) => x.2.val ≤ 408 + 41 * k ∧ Stands 408 (bytes b.val)
      (((List.range' 1 k).mapM (rowSet m.val)).run (bytes b.val)) x.2.val
        fun L => L.flatten = placesOf m.val k x.1.val ∧ L.flatten.Nodup ∧ ∀ y ∈ L.flatten, 256 ≤ y ∧ y < 256 * (k + 1))
    _ _ _ _ (by simp) ⟨by simp, by simp, rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro n it it' ⟨s, c⟩ hn e ⟨h2, h3⟩
    have hn : n.val < 7 := hn.trans_le hK
    dsimp only at h2 h3
    have := usize_big
    have b1 : m.val * (n.val + 1) ≤ 41 * 7 := Nat.mul_le_mul hm hn
    have b2 : m.val * (n.val + 1) = m.val * n.val + m.val := by ring
    unfold samples.read_sets_loop1.body
    simp only [e, bind_tc_ok, lift, em]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hi1] at hi2
    step as ⟨t, back, e1, e2, e3⟩
    refine spec_bind (read_set_spec b.to_slice (by simp) c (by omega) t (m := m.val) (e2.trans (by omega)) (by omega))
      fun ⟨r, t'⟩ ⟨r0, r1, r2, r3⟩ => (spec_ok _).2 ⟨_, rfl, by dsimp only at *; omega, ?_⟩
    dsimp only at r0 r1 r2 r3 e3 ⊢
    rw [Array.val_to_slice] at r3
    rw [List.range'_concat, List.mapM_append, StateT.run_bind, one_mul, add_comm 1 n.val]
    generalize StateT.run (List.mapM (rowSet m.val) _) _ = o at h3 ⊢
    rcases o with _ | ⟨L, z⟩
    · exact (show 408 < c.val from h3).trans_le r1
    obtain ⟨p1, rfl, p2, p3, p4⟩ : c.val ≤ 408 ∧ z = _ ∧ L.flatten = _ ∧ _ ∧ _ := h3
    have r3 := r3 p1
    simp only [List.mapM_cons, List.mapM_nil, rowSet, Option.bind_eq_bind, Option.bind_some, StateT.run_bind, StateT.run_map,
      bind_assoc, pure_bind, bind_map_left]
    generalize StateT.run (List.foldlM setStep _ _) _ = o at r3 ⊢
    rcases o with _ | ⟨I, z⟩
    · exact r3
    obtain ⟨u1, rfl, u2, u3, u4⟩ : r.val ≤ 408 ∧ z = _ ∧ nats t'.val = I ∧ _ ∧ _ := r3
    have ls : s.val.length = 287 := by simp
    refine ⟨u1, rfl, ?_⟩
    change (fun L : List (List ℕ) => _) (L ++ [I.map (256 * (n.val + 1) + ·)])
    simp only [List.flatten_append, List.flatten_singleton]
    refine ⟨?_, List.Nodup.append p3 (u3.map fun _ _ h => Nat.add_left_cancel h) fun y y1 y2 => ?_, fun y hy => ?_⟩
    · rw [p2, placesOf, placesOf, List.range_succ, List.flatMap_append, List.flatMap_singleton, e3, hi]
      congr 1
      · refine List.flatMap_congr fun j hj => List.map_congr_left fun k hk => ?_
        have : m.val * (j + 1) ≤ m.val * n.val := Nat.mul_le_mul_left _ (List.mem_range.1 hj)
        have := List.mem_range.1 hk
        rw [get_setSlice _ _ _ _ (by omega), if_neg (by rw [Nat.mul_succ] at *; omega)]
      · rw [← u2]
        refine List.ext_getElem (by simp [r0]) fun k k1 k2 => ?_
        have hk : k < m.val := by simpa using k2
        simp only [List.getElem_map, List.getElem_range, nats]
        rw [get_setSlice _ _ _ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, getElem!_pos]
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 y2
      have := p4 _ y1; omega
    · rcases List.mem_append.1 hy with p | p
      · have := p4 y p; omega
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 p
        have := u4 w hw; omega
  · rintro it it' ⟨s, c⟩ e ⟨-, h3⟩
    unfold samples.read_sets_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem joined_spec (v : Slice (Array U8 136#usize)) (hv : v.val.length = 3) (z : Array U8 408#usize) :
    samples.read_sets_loop0 ⟨0#usize, 3#usize⟩ v z ⦃ b => b.val = (List.range 3).flatMap fun a => (v.val[a]!).val ⦄ := by
  have := usize_big
  unfold samples.read_sets_loop0
  refine index_loop _ (fun k (b : Array U8 408#usize) => b.val.take (136 * k) = (List.range k).flatMap fun a => (v.val[a]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' s hn e h
    have hn : n.val < 3 := hn
    have ls : s.val.length = 408 := by simp
    unfold samples.read_sets_loop0.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨t, back, e1, e2, e3⟩
    refine spec_bind (slice_index v n (by omega)) fun a ha => ?_
    have la : a.val.length = 136 := by simp
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ t a.to_slice (e2.trans (by simp; omega))) fun s2 h2 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← h, ← ha, e3, h2, Array.val_to_slice, hi,
      setSlice_eq _ _ _ (by omega), List.take_left' (by simp; omega)]
  · rintro it it' s e h
    unfold samples.read_sets_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem read_sets_spec (h : IsRow x ρ) (v : Slice (Array U8 136#usize)) (hv : v.val.length = 3) : samples.read_sets x v ⦃ (Option.Rel
    (fun s I => I = placesOf ρ.m (ρ.k - 1) s.val ∧ I.Nodup ∧ ∀ p ∈ I, 256 ≤ p ∧ p < ρ.nP) ·
      (sets ρ ((List.range 3).flatMap fun a => bytes (v.val[a]!).val))) ⦄ := by
  have := h.sizes.m; have := h.sizes.k; have := h.m
  unfold samples.read_sets
  refine spec_bind (joined_spec v hv _) fun b eb => spec_bind (scored_spec h) fun K eK => ?_
  refine spec_bind (read_sets_loop_spec b rfl (by omega) K (by omega) _) fun ⟨w, a⟩ r => ?_
  have eb : ((List.range 3).flatMap fun a => bytes (v.val[a]!).val) = bytes b.val := by rw [eb, bytes, List.map_flatMap]; rfl
  rw [eK, h.m, show 256 * (ρ.k - 1 + 1) = ρ.nP by have := h.sizes.nP; omega] at r
  rw [sets_eq, eb]
  show (if a ≤ 408#usize then _ else _) ⦃ _ ⦄
  split
  · next d =>
    obtain ⟨z, e, hz⟩ := r.some d
    rw [e, spec_ok]; exact .some hz
  · next d => rw [r.none d, spec_ok]; exact .none
end Samples
end Refine.RimeEarned
