import Refine.Frazil.Statement.Families
import Refine.Frazil.Proof.Profile
import Refine.SeedEngine.Proof.Keys.Sort
/-! # The two coverings -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open seed_engine.family (Family)

/-! ## Maps on holders -/
/-- The last y under k with b y = a modulo 23, or 23. -/
def overTo (a b : ℕ) : ℕ → ℕ
  | 0 => 23
  | k + 1 => if b ≠ 0 ∧ b * k % 23 = a then k else overTo a b k
theorem over_spec (a b : Usize) (hb : b.val < 23) : families.over a b ⦃ r => r.val = overTo a.val b.val 23 ⦄ := by
  have := usize_big
  unfold families.over families.over_loop
  refine index_loop _ (fun k (x : Usize) => x.val = overTo a.val b.val k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro y it it' x hy e hx
    have hy : y.val < 23 := hy
    have m : b.val * y.val ≤ 23 * 23 := Nat.mul_le_mul hb.le hy.le
    simp only [families.over_loop.body, e, bind_tc_ok]
    split
    · step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [overTo, if_pos ⟨by scalar_tac, by scalar_tac⟩]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [overTo, if_neg fun c => by scalar_tac]; exact hx⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [overTo, if_neg fun c => by scalar_tac]; exact hx⟩
  · intro it it' x e hx
    simp only [families.over_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
def moebiusAt (a b c d x : ℕ) : ℕ := if x < 23 then overTo ((a * x + b) % 23) ((c * x + d) % 23) 23 else if x = 23 then overTo a c 23 else 24
theorem moebius_spec (a b c d : Usize) (ha : a.val < 23) (hb : b.val < 23) (hc : c.val < 23) (hd : d.val < 23) :
    families.moebius a b c d ⦃ r => nats r.val = (List.range 25).map (moebiusAt a.val b.val c.val d.val) ⦄ := by
  have := usize_big
  unfold families.moebius families.moebius_loop
  step with alloc.vec.from_elem_spec core.clone.CloneUsize 24#usize 25#usize rfl as ⟨z, hz⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range 25).map fun x =>
    if x < k then moebiusAt a.val b.val c.val d.val x else 24) _ _ _ _ (by simp) (by rw [hz]; rfl) ?_ ?_
  · intro x it it' v hx e hv
    have hx : x.val < 24 := hx
    have lv : v.val.length = 25 := by rw [← nats_length, hv]; simp
    have fin : ∀ i : Usize, i.val = moebiusAt a.val b.val c.val d.val x.val → nats (v.val.set x.val i) = (List.range 25).map fun y =>
        if y < x.val + 1 then moebiusAt a.val b.val c.val d.val y else 24 := fun i hi => by
      rw [nats, List.map_set, ← nats, hv]
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      rw [List.getElem_set]
      simp only [List.getElem_map, List.getElem_range]
      by_cases q : x.val = j
      · subst q; simp [hi]
      · rw [if_neg q]; exact if_congr (by omega) rfl rfl
    simp only [families.moebius_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have m1 : a.val * x.val ≤ 23 * 24 := Nat.mul_le_mul ha.le hx.le
      have m2 : c.val * x.val ≤ 23 * 24 := Nat.mul_le_mul hc.le hx.le
      simp only [bind_assoc]
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step with over_spec i2 i5 (by scalar_tac) as ⟨r, hr⟩
      step as ⟨_, back, _, hb⟩
      exact ⟨_, rfl, by rw [hb, alloc.vec.Vec.set_val_eq]; exact fin r (by rw [hr, h2, h1, hi, h5, h4, h3, moebiusAt, if_pos (by scalar_tac)])⟩
    · simp only [bind_tc_ok, uncurry_apply_pair]
      step with over_spec a c hc as ⟨r, hr⟩
      step as ⟨_, back, _, hb⟩
      exact ⟨_, rfl, by
        rw [hb, alloc.vec.Vec.set_val_eq]; exact fin r (by rw [hr, moebiusAt, if_neg (by scalar_tac), if_pos (by scalar_tac)])⟩
  · intro it it' v e hv
    simp only [families.moebius_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hv.trans (List.map_congr_left fun x hx => ?_)⟩
    have := List.mem_range.1 hx
    split_ifs with q
    · rfl
    · rw [moebiusAt, if_neg (by scalar_tac), if_neg (by scalar_tac)]
theorem moves_eq : moves.map (List.range 25).map = [(List.range 25).map (moebiusAt 1 1 0 1), (List.range 25).map (moebiusAt 2 0 0 1),
    (List.range 25).map (moebiusAt 0 22 1 0)] := by decide +kernel
theorem moves_lt : ∀ g ∈ moves, ∀ x < 25, g x < 25 := by decide +kernel

/-! ## Images -/
theorem testBit_image (g : ℕ → ℕ) (U j : ℕ) : (imageOf g U).testBit j = decide (∃ x ∈ members U, g x = j) := by
  rw [imageOf, testBit_sum]; simp
theorem member_lt {U n x : ℕ} (hU : U < 2 ^ n) (h : x ∈ members U) : x < n := rising_lt hU (by rwa [← List.mem_toFinset, rising_toFinset])
theorem image_lt {g} (hg : g ∈ moves) {U : ℕ} (hU : U < 2 ^ 25) : imageOf g U < 2 ^ 25 := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  rw [testBit_image, decide_eq_false_iff_not]
  rintro ⟨x, hx, rfl⟩
  exact absurd (moves_lt g hg x (member_lt hU hx)) (by omega)
theorem orbit_lt {U : ℕ} (h : Orbit U) : U < 2 ^ 25 := by
  induction h with
  | base U h => revert U; decide
  | move g U hg _ ih => exact image_lt hg ih
theorem image_spec (U : U32) (m : Slice Usize) {g} (hg : g ∈ moves) (hm : nats m.val = (List.range 25).map g) (hU : U.val < 2 ^ 25) :
    families.image U m ⦃ r => r.val = imageOf g U.val ⦄ := by
  have lm : m.val.length = 25 := by rw [← nats_length, hm]; simp
  unfold families.image families.image_loop
  step as ⟨l, hl⟩
  refine index_loop _ (fun k (x : U32) => ∀ j, x.val.testBit j = decide (∃ y ∈ (rising U.val).take k, g y = j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    have li : i.val < (rising U.val).length := by rwa [← hl, nats_length]
    simp only [families.image_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have ey : y.val = (rising U.val)[i.val] := by simp only [← hl, hy, nats, List.getElem_map]
    have y25 : y.val < 25 := ey ▸ rising_lt hU (List.getElem_mem _)
    step as ⟨z, hz⟩
    have ez : z.val = g y.val := by
      have := congrArg (·[y.val]?) hm
      simpa [nats, List.getElem?_eq_getElem (show y.val < m.val.length by omega), ← hz, y25] using this
    have z25 := moves_lt g hg _ y25
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ z.val := by
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two (by omega : z.val < 32)).trans_le (by simp [U32.size, U32.numBits])
    step as ⟨o, ho⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [ho, UScalar.val_or, Nat.testBit_or, hx, hb, Nat.testBit_two_pow, ← Bool.decide_or, decide_eq_decide,
      List.take_succ_eq_append_getElem li, ← ey, ez]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · intro it it' x e hx
    simp only [families.image_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [hx, testBit_image, List.take_of_length_le (by rw [← hl, nats_length]; simp), ← rising_toFinset]
    simp only [List.mem_toFinset]

/-! ## The list of images -/
/-- The marks name the sets of the list, which has no repeat and lies in the orbit. -/
structure Marked (seen : List U64) (out : List U32) : Prop where
  len : seen.length = 2 ^ 19
  marks : ∀ U < 2 ^ 25, (seen[U / 64]!).val.testBit (U % 64) ↔ U ∈ nats out
  once : (nats out).Nodup
  orbit : ∀ U ∈ nats out, Orbit U
theorem Marked.le {seen out} (h : Marked seen out) : out.length ≤ 2 ^ 25 := by
  rw [← nats_length, ← List.toFinset_card_of_nodup h.once, ← Finset.card_range (2 ^ 25)]
  exact Finset.card_le_card fun U hU => Finset.mem_range.2 (orbit_lt (h.orbit U (List.mem_toFinset.1 hU)))
theorem enter_spec (U : U32) (seen : Slice U64) (out : alloc.vec.Vec U32) (h : Marked seen.val out.val) (hU : Orbit U.val) :
    families.enter U seen out ⦃ s o => Marked s.val o.val ∧ out.val <+: o.val ∧ U.val ∈ nats o.val ⦄ := by
  have := usize_big
  have lt := orbit_lt hU
  have := h.len
  have := h.le
  have c : (UScalar.cast .Usize U).val = U.val := by scalar_tac
  unfold families.enter
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  step as ⟨k, hk⟩
  step as ⟨a, ha⟩
  have ew : w = seen.val[U.val / 64]! := by rw [hw, getElem!_pos seen.val _ (by omega)]; congr 1; scalar_tac
  have bit : (a &&& 1#u64).val = (w.val.testBit (U.val % 64)).toNat := by
    rw [UScalar.val_and, ha, hk]
    show w.val >>> (U.val % 64) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  split <;> rename_i z
  · have new : U.val ∉ nats out.val := fun m => by
      have := (h.marks _ lt).2 m
      rw [← ew] at this; rw [z, this] at bit; cases bit
    step as ⟨k', hk'⟩
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ (U.val % 64) := by
      rw [hb, hk', Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt _ (by decide : 0 < 64))).trans_le (by simp [U64.size, U64.numBits])
    step as ⟨i', hi'⟩
    step as ⟨w', hw'⟩
    have ew' : w' = seen.val[U.val / 64]! := by rw [hw', getElem!_pos seen.val _ (by omega)]; congr 1; scalar_tac
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    have eo : nats o.val = nats out.val ++ [U.val] := by rw [ho, nats_append]; rfl
    have es : s.val = seen.val.set (U.val / 64) (w' ||| b) := by rw [hs, Slice.set_val_eq]; congr 1; scalar_tac
    refine ⟨⟨by rw [es, List.length_set, h.len], fun V hV => ?_, ?_, fun V hV => ?_⟩, ho ▸ List.prefix_append .., by simp [eo]⟩
    · rw [eo, List.mem_append, ← h.marks V hV, List.mem_singleton, es]
      by_cases q : U.val / 64 = V / 64
      · rw [← q, getElem!_pos (seen.val.set _ _) _ (by rw [List.length_set]; omega), List.getElem_set_self, UScalar.val_or, Nat.testBit_or, hb,
          Nat.testBit_two_pow, ew']
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact or_congr_right (by omega)
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne q, ← List.getElem!_eq_getElem?_getD]
        exact (or_iff_left fun c => q (by rw [c])).symm
    · rw [eo]; exact List.nodup_append.2 ⟨h.once, by simp, fun x hx y hy c => new (by rwa [← List.eq_of_mem_singleton hy, ← c])⟩
    · rw [eo] at hV
      exact (List.mem_append.1 hV).elim (h.orbit V) fun c => List.eq_of_mem_singleton c ▸ hU
  · refine (spec_ok _).2 ⟨h, List.prefix_refl _, (h.marks _ lt).1 ?_⟩
    rw [← ew]
    cases q : w.val.testBit (U.val % 64)
    · exact absurd (UScalar.eq_of_val_eq (by rw [bit, q]; rfl)) z
    · rfl
theorem nats_prefix {a b : List U32} (h : a <+: b) {U : ℕ} (m : U ∈ nats a) : U ∈ nats b := (h.map _).subset m
theorem orbits_spec : families.orbits ⦃ r => nats r.val = (List.range (2 ^ 25)).filter Orbit ⦄ := by
  have big := usize_big
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  obtain ⟨g0, g1, g2, eg⟩ : ∃ g0 g1 g2, moves = [g0, g1, g2] := ⟨_, _, _, rfl⟩
  have em := moves_eq
  rw [eg] at em
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at em
  have m0 : g0 ∈ moves := by simp [eg]
  have m1 : g1 ∈ moves := by simp [eg]
  have m2 : g2 ∈ moves := by simp [eg]
  unfold families.orbits
  step with moebius_spec 1#usize 1#usize 0#usize 1#usize (by simp) (by simp) (by simp) (by simp) as ⟨v0, h0⟩
  step with moebius_spec 2#usize 0#usize 0#usize 1#usize (by simp) (by simp) (by simp) (by simp) as ⟨v1, h1⟩
  step with moebius_spec 0#usize 22#usize 1#usize 0#usize (by simp) (by simp) (by simp) (by simp) as ⟨v2, h2⟩
  replace h0 : nats v0.deref.val = (List.range 25).map g0 := by rw [deref_val]; exact h0.trans em.1.symm
  replace h1 : nats v1.deref.val = (List.range 25).map g1 := by rw [deref_val]; exact h1.trans em.2.1.symm
  replace h2 : nats v2.deref.val = (List.range 25).map g2 := by rw [deref_val]; exact h2.trans em.2.2.symm
  step as ⟨n, hn⟩
  have hn : n.val = 2 ^ 19 := by rw [hn, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨z, hz⟩
  simp only [lift, bind_tc_ok]
  have ten : nats families.TEN.val = [0x1bf5, 0x1ddb, 0x1e77, 0x1fa7, 0x2edd, 0x3797, 0x3eab, 0x67b3, 0x875f, 0x10014bf, 0x100159f] := by
    unfold families.TEN; rfl
  have first : families.orbits_loop0 ⟨0#usize, families.TEN.to_slice.len⟩ z (alloc.vec.Vec.new U32) ⦃ s o =>
      Marked s.val o.val ∧ ∀ U ∈ nats families.TEN.val, U ∈ nats o.val ⦄ := by
    unfold families.orbits_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) => Marked x.1.val x.2.val ∧
      ∀ U ∈ nats (families.TEN.val.take k), U ∈ nats x.2.val) _ _ _ _ (by simp) ⟨⟨by rw [hz, List.length_replicate]; exact hn, fun U hU => ?_, by simp [nats], by simp [nats]⟩, by simp [nats]⟩ ?_ ?_
    · rw [hz, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; simp [nats]
    · rintro i it it' ⟨s, o⟩ hi e ⟨a, b⟩
      have hi : i.val < families.TEN.val.length := by simpa using hi
      simp only [families.orbits_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      step as ⟨U, hU⟩
      step with enter_spec U s.slice o a (.base _ (ten ▸ List.mem_map.2 ⟨U, hU ▸ List.getElem_mem _, rfl⟩)) as ⟨s', o', a', p', m'⟩
      refine ⟨_, rfl, a', fun V hV => ?_⟩
      rw [List.take_succ_eq_append_getElem hi, nats_append, List.mem_append, ← hU] at hV
      exact hV.elim (fun c => nats_prefix p' (b V c)) fun c => List.eq_of_mem_singleton c ▸ m'
    · rintro it it' ⟨s, o⟩ e ⟨a, b⟩
      simp only [families.orbits_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a, by rwa [List.take_of_length_le (by simp)] at b⟩
  step with first as ⟨s, o, a, b⟩
  have second : families.orbits_loop1 (Array.make 3#usize [v0, v1, v2]) s o 0#usize ⦃ r =>
      (nats r.val).Nodup ∧ ∀ U, U ∈ nats r.val ↔ Orbit U ⦄ := by
    unfold families.orbits_loop1
    refine loop.spec_decr_nat (fun x => 2 ^ 25 - x.2.2.val) (fun x => Marked x.1.val x.2.1.val ∧ x.2.2.val ≤ x.2.1.val.length ∧
      (∀ U ∈ nats families.TEN.val, U ∈ nats x.2.1.val) ∧
      ∀ U ∈ nats (x.2.1.val.take x.2.2.val), ∀ g ∈ moves, imageOf g U ∈ nats x.2.1.val) _ _ _ ?_ ⟨a, by simp, b, by simp [nats]⟩
    rintro ⟨s, o, d⟩ ⟨a, le, b, c⟩
    dsimp only at a le b c
    have most := a.le
    unfold families.orbits_loop1.body
    dsimp only
    split
    · have lt : d.val < o.val.length := by scalar_tac
      have a0 : (Array.make 3#usize [v0, v1, v2]).index_usize 0#usize = ok v0 := by simp [Array.index_usize, Array.make]
      have a1 : (Array.make 3#usize [v0, v1, v2]).index_usize 1#usize = ok v1 := by simp [Array.index_usize, Array.make]
      have a2 : (Array.make 3#usize [v0, v1, v2]).index_usize 2#usize = ok v2 := by simp [Array.index_usize, Array.make]
      simp only [a0, a1, a2, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      step as ⟨U, hU⟩
      have oU : Orbit U.val := a.orbit _ (List.mem_map.2 ⟨U, hU ▸ List.getElem_mem _, rfl⟩)
      step with image_spec U _ m0 h0 (orbit_lt oU) as ⟨x0, e0⟩
      step with enter_spec x0 s.slice o a (e0 ▸ .move _ _ m0 oU) as ⟨s0, o0, b0, p0, q0⟩
      have l0 := p0.length_le
      step as ⟨U1, hU1⟩
      obtain rfl : U = U1 := by rw [hU, hU1]; exact p0.getElem lt
      step with image_spec U _ m1 h1 (orbit_lt oU) as ⟨x1, e1⟩
      step with enter_spec x1 s0 o0 b0 (e1 ▸ .move _ _ m1 oU) as ⟨s1, o1, b1, p1, q1⟩
      have l1 := p1.length_le
      step as ⟨U2, hU2⟩
      obtain rfl : U = U2 := by rw [hU, hU2]; exact (p0.trans p1).getElem lt
      step with image_spec U _ m2 h2 (orbit_lt oU) as ⟨x2, e2⟩
      step with enter_spec x2 s1 o1 b1 (e2 ▸ .move _ _ m2 oU) as ⟨s2, o2, b2, p2, q2⟩
      have l2 := p2.length_le
      step as ⟨d', hd⟩
      have p := (p0.trans p1).trans p2
      refine ⟨b2, by omega, fun V hV => nats_prefix p (b V hV), fun V hV g hg => ?_, by omega⟩
      obtain ⟨r, er⟩ := p
      rw [hd, ← er, List.take_append_of_le_length lt, List.take_succ_eq_append_getElem lt, nats_append, List.mem_append, ← hU] at hV
      rcases hV with hV | hV
      · exact nats_prefix ⟨r, er⟩ (c V hV g hg)
      · obtain rfl : V = U.val := List.eq_of_mem_singleton hV
        rw [eg] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        exacts [e0 ▸ nats_prefix (p1.trans p2) q0, e1 ▸ nats_prefix p2 q1, e2 ▸ q2]
    · refine (spec_ok _).2 ⟨a.once, fun U => ⟨a.orbit U, fun h => ?_⟩⟩
      rw [List.take_of_length_le (by scalar_tac)] at c
      induction h with
      | base U h => exact b U (ten ▸ h)
      | move g U hg _ ih => exact c U ih g hg
  step with second as ⟨r, once, mem⟩
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have len : core.slice.Slice.sort_unstable core.cmp.OrdU32 r.slice ⦃ x => ((nats x.val).Pairwise (· ≤ ·) ∧ ∀ y, y ∈ nats x.val ↔ y ∈ nats r.val) ∧
      x.val.length = r.val.length ⦄ := spec_bind (Covers.sorted_spec r.val) fun m hm => (spec_ok _).2 (by rw [Slice.from_val]; exact ⟨hm, m.property⟩)
  step with len as ⟨x, hx1, hx2, lx⟩
  have nd : (nats x.val).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup, Multiset.coe_card, List.toFinset_coe,
      show (nats x.val).toFinset = (nats r.val).toFinset by ext y; simp [hx2], List.toFinset_card_of_nodup once, nats_length, nats_length, lx]
  show nats x.val = _
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) hx1
    ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt) ((List.perm_ext_iff_of_nodup nd (List.nodup_range.filter _)).2 fun y => ?_)
  rw [hx2, mem, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨orbit_lt h, h⟩, fun h => h.2⟩

theorem digest_spec' (p : Profile) : families.digest p ⦃ r => nats r.val = familyTag p ⦄ := by
  unfold families.digest familyTag
  cases p.seeds <;> simp only [reduceCtorEq, if_true, if_false, lift, bind_tc_ok]
  · exact (spec_ok _).2 rfl
  all_goals
    split <;> refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun r e => ?_
    · rw [if_pos ‹_›, show r.val = r.slice.val from rfl, ← e, to_slice_val]
    · rw [if_neg ‹_›, show r.val = r.slice.val from rfl, ← e, to_slice_val]
theorem fits_keys_on (p : Profile) (k : seed_engine.keys.Keys) : Profile.fits_keys p k ⦃ r => (r = true ↔ OnFamily k p) ⦄ := by
  have := usize_big
  have l32 : (familyTag p).length ≤ 32 := by unfold familyTag; split_ifs <;> simp
  unfold Profile.fits_keys OnFamily seed_engine.keys.Keys.family
  rw [bind_tc_ok]
  step with digest_spec' as ⟨w, hw⟩
  have lw : w.val.length = (familyTag p).length := by rw [← hw, nats_length]
  have ld : k.tag.digest.deref.len.val = k.tag.digest.val.length := by simp [deref_val]
  step as ⟨b, hb⟩
  split
  · step as ⟨i, hi⟩
    split
    · have e : k.tag.digest.val.length = 2 * (familyTag p).length := by scalar_tac
      step as ⟨s, hs, _⟩
      rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) w () = ok w.slice from rfl, bind_tc_ok]
      refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s w.slice fun x y => by simp) fun r hr => ?_
      rw [hr, Slice.eq_iff, hs, show w.slice.val = w.val from rfl, ← hw, nats_length, nats, ← List.map_take]
      simp only [hb.1 ‹_›, true_and, deref_val]
      exact ⟨fun c => ⟨by omega, congrArg nats (by simpa using c)⟩, fun c => by
        simpa using List.map_injective_iff.2 (fun x y e => UScalar.eq_of_val_eq e : Function.Injective fun x : U8 => x.val) c.2⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun c => ‹¬ _› (by have := c.2.1; scalar_tac)
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun c => ‹¬ _› (hb.2 c.1)
theorem families_holds : Families := by
  intro p h
  refine ⟨fun e => ?_, fun e => ?_, fun S => ?_, fits_keys_on p⟩
  · unfold families.covering; simp [seeds_eq, e]
  · unfold families.covering coveringOf
    simp only [seeds_eq, e, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, lift]
    by_cases c : p.n = 9#usize
    · rw [if_pos c]
      obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 families.PLANE.to_slice fun _ _ => rfl)
      refine ⟨v.deref, ?_, by rw [ev, bind_tc_ok]⟩
      rw [if_pos (by scalar_tac), deref_val, show v.val = families.PLANE.val from by rw [← to_slice_val, hv]; rfl]
      unfold families.PLANE lines; decide +kernel
    · rw [if_neg c]
      obtain ⟨v, ev, hv⟩ := spec_imp_exists orbits_spec
      exact ⟨v.deref, by rw [if_neg (by scalar_tac), deref_val, hv], by rw [ev, bind_tc_ok]⟩
  · obtain ⟨b, eb, hb⟩ := spec_imp_exists (serves_on h.sizes.2.2.2.2.1 S)
    unfold families.for_signers
    rw [eb, bind_tc_ok]
    exact if_congr hb rfl rfl

/-! ## Arcs among signers and helpers -/
theorem members_arcIn {U : ℕ} (h0 : 0 < (rising U).length) (a c : ℕ) :
    members (arcIn U a c) = (Finset.range c).image fun i => (rising U)[(a + i) % (rising U).length]! := by
  ext j
  simp only [members, Finset.mem_filter, Finset.mem_range, testBit_arcIn, decide_eq_true_eq, Finset.mem_image]
  refine ⟨fun x => x.2, fun ⟨i, hi, e⟩ => ⟨?_, i, hi, e⟩⟩
  rw [← e, getElem!_pos (rising U) _ (Nat.mod_lt _ h0)]
  exact (mem_rising.1 (List.getElem_mem _)).1
theorem arcIn_sub {U : ℕ} (h0 : 0 < (rising U).length) (a c : ℕ) : members (arcIn U a c) ⊆ members U := by
  rw [members_arcIn h0]
  intro j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  rw [← rising_toFinset, List.mem_toFinset, getElem!_pos (rising U) _ (Nat.mod_lt _ h0)]
  exact List.getElem_mem _
theorem card_arcIn {U c : ℕ} (hc : c ≤ (rising U).length) (a : ℕ) : (members (arcIn U a c)).card = c := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · simp [arcIn, members]
  have h0 : 0 < (rising U).length := by omega
  rw [members_arcIn h0, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hk
  dsimp only at e
  rw [getElem!_pos (rising U) _ (Nat.mod_lt _ h0), getElem!_pos (rising U) _ (Nat.mod_lt _ h0)] at e
  have e : a + i ≡ a + k [MOD (rising U).length] := (List.Nodup.getElem_inj_iff (rising_nodup U)).1 e
  exact (Nat.ModEq.add_left_cancel' a e).eq_of_lt_of_lt (by omega) (by omega)
theorem set_ext {U V : ℕ} (hU : U < 2 ^ 32) (hV : V < 2 ^ 32) (e : members U = members V) : U = V := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases c : j < 32
  · have := Finset.ext_iff.1 e j
    simp only [members, Finset.mem_filter, Finset.mem_range, c, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · have b : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (hU.trans_le b), Nat.testBit_lt_two_pow (hV.trans_le b)]
theorem arcIn_lt {U : ℕ} (h0 : 0 < (rising U).length) (a c : ℕ) : arcIn U a c < 2 ^ 32 := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  rw [testBit_arcIn, decide_eq_false_iff_not]
  rintro ⟨i, -, e⟩
  rw [getElem!_pos (rising U) _ (Nat.mod_lt _ h0)] at e
  have := (mem_rising.1 (List.getElem_mem (Nat.mod_lt (a + i) h0))).1
  omega
theorem members_or (U V : ℕ) : members (U ||| V) = members U ∪ members V := by
  ext j; simp only [members, Finset.mem_filter, Finset.mem_union, Nat.testBit_or, Bool.or_eq_true]; tauto
theorem members_and (U V : ℕ) : members (U &&& V) = members U ∩ members V := by
  ext j; simp only [members, Finset.mem_filter, Finset.mem_inter, Nat.testBit_and, Bool.and_eq_true]; tauto
theorem testBit_rest {p : Profile} {S : ℕ} (hS : S < 2 ^ p.n.val) (j : ℕ) : (everyone p - S).testBit j = (decide (j < p.n.val) && !S.testBit j) := by
  rw [everyone, show 2 ^ p.n.val - 1 - S = 2 ^ p.n.val - (S + 1) by omega, Nat.testBit_two_pow_sub_succ hS]
theorem members_rest {p : Profile} {S : ℕ} (hn : p.n.val ≤ 32) (hS : S < 2 ^ p.n.val) : members (everyone p - S) = Finset.range p.n.val \ members S := by
  ext j
  simp only [members, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, testBit_rest hS, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', not_and, Bool.not_eq_true]
  exact ⟨fun x => ⟨x.2.1, fun _ => x.2.2⟩, fun x => ⟨by omega, x.1, x.2 (by omega)⟩⟩
theorem circles_holds : Circles := by
  intro W p h ⟨fx, lt, card⟩ a b c ha hb hc
  have := usize_max W
  have z := h.sizes
  have l := h.late_eq
  have el : late p = p.cheaters.val := if_pos fx
  have S32 : p.signers.val < 2 ^ 32 := lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have len : (rising p.signers.val).length = p.t.val := by rw [rising_length, card]
  have ne : p.signers.val ≠ 0 := fun e => by rw [e, show rising 0 = [] by decide] at len; simp only [List.length_nil] at len; omega
  have ef : Profile.fixed p = ok true := by rw [fixed_eq, decide_eq_true fx]
  have e8 : Profile.impl.late p = ok p.cheaters := by unfold Profile.impl.late; simp [ef]
  have m : b.val * (p.cheaters.val + 1) ≤ b.val * 9 := Nat.mul_le_mul_left _ (by omega)
  refine ⟨arc_on a b h (by omega), ?_, ?_, card_arcIn (by omega) _, ?_, fun a2 => ⟨?_, ?_, ?_, piece_on a b h a2 (by omega)⟩⟩
  · unfold Profile.garblers signedGarblers
    simp only [ef, e8, bind_tc_ok, if_true, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨d, hd⟩
    exact spec_mono (arc_in_on _ k d (by rw [hk, hj, hi]; omega) fun _ => ne) fun _ e => by rw [e, hk, hj, hi, hd, el]
  · unfold Profile.row_panel signedRows
    simp only [ef, e8, bind_tc_ok, if_true, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨d, hd⟩
    exact spec_mono (arc_in_on _ k d (by rw [hk, hj, hi]; omega) fun _ => ne) fun _ e => by rw [e, hk, hj, hi, hd, hu, el]
  · refine set_ext (arcIn_lt (by omega) _ _) S32 (Finset.eq_of_subset_of_card_le (arcIn_sub (by omega) _ _) ?_)
    rw [signedRows, card_arcIn (by omega), card]; omega
  all_goals
    have pa := h.panels_le _ a2
    have rest := members_rest (by omega) lt
    have sub : members p.signers.val ⊆ Finset.range p.n.val := fun x hx => Finset.mem_range.2 (member_lt lt hx)
    have lr : (rising (everyone p - p.signers.val)).length = p.n.val - p.t.val := by
      rw [rising_length, rest, Finset.card_sdiff_of_subset sub, Finset.card_range, card]
    have hh : helpers p a.val ≤ p.n.val - p.t.val ∧ helpers p a.val + p.cheaters.val + 1 ≤ panelSize p a.val ∧
        panelSize p a.val ≤ p.t.val + helpers p a.val := by unfold helpers; omega
    have more : p.t.val < p.n.val := by
      have := (by decide : ∀ x ∈ everyRow, (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).1 = .Signers → x.2.1 < x.2.2.1) _ h.mem
      exact this (h.seeds_eq ▸ fx)
    have s1 := arcIn_sub (U := p.signers.val) (by omega) (b.val + c.val) (panelSize p a.val - helpers p a.val)
    have s2 := arcIn_sub (U := everyone p - p.signers.val) (by omega) (b.val + c.val) (helpers p a.val)
    have c1 := card_arcIn (U := p.signers.val) (c := panelSize p a.val - helpers p a.val) (by omega) (b.val + c.val)
    have c2 := card_arcIn (U := everyone p - p.signers.val) (c := helpers p a.val) (by omega) (b.val + c.val)
  · unfold Profile.panel signedPanel
    simp only [ef, bind_tc_ok, if_true, if_neg fun e : p.signers = 0#u32 => ne (congrArg (·.val) e)]
    have ps : ∀ x : Usize, x = p.panels.val[a.val]'(by have := p.panels.property; scalar_tac) → x.val = panelSize p a.val := fun x hx => by
      have := p.panels.property
      rw [hx, panelSize]; simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show a.val < p.panels.val.length by scalar_tac)]
    step as ⟨s, hs⟩
    step as ⟨s', hs'⟩
    have es := ps s hs
    have es' := ps s' hs'
    step as ⟨i1, h1⟩
    step as ⟨room, h2⟩
    step as ⟨i2, h3⟩
    have hel : (if room < i2 then ok room else p.n - p.t : Result Usize) ⦃ r => r.val = helpers p a.val ⦄ := by
      unfold helpers; split <;> step*
    step with hel as ⟨g, hg⟩
    step as ⟨i3, h4⟩
    step as ⟨i4, h5⟩
    step with arc_in_on _ i3 i4 (by omega) (fun _ => ne) as ⟨x, hx⟩
    step with all_on h as ⟨U, hU⟩
    step as ⟨n, hn⟩
    step as ⟨R, hR⟩
    have eR : R.val = everyone p - p.signers.val := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      have en : n.val = 2 ^ 32 - (p.signers.val + 1) := by rw [hn]; exact BitVec.toNat_not.trans (by simp)
      rw [hR, UScalar.val_and, Nat.testBit_and, hU, en, Nat.testBit_two_pow_sub_succ S32, testBit_rest lt, everyone, Nat.testBit_two_pow_sub_one]
      by_cases q : j < p.n.val
      · simp [q, show j < 32 by omega]
      · simp [q]
    step as ⟨i9, h9⟩
    step with arc_in_on R i9 g (by omega) (fun _ e => by rw [← eR, e, show rising 0 = [] by decide] at lr; simp only [List.length_nil] at lr; omega) as ⟨y, hy⟩
    rw [UScalar.val_or, hx, hy, eR, h4, h9, h5, hg, es]
  · rw [signedPanel, members_or, Finset.card_union_of_disjoint, c1, c2]
    · omega
    · exact Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_sdiff.1 (rest ▸ s2 h2)).2 (s1 h1)
  · refine lt_of_lt_of_le (by omega : _ < panelSize p a.val - helpers p a.val) (c1 ▸ Finset.card_le_card fun x hx => ?_)
    rw [members_and, signedPanel, members_or]
    exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ hx, s1 hx⟩
theorem unnamed_holds : Unnamed := by
  intro W p h fx none a b c ha hb hc
  have := usize_max W
  have z := h.sizes
  have l := h.late_eq
  have el : late p = p.cheaters.val := if_pos fx
  have zero : p.signers = 0#u32 := UScalar.eq_of_val_eq none
  have ef : Profile.fixed p = ok true := by rw [fixed_eq, decide_eq_true fx]
  have e8 : Profile.impl.late p = ok p.cheaters := by unfold Profile.impl.late; simp [ef]
  have m : b.val * (p.cheaters.val + 1) ≤ b.val * 11 := Nat.mul_le_mul_left _ (by omega)
  refine ⟨by simp [Profile.panel, ef, zero], ?_, ?_⟩
  · unfold Profile.garblers
    simp only [ef, e8, zero, bind_tc_ok, if_true, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨d, hd⟩
    exact arc_in_zero k d
  · unfold Profile.row_panel
    simp only [ef, e8, zero, bind_tc_ok, if_true, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨d, hd⟩
    exact arc_in_zero k d
theorem rowsMet_holds : RowsMet := by
  refine ⟨⟨⟨.Three, 5#usize, 6#usize, 2#usize, 2#usize, Array.make 2#usize [3#usize, 5#usize], 11#usize, .Three, 0#u32, 392723536683#u64, false,
      .All, 2#usize, 0#u32, false, .None, 0#u8⟩, ⟨bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩, nofun⟩, rfl, ?_⟩,
    ⟨⟨.Three, 7#usize, 9#usize, 3#usize, 3#usize, Array.make 2#usize [4#usize, 6#usize], 11#usize, .Three, 0#u32, 392722368356#u64, false,
      .Covering, 2#usize, 0#u32, false, .None, 0#u8⟩, ⟨bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩, nofun⟩, rfl⟩,
    ⟨.Three, 5#usize, 9#usize, 3#usize, 3#usize, Array.make 2#usize [6#usize, 7#usize], 11#usize, .Three, 0#u32, 392721505934#u64, false,
      .Signers, 2#usize, 31#u32, false, .None, 0#u8⟩, ⟨⟨_, rfl, rfl, ?_⟩, ?_, rfl, .inr ⟨rfl, by decide, by decide⟩, nofun, nofun, fun c => absurd rfl c,
      fun c => absurd rfl c⟩, rfl, by decide, by decide⟩
  all_goals simp [Three, nats, Array.make, Spreads, Folds]

end Refine.Frazil.Proof
