import Refine.Frazil.Proof.Keygen.Values
/-! # The calls of roots.rs -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open Refine.SeedEngine.Large

theorem odd_spec : keygen.roots.ODD ⦃ r => r.val = 7908054795795 ⦄ := by
  unfold keygen.roots.ODD
  step with P_spec as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, hp]; rfl
def ArePowers (a : Std.Array U64 64#usize) : Prop := ∀ e < 64, IsP a.val[e]! (g ^ e)
theorem powers_spec : keygen.roots.powers ⦃ ArePowers ⦄ := by
  unfold keygen.roots.powers
  step with odd_spec as ⟨o, ho⟩
  step with power_spec 31#u64 o (by rw [P_eq]; decide) (by omega) as ⟨x, hx⟩
  have hg : IsP x g := by rw [ho] at hx; exact hx
  have h1 : IsP ((Array.repeat 64#usize 1#u64).val[0]!) (g ^ 0) := isP_of_val (by rw [pow_zero]; decide +kernel)
  unfold keygen.roots.powers_loop
  refine spec_mono (fill_loop _ (fun e v => IsP v (g ^ e)) 1#usize 64#usize _ (by decide) (by decide) ?_ ?_) ?_
  · intro i it it' a h0 hi e ha hb
    unfold keygen.roots.powers_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    have hv' : IsP v (g ^ j.val) := by
      rw [hv, ← getElem!_pos a.val j.val (by scalar_tac)]
      rcases Nat.eq_zero_or_pos j.val with e0 | e0
      · rw [e0, hb 0 (by left; decide)]; exact h1
      · exact ha j.val e0 (by omega)
    step with mul_spec v x hv'.1 hg.1 as ⟨w, hw⟩
    step as ⟨a', ha'⟩
    refine ⟨w, ?_, by rw [ha']⟩
    rw [hv'.2, hg.2, ← pow_succ, show j.val + 1 = i.val by scalar_tac] at hw
    exact hw
  · intro it it' a e
    unfold keygen.roots.powers_loop.body
    simp [e]
  · rintro a ⟨h2, h3⟩ e he
    rcases Nat.eq_zero_or_pos e with rfl | e0
    · rw [h3 0 (by left; decide)]; exact h1
    · exact h2 e e0 he

theorem half_spec (a : Std.Array U64 64#usize) (ha : ArePowers a) (x : U64) (y : Fp) (hx : IsP x y) :
    keygen.roots.half_of a x ⦃ r => (r.val = 64 ∧ ∀ e < 32, g ^ (2 * e) ≠ y) ∨ (r.val < 32 ∧ g ^ (2 * r.val) = y) ⦄ := by
  unfold keygen.roots.half_of keygen.roots.half_of_loop
  refine index_loop _ (fun k (r : Usize) => (r.val = 64 ∧ ∀ e < k, g ^ (2 * e) ≠ y) ∨ (r.val < 32 ∧ g ^ (2 * r.val) = y)) _ _ _ _
    (by decide) (Or.inl ⟨rfl, by simp⟩) ?_ ?_
  · intro i it it' r hi e h
    unfold keygen.roots.half_of_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < 32 := hi
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    have hv' : IsP v (g ^ (2 * i.val)) := by
      rw [hv, ← getElem!_pos a.val j.val (by scalar_tac), ← hj]; exact ha _ (by omega)
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨hi', (eq_iff hv' hx).1 c⟩⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, h.imp_left fun h => ⟨h.1, fun e he => ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact h.2 e he
      · exact fun c' => c ((eq_iff hv' hx).2 c')
  · intro it it' r e h
    unfold keygen.roots.half_of_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem over_root_spec (a : Std.Array U64 64#usize) (ha : ArePowers a) (y : U64) (hy : y.val < P) :
    keygen.roots.over_root a y ⦃ r => IsP r (overRoot (resP y)) ⦄ := by
  unfold keygen.roots.over_root
  step with odd_spec as ⟨o, ho⟩
  step as ⟨o2, ho2⟩
  have e2 : o2.val = 3954027397897 := by rw [ho2, ho]
  step with power_spec y o2 hy (by omega) as ⟨w, hw⟩
  rw [e2] at hw
  step with mul_spec w w hw.1 hw.1 as ⟨ww, hww⟩
  step with mul_spec y ww hy hww.1 as ⟨x, hx⟩
  rw [hww.2, hw.2, odd_power] at hx
  step with half_spec a ha x _ hx as ⟨h, hh⟩
  split
  · rename_i c
    have c' : h.val = 64 := by rw [c]; rfl
    have : ¬ Square (resP y) := fun hs => by
      obtain ⟨e, he, e'⟩ := square_has_half hs
      rcases hh with hh | hh
      · exact hh.2 e he e'
      · omega
    exact (spec_ok _).2 (isP_of_val (by rw [overRoot, if_neg this]; rfl))
  · rename_i c
    have hh' := hh.resolve_left fun hh => c (UScalar.eq_of_val_eq hh.1)
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨v, hv⟩
    have hv' : IsP v (g ^ ((64 - h.val) % 64)) := by
      rw [hv, ← getElem!_pos a.val i5.val (by scalar_tac), h5, h4]; exact ha _ (by omega)
    step with mul_spec w v hw.1 hv'.1 as ⟨u, hu⟩
    rw [hw.2, hv'.2] at hu
    have one := half_inverts hh'.1 hh'.2
    step with mul_spec y u hy hu.1 as ⟨r, hr⟩
    rw [hu.2] at hr
    step with P_spec as ⟨p, hp⟩
    step as ⟨p2, hp2⟩
    rw [overRoot_eq one, ← val_of hr]
    have hP := P_eq
    have u0 : u.val ≠ 0 := fun c => by
      have : u = 0#u64 := UScalar.eq_of_val_eq c
      rw [(zero_iff hu).1 this] at one
      simp at one
    split
    · rename_i c
      rw [if_pos (by scalar_tac)]
      step with P_spec as ⟨p', hp'⟩
      have := hu.1
      step as ⟨z, hz⟩
      refine ⟨by omega, ?_⟩
      rw [resP, hz, hp', ← hP, Nat.cast_sub hu.1.le, ZMod.natCast_self, zero_sub, ← hu.2]
      rfl
    · rename_i c
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 hu

theorem over_cube_spec (y : U64) (hy : y.val < P) : keygen.roots.over_cube y ⦃ r => IsP r (overCube (resP y)) ⦄ := by
  unfold keygen.roots.over_cube
  have h3 : keygen.roots.THIRD.val = 112470112651307 := by unfold keygen.roots.THIRD; rfl
  step with P_spec as ⟨p, hp⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = 393645394279573 := by omega
  step with power_spec y i2 hy (by omega) as ⟨t, ht⟩
  rw [e2] at ht
  step with mul_spec t t ht.1 ht.1 as ⟨a, ha⟩
  step with mul_spec t y ht.1 hy as ⟨b, hb⟩
  step with mul_spec a b ha.1 hb.1 as ⟨c, hc⟩
  rw [ha.2, hb.2, ht.2] at hc
  have e := (eq_iff hc (s := 1#u64) (y := 1) (isP_of_val (by decide +kernel))).trans (cube_test (resP y))
  rw [overCube_eq]
  split
  · rename_i c1
    rw [if_pos (e.1 c1)]; exact (spec_ok _).2 ht
  · rename_i c1
    rw [if_neg fun h => c1 (e.2 h)]; exact (spec_ok _).2 (isP_of_val rfl)

theorem half_isP {r : U64} (h : r.val = 253057753465441) : IsP r 2⁻¹ :=
  ⟨by rw [h, P_eq]; decide, by rw [resP, h]; exact eq_inv_of_mul_eq_one_left (by decide +kernel)⟩
theorem take_succ_all {p : Fp → Prop} {v : List U64} {i : ℕ} (hi : i < v.length) :
    (∀ x ∈ residues (v.take (i + 1)), p x) ↔ (∀ x ∈ residues (v.take i), p x) ∧ p (resP v[i]) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [residues, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), h _ (Or.inr rfl)⟩, fun h x hx => hx.elim (h.1 x) fun e => e ▸ h.2⟩

theorem bits_spec (a y : Slice U64) (out : alloc.vec.Vec U64) (l : List Fp) (ha : RedP a.val) (hy : RedP y.val) (ho : Hold out.val l)
    (h1 : y.val.length ≤ a.val.length) (h2 : out.val.length + y.val.length < 2 ^ 30) :
    keygen.roots.bits a y out ⦃ r out' => r = orTest (∀ x ∈ residues y.val, Square x) ∧
      Hold out'.val (l ++ bitPoints (residues a.val) (residues y.val)) ⦄ := by
  unfold keygen.roots.bits
  step with powers_spec as ⟨pw, hpw⟩
  have : keygen.roots.bits_loop ⟨0#usize, y.len⟩ a y out pw true ⦃ o b => (b = true ↔ ∀ x ∈ residues y.val, Square x) ∧
      Hold o.val (l ++ bitPoints (residues a.val) (residues y.val)) ⦄ := by
    unfold keygen.roots.bits_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => (s.2 = true ↔ ∀ x ∈ residues (y.val.take k), Square x) ∧
      Hold s.1.val (l ++ (List.range k).map fun i => bitPoint (residues a.val)[i]! (residues y.val)[i]!)) _ _ _ _
      (by simp) ⟨by simp [residues], by simpa using ho⟩ ?_ ?_
    · rintro i it it' ⟨o, b⟩ hi e ⟨hb, hh⟩
      have hi' : i.val < y.val.length := by simpa using hi
      have hl := hh.length
      have hl0 := ho.length
      simp only [List.length_append, List.length_map, List.length_range] at hl
      unfold keygen.roots.bits_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨s, hs⟩
      have hs' : s.val < P := hs ▸ hy _ (List.getElem_mem _)
      step with over_root_spec pw hpw s hs' as ⟨v, hv⟩
      step as ⟨x, hx⟩
      have hx' : x.val < P := hx ▸ ha _ (List.getElem_mem _)
      step with mul_spec x v hx' hv.1 as ⟨m, hm⟩
      step with add_spec m 1#u64 hm.1 (by rw [P_eq]; decide) as ⟨n, hn⟩
      step with P_spec as ⟨p, hp⟩
      step as ⟨p2, hp2⟩
      step as ⟨p3, hp3⟩
      have hh3 := half_isP (r := p3) (by omega)
      step with mul_spec n p3 hn.1 hh3.1 as ⟨z, hz⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [take_succ_all hi', ← hb, ← hs, ← overRoot_ne, Ne, ← zero_iff hv]
        simp
      · rw [ho', List.range_succ, List.map_append, ← List.append_assoc]
        refine hh.snoc ?_
        beta_reduce
        rw [hn.2, hm.2, hv.2, hh3.2] at hz
        rw [residues_get hi', residues_get (by omega), ← hs, ← hx]
        exact hz
    · rintro it it' ⟨o, b⟩ e ⟨hb, hh⟩
      unfold keygen.roots.bits_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by simpa using hb, ?_⟩
      convert hh using 2
      refine List.ext_getElem (by simp [bitPoints, residues]; omega) fun i h h' => ?_
      simp only [bitPoints, List.length_zipWith, residues_length] at h
      simp only [bitPoints, List.getElem_zipWith, List.getElem_map, List.getElem_range]
      rw [getElem!_pos, getElem!_pos]
  step with this as ⟨o, b, hb, ho'⟩
  split
  · rename_i c
    exact (spec_ok _).2 ⟨by rw [orTest, if_pos (hb.1 c)], ho'⟩
  · rename_i c
    exact (spec_ok _).2 ⟨by rw [orTest, if_neg fun h => c (hb.2 h)], ho'⟩

theorem trits_spec (a b y : Slice U64) (out : alloc.vec.Vec U64) (l : List Fp) (ha : RedP a.val) (hb : RedP b.val) (hy : RedP y.val)
    (ho : Hold out.val l) (h1 : y.val.length ≤ a.val.length) (h1' : y.val.length ≤ b.val.length)
    (h2 : out.val.length + y.val.length < 2 ^ 30) :
    keygen.roots.trits a b y out ⦃ r out' => r = orTest (∀ x ∈ residues y.val, Cube x) ∧
      Hold out'.val (l ++ tritPoints (residues a.val) (residues b.val) (residues y.val)) ⦄ := by
  unfold keygen.roots.trits
  have hr : keygen.roots.ROOT.val = 142677775827555 := by unfold keygen.roots.ROOT; rfl
  step with inverse_spec keygen.roots.ROOT (by rw [hr, P_eq]; decide) as ⟨sc, hsc⟩
  have esc : resP sc = 142677775827555⁻¹ := by rw [hsc.2, resP, hr]; rfl
  have : keygen.roots.trits_loop ⟨0#usize, y.len⟩ a b y out sc true ⦃ o c => (c = true ↔ ∀ x ∈ residues y.val, Cube x) ∧
      Hold o.val (l ++ tritPoints (residues a.val) (residues b.val) (residues y.val)) ⦄ := by
    unfold keygen.roots.trits_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => (s.2 = true ↔ ∀ x ∈ residues (y.val.take k), Cube x) ∧
      Hold s.1.val (l ++ (List.range k).map fun i => tritPoint (residues a.val)[i]! (residues b.val)[i]! (residues y.val)[i]!)) _ _ _ _
      (by simp) ⟨by simp [residues], by simpa using ho⟩ ?_ ?_
    · rintro i it it' ⟨o, c⟩ hi e ⟨hc, hh⟩
      have hi' : i.val < y.val.length := by simpa using hi
      have hl := hh.length
      have hl0 := ho.length
      simp only [List.length_append, List.length_map, List.length_range] at hl
      unfold keygen.roots.trits_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨s, hs⟩
      have hs' : s.val < P := hs ▸ hy _ (List.getElem_mem _)
      step with over_cube_spec s hs' as ⟨t, ht⟩
      step as ⟨x, hx⟩
      have hx' : x.val < P := hx ▸ ha _ (List.getElem_mem _)
      step as ⟨k, hk⟩
      have hk' : k.val < P := hk ▸ hb _ (List.getElem_mem _)
      step with mul_spec k t hk' ht.1 as ⟨m, hm⟩
      step with sub_spec x m hx' hm.1 as ⟨n, hn⟩
      step with mul_spec t sc ht.1 hsc.1 as ⟨u, hu⟩
      step with mul_spec n u hn.1 hu.1 as ⟨z, hz⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [take_succ_all hi', ← hc, ← hs, ← overCube_ne, Ne, ← zero_iff ht]
        simp
      · rw [ho', List.range_succ, List.map_append, ← List.append_assoc]
        refine hh.snoc ?_
        beta_reduce
        rw [hn.2, hm.2, hu.2, ht.2, esc] at hz
        rw [residues_get hi', residues_get (by omega), residues_get (by omega), ← hs, ← hx, ← hk]
        convert hz using 1
        rw [tritPoint]; ring
    · rintro it it' ⟨o, c⟩ e ⟨hc, hh⟩
      unfold keygen.roots.trits_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by simpa using hc, ?_⟩
      simpa [tritPoints, residues_length] using hh
  step with this as ⟨o, c, hc, ho'⟩
  split
  · rename_i h
    exact (spec_ok _).2 ⟨by rw [orTest, if_pos (hc.1 h)], ho'⟩
  · rename_i h
    exact (spec_ok _).2 ⟨by rw [orTest, if_neg fun h' => h (hc.2 h')], ho'⟩

theorem roots_holds : Roots := fun a b y out l ha hy ho h1 h2 =>
  ⟨bits_spec a y out l ha hy ho h1 h2, fun hb h => trits_spec a b y out l ha hb hy ho h1 h h2⟩

end Refine.Frazil.Keygen.Proof
