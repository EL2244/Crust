import Refine.Stateless.Proof.SignTests
import Refine.Nunatak.Proof.Values
/-! # The response z -/
noncomputable section
namespace Refine.Stateless.Sign
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (G ctOf cOf)
open Refine.Nunatak hiding commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len deref_val
  rows_spec transform_spec below_spec above_spec t1_low t1_end t3_low t3_end signature_spec Hinted
open nunatak_stateless
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len k_val l_val parties_val
  beta_val tilde_len ringQ

theorem blocks_get {α β : Type} {n : ℕ} (g : α → List β) (L : List α) (hg : ∀ x, (g x).length = n) :
    (L.flatMap g).length = n * L.length ∧ ∀ j (hj : j < L.length) i, i < n → (L.flatMap g)[n * j + i]? = (g L[j])[i]? := by
  induction L with
  | nil => simp
  | cons x L ih =>
    refine ⟨by simp [hg, ih.1, Nat.mul_succ, Nat.add_comm], fun j hj i hi => ?_⟩
    rw [List.flatMap_cons]
    cases j with
    | zero => rw [List.getElem?_append_left (by rw [hg]; omega)]; simp
    | succ j =>
      rw [List.getElem?_append_right (by rw [hg, Nat.mul_succ]; omega), hg,
        show n * (j + 1) + i - n = n * j + i by rw [Nat.mul_succ]; omega, ih.2 j (by simpa using hj) i hi]
      simp
/-- Four rows of n values, one after the other, read by place. -/
theorem four_rows {α β : Type} [Inhabited α] {n : ℕ} {l : List α} {f : α → β} {F : Fin 4 → Fin n → β}
    (h : l.map f = (List.finRange 4).flatMap fun j => .ofFn (F j)) :
    l.length = n * 4 ∧ ∀ (j : Fin 4) (i : Fin n), f l[n * j.val + i.val]! = F j i := by
  obtain ⟨e1, e2⟩ := blocks_get (n := n) (fun j => List.ofFn (F j)) (List.finRange 4) fun _ => List.length_ofFn
  rw [← h] at e1 e2
  have hl : l.length = n * 4 := by simpa using e1
  refine ⟨hl, fun j i => ?_⟩
  have hk : n * j.val + i.val < l.length := by
    have := Nat.mul_le_mul_left n (show j.val + 1 ≤ 4 from j.isLt)
    have := i.isLt
    rw [Nat.mul_succ] at *; omega
  have := e2 j (by simp) i i.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_ofFn] at this
  rw [getElem!_pos l _ hk]
  simpa using this

theorem sums_spec (u : Slice U32) (m : Slice I32) (i : Usize) (hi : i.val < 1280) (lu : u.val.length = 5120)
    (lm : m.val.length = 5120) (bu : ∀ j < 4, (u.val[1280 * j + i.val]!).val < 8)
    (bm : ∀ j < 4, (m.val[1280 * j + i.val]!).val.natAbs ≤ 126) :
    sign.response_loop0_loop0 ⟨0#usize, params.PARTIES⟩ u m i 0#u32 0#i32 ⦃ a b =>
      a.val = ∑ j ∈ Finset.range 4, (u.val[1280 * j + i.val]!).val ∧ a.val ≤ 28 ∧
      b.val = ∑ j ∈ Finset.range 4, (m.val[1280 * j + i.val]!).val ∧ b.val.natAbs ≤ 504 ⦄ := by
  unfold sign.response_loop0_loop0
  refine index_loop _ (fun k (x : U32 × I32) => x.1.val = ∑ j ∈ Finset.range k, (u.val[1280 * j + i.val]!).val ∧
    x.1.val ≤ 7 * k ∧ x.2.val = ∑ j ∈ Finset.range k, (m.val[1280 * j + i.val]!).val ∧ x.2.val.natAbs ≤ 126 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨a, b⟩ hj e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have hj : j.val < 4 := by simpa using hj
    have c1 := bu j hj
    have c2 := bm j hj
    have nl := nonceLen
    simp only [sign.response_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, k1⟩
    step as ⟨i2, k2⟩
    step with at_slice as ⟨i3, k3⟩
    rw [k2, k1, nl] at k3
    step as ⟨a', ka⟩
    step as ⟨i4, k4⟩
    step as ⟨i5, k5⟩
    step with at_slice as ⟨i6, k6⟩
    rw [k5, k4, nl] at k6
    step as ⟨b', kb⟩
    rw [← k3] at c1
    rw [← k6] at c2
    have kb := iadd kb (by omega) (by omega)
    have ka : a'.val = a.val + i3.val := by
      rw [ka, core.num.U32.wrapping_add_val_eq, Scalar.size_eq]
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    refine ⟨_, rfl, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩
    · dsimp only; rw [Finset.sum_range_succ, ← g1, ← k3, ka]
    · dsimp only; rw [Finset.sum_range_succ, ← g3, ← k6, kb]
  · rintro it it' ⟨a, b⟩ e h
    simp only [sign.response_loop0_loop0.body, e, bind_tc_ok]
    rw [parties_val] at h
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem response_spec' (v : Slice U32) (g : Slice U8) (u : Slice U32) (m : Slice I32) (ψ : Vec 5 Fq)
    (γ : Vec 5 (ZMod 8)) (d : Party → Vec 5 (ZMod 8)) (k : Party → Vec 5 ℤ) (hv : Below q v.val ψ) (hg : Below 8 g.val γ)
    (hu : nats u.val = (List.finRange 4).flatMap (fun j => .ofFn fun i => (d j i).val))
    (hm : ints m.val = (List.finRange 4).flatMap (fun j => .ofFn (k j))) (hk : ∀ j i, (k j i).natAbs ≤ 126) :
    sign.response v g u m ⦃ r => match r with
      | none => ¬ ∀ i, (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i
      | some z => (∀ i, (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i) ∧
        IntsAre z.val fun i => ((ψ i).val + (γ i).val - ditherSum d i) / 8 - G - ∑ j, k j i ⦄ := by
  obtain ⟨l1, v1⟩ := below_at.1 hv
  obtain ⟨l2, v2⟩ := below_at.1 hg
  obtain ⟨l3, v3⟩ : u.val.length = 5120 ∧ ∀ (j : Fin 4) (i : Fin (5 * 256)), (u.val[1280 * j.val + i.val]!).val = (d j i).val :=
    four_rows hu
  obtain ⟨l4, v4⟩ : m.val.length = 5120 ∧ ∀ (j : Fin 4) (i : Fin (5 * 256)), (m.val[1280 * j.val + i.val]!).val = k j i :=
    four_rows hm
  have loop (z0 : alloc.vec.Vec I32) (h0 : z0.val.length = 1280) :
      sign.response_loop0 ⟨0#usize, params.NONCE_LEN⟩ v g u m z0 0#i32 ⦃ z rest =>
        IntsAre z.val (fun i => ((ψ i).val + (γ i).val - ditherSum d i) / 8 - G - ∑ j, k j i) ∧
        (rest.val = 0 ↔ ∀ i, (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i) ⦄ := by
    unfold sign.response_loop0
    refine index_loop _ (fun n (x : alloc.vec.Vec I32 × I32) => x.1.val.length = 1280 ∧
      (∀ i : Fin (5 * 256), i.val < n → (x.1.val[i.val]!).val =
        ((ψ i).val + (γ i).val - ditherSum d i) / 8 - G - ∑ j, k j i) ∧
      (x.2.val = 0 ↔ ∀ i : Fin (5 * 256), i.val < n → (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i))
      _ _ _ _ (by simp) ⟨h0, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨z, rest⟩ hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hn : i.val < 5 * 256 := by simpa using hi
      have e1 := v1 ⟨i, hn⟩; have e2 := v2 ⟨i, hn⟩
      have c1 := val_lt_q (ψ ⟨i, hn⟩); have c2 := ZMod.val_lt (γ ⟨i, hn⟩)
      dsimp only at e1 e2
      simp only [sign.response_loop0.body, e, bind_tc_ok]
      step with sums_spec u m i hn l3 l4 (fun j hj => by rw [v3 ⟨j, hj⟩ ⟨i, hn⟩]; exact ZMod.val_lt _)
        (fun j hj => by rw [v4 ⟨j, hj⟩ ⟨i, hn⟩]; exact hk _ _) as ⟨a, b, s1, s2, s3, s4⟩
      have s1 : (a.val : ℤ) = ditherSum d ⟨i, hn⟩ := by
        rw [s1, ← Fin.sum_univ_eq_sum_range (fun j => (u.val[1280 * j + i.val]!).val), ditherSum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => congrArg _ (v3 j ⟨i, hn⟩)
      have s3 : b.val = ∑ j, k j ⟨i, hn⟩ := by
        rw [s3, ← Fin.sum_univ_eq_sum_range (fun j => (m.val[1280 * j + i.val]!).val)]
        exact Finset.sum_congr rfl fun j _ => v4 j ⟨i, hn⟩
      step with at_slice as ⟨i1, k1⟩
      rw [← k1] at e1
      step with UScalar.hcast_inBounds_spec as ⟨i2, k2⟩
      step with at_slice as ⟨i3, k3⟩
      rw [← k3] at e2
      step with UScalar.hcast_inBounds_spec as ⟨i4, k4⟩
      step as ⟨i5, k5⟩
      have k5 := iadd k5 (by omega) (by omega)
      step with UScalar.hcast_inBounds_spec as ⟨i6, k6⟩
      step as ⟨t, kt⟩
      have kt := isub kt (by omega) (by omega)
      step as ⟨i7, k7⟩
      step as ⟨r', kr⟩
      step as ⟨i8, k8, _⟩
      rw [Scalar.shr_eq] at k8
      have k8 : i8.val = t.val / 8 := k8
      step with UScalar.hcast_inBounds_spec as ⟨i9, k9⟩
      · simp only [g_val]; scalar_tac
      rw [g_val] at k9
      step as ⟨i10, k10⟩
      have k10 := isub k10 (by omega) (by omega)
      step as ⟨i11, k11⟩
      have k11 := isub k11 (by omega) (by omega)
      step as ⟨_, back, _, hb⟩
      have et : t.val = (ψ ⟨i, hn⟩).val + (γ ⟨i, hn⟩).val - ditherSum d ⟨i, hn⟩ := by omega
      have j11 : i11.val = ((ψ ⟨i, hn⟩).val + (γ ⟨i, hn⟩).val - ditherSum d ⟨i, hn⟩) / 8 - G - ∑ j, k j ⟨i, hn⟩ := by
        rw [k11, k10, k8, k9, et, s3]
      have j7 : i7.val = t.val % 8 := by rw [k7]; exact Scalar.i32_and_low t 7#i32 (k := 3) (by norm_num) rfl
      subst hb
      refine ⟨_, rfl, by simp [g1], fun x hx => ?_, ?_⟩
      · dsimp only
        by_cases e : x.val = i.val
        · obtain rfl : x = ⟨_, hn⟩ := Fin.ext e
          rw [← j11]; simp_lists
        · rw [← g2 x (by omega)]; simp_lists
      · dsimp only
        rw [kr, ior_zero, g3, j7, et]
        constructor
        · rintro ⟨h3, h4⟩ x hx
          by_cases e : x.val = i.val
          · obtain rfl : x = ⟨_, hn⟩ := Fin.ext e
            exact Int.dvd_of_emod_eq_zero h4
          · exact h3 x (by omega)
        · exact fun h3 => ⟨fun x hx => h3 x (by omega), Int.emod_eq_zero_of_dvd (h3 ⟨_, hn⟩ (by dsimp only; omega))⟩
    · rintro it it' ⟨z, rest⟩ e ⟨g1, g2, g3⟩
      simp only [sign.response_loop0.body, e, bind_tc_ok]
      rw [nonceLen] at g2 g3
      exact (WP.spec_ok _).2 ⟨_, rfl, ints_eq_iff.2 ⟨g1, fun i => g2 i i.isLt⟩,
        g3.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩⟩
  have pv := parties_val
  have nl := nonceLen
  unfold sign.response
  step as ⟨four, hf⟩
  rw [pv, nl] at hf
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step with zeros_spec as ⟨z0, h0⟩
  step with loop z0 (by omega) as ⟨z, rest, g1, g2⟩
  step as ⟨r', hr'⟩
  subst hr'
  split
  · rename_i c
    have : rest.val ≠ 0 := by scalar_tac
    step
    exact fun h => this (g2.2 h)
  · rename_i c
    have : rest.val = 0 := by simpa using c
    simp only [ct.open_slice, bind_tc_ok, WP.spec_ok]
    exact ⟨g2.1 this, g1⟩

end Refine.Stateless.Sign
