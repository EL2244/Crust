import Refine.RimeEarned.Proof.Pieces.Shares.Grid
import Refine.RimeEarned.Proof.Pieces.Rows
/-! # The weights of a rest -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
namespace Sh
omit [rime_earned.Ext] in
theorem rows_weigh : ∀ ρ ∈ rows, (∀ u ≤ 7, 1 ≤ u → u ≤ ρ.g → |ρ.pieceWeight u| ≤ ρ.den) ∧ (∀ k ≤ 7, ∀ u ≤ 7, |ρ.noiseWeight k u| ≤ ρ.den) ∧
    ∀ s ∈ ρ.sizes, ∀ j ≤ 7, ρ.w s.k j = s.w[j - 1]! := by decide +kernel
/-- The term j of the sum over the groups of a size. -/
def term (ρ : Row) (k u j : ℕ) : ℕ := ρ.w k j * ((u - 1).choose (j - 1) * (ρ.g - u).choose (k - j))
omit [rime_earned.Ext] in
theorem choose_le {n k : ℕ} (h : n ≤ 7) : n.choose k ≤ 2 ^ 7 := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) h)
theorem inside_spec (h : IsRow x ρ) (a u : Usize) (ha : a.val < ρ.sizes.length) (hu : 1 ≤ u.val ∧ u.val ≤ ρ.g) :
    family.inside x a u ⦃ r => r.val = (∑ j ∈ Icc 1 ρ.sizes[a.val].k, term ρ ρ.sizes[a.val].k u.val j : ℕ) ∧ r.val ≤ 2 ^ 27 ⦄ := by
  have big := @usize_big
  have hs := h.forall₂
  have l := hs.length_eq
  have hg := h.counted.g
  obtain ⟨ek, -, ew⟩ := hs.get (l ▸ ha) ha
  simp only [List.get_eq_getElem] at ek ew
  obtain ⟨lw, k1, k2, wb⟩ := h.counted.sizes.2.2 _ (List.getElem_mem ha)
  have we := (rows_weigh ρ h.1).2.2 _ (List.getElem_mem ha)
  generalize ρ.sizes[a.val] = s at *
  unfold family.inside
  step as ⟨y, hy⟩
  rw [← hy] at ek ew
  have ly : y.w.val.length = s.k := by rw [← ints_length, ew, List.length_map, lw]
  step as ⟨n, hn⟩
  have hn : n.val = s.k + 1 := by simpa [ly] using hn
  unfold family.inside_loop
  refine index_loop _ (fun j (r : I64) => 1 ≤ j ∧ r.val = (∑ t ∈ Ico 1 j, term ρ s.k u.val t : ℕ) ∧ r.val ≤ 2 ^ 24 * j) _ _ _ _
    (by simp [hn]) (by simp) ?_ ?_
  · rintro j it it' r hj e ⟨j1, hr, br⟩
    simp only [family.inside_loop.body, e, bind_tc_ok, lift]
    step as ⟨i48, h48⟩
    refine spec_bind (vec_read y.w i48 (by omega)) fun w hw => ?_
    have ew' : w.val = ρ.w s.k j.val := by
      have := congrArg (·[i48.val]?) ew
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show i48.val < y.w.val.length by omega),
        List.getElem?_eq_getElem (show i48.val < s.w.length by omega), Option.map_some, Option.some.injEq] at this
      rw [hw, getElem!_pos y.w.val _ (by omega), this, we _ (by omega), ← h48, getElem!_pos s.w _ (by omega)]
    have bw : ρ.w s.k j.val < 2 ^ 10 := by rw [we _ (by omega)]; exact wb _ (get_mem (by omega))
    step as ⟨i50, h50⟩
    step as ⟨i51, h51⟩
    refine spec_bind (choose_spec i50 i51 (by omega)) fun c1 e1 => spec_bind (g_spec h) fun g' eg => ?_
    step as ⟨i54, h54⟩
    step as ⟨i55, h55⟩
    refine spec_bind (choose_spec i54 i55 (by omega)) fun c2 e2 => ?_
    have b1 : c1.val ≤ 2 ^ 7 := e1 ▸ choose_le (by omega)
    have b2 : c2.val ≤ 2 ^ 7 := e2 ▸ choose_le (by omega)
    have b3 : c1.val * c2.val ≤ 2 ^ 7 * 2 ^ 7 := Nat.mul_le_mul b1 b2
    step as ⟨i57, h57⟩
    have e58 : (UScalar.hcast .I64 i57).val = i57.val := by rw [UScalar.hcast_val_eq]; exact b64 (by rw [abs_lt]; omega)
    have et : w.val * (UScalar.hcast .I64 i57).val = (term ρ s.k u.val j.val : ℕ) := by
      rw [e58, ew', h57, e1, e2, h50, h51, h54, h55, eg, ek, term]; push_cast; rfl
    have bt : term ρ s.k u.val j.val ≤ 2 ^ 10 * (2 ^ 7 * 2 ^ 7) :=
      Nat.mul_le_mul bw.le (Nat.mul_le_mul (choose_le (by omega)) (choose_le (by omega)))
    step as ⟨i59, h59⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, by omega, ?_, by omega⟩
    rw [hs1, h59, et, hr, sum_Ico_succ_top j1]; push_cast; rfl
  · rintro it it' r e ⟨-, hr, br⟩
    simp only [family.inside_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, hn]; rfl, by omega⟩
theorem piece_weight_spec (h : IsRow x ρ) (u : Usize) (hu : 1 ≤ u.val ∧ u.val ≤ ρ.g) :
    family.piece_weight x u ⦃ r => r.val = ρ.pieceWeight u.val ⦄ := by
  have l := h.forall₂.length_eq
  have ls := h.counted.sizes.2.1
  have hg := h.counted.g
  obtain ⟨ho, hd⟩ := h.counted.odd
  unfold family.piece_weight family.piece_weight_loop
  refine spec_bind (index_loop _ (fun a (r : I64) => r.val = (((ρ.sizes.take a).map fun s => ∑ j ∈ Icc 1 s.k, term ρ s.k u.val j).sum : ℕ) ∧
    r.val ≤ 2 ^ 27 * a) (fun r : I64 => r.val = ((ρ.sizes.map fun s => ∑ j ∈ Icc 1 s.k, term ρ s.k u.val j).sum : ℕ) ∧ r.val ≤ 2 ^ 30)
    _ _ _ (by simp) (by simp) ?_ ?_) fun sum ⟨es, bs⟩ => ?_
  · rintro a it it' r ha e ⟨hr, br⟩
    have ha : a.val < ρ.sizes.length := by simpa [l] using ha
    simp only [family.piece_weight_loop.body, e, bind_tc_ok]
    refine spec_bind (inside_spec h a u ha hu) fun y ⟨hy, by'⟩ => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [hz, hr, hy, List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.cast_add]
  · rintro it it' r e ⟨hr, br⟩
    simp only [family.piece_weight_loop.body, e, bind_tc_ok]
    have el : x.sizes.len.val = ρ.sizes.length := by simp [l]
    rw [el] at hr br
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_length] at hr, by omega⟩
  refine spec_bind (den_spec h) fun d ed => ?_
  simp only [lift, bind_tc_ok]
  have e1 : (UScalar.hcast .I64 d).val = ρ.den := by rw [UScalar.hcast_val_eq, ed]; exact b64 (by rw [abs_lt]; omega)
  have e2 : (UScalar.hcast .I64 u).val = u.val := by rw [UScalar.hcast_val_eq]; exact b64 (by rw [abs_lt]; omega)
  step as ⟨sh, hsh⟩
  have e3 : sh.val = (ρ.den / u.val : ℕ) := by rw [hsh, e1, e2, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; rfl
  have b3 : ρ.den / u.val ≤ ρ.den := Nat.div_le_self _ _
  refine spec_bind (odd_spec h) fun o eo => ?_
  have e4 : (UScalar.hcast .I64 o).val = ρ.odd := by rw [UScalar.hcast_val_eq, eo]; exact b64 (by rw [abs_lt]; omega)
  have b5 : 0 ≤ (UScalar.hcast .I64 o).val * sum.val ∧ (UScalar.hcast .I64 o).val * sum.val ≤ 2 ^ 37 := by
    rw [e4]; rcases ho with z | z <;> rw [z] <;> omega
  step as ⟨i7, h7⟩
  step as ⟨r, hr⟩
  rw [hr, h7, e3, e4, es]; rfl
theorem piece_weights_spec (h : IsRow x ρ) : family.piece_weights x
    ⦃ r => r.val.length = ρ.g + 1 ∧ ∀ u, 1 ≤ u → u ≤ ρ.g → (r.val[u]!).val = ρ.pieceWeight u ⦄ := by
  have big := @usize_big
  have hg := h.counted.g
  have := h.t
  unfold family.piece_weights
  refine spec_bind (g_spec h) fun a ha => ?_
  rw [if_neg (show ¬ x.t < a from fun c => by have : x.t.val < a.val := c; omega)]
  refine spec_bind (g_spec h) fun most hm => ?_
  step as ⟨out, ho⟩
  step as ⟨n, hn⟩
  unfold family.piece_weights_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec I64) => 1 ≤ k ∧ r.val.length = k ∧ ∀ u, 1 ≤ u → u < k → (r.val[u]!).val = ρ.pieceWeight u)
    _ _ _ _ (by simp; omega) ⟨by simp, by simp [ho], fun u _ c => by simp at c; omega⟩ ?_ ?_
  · rintro u it it' r hu e ⟨u1, lr, hr⟩
    simp only [family.piece_weights_loop.body, e, bind_tc_ok]
    refine spec_bind (piece_weight_spec h u (by omega)) fun w hw => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by omega, by simp [hz, lr], fun t t1 t2 => ?_⟩
    by_cases c : t = u.val
    · rw [hz, c, getElem!_pos _ _ (by simp [lr]), List.getElem_append_right (by omega)]; simp [lr, hw]
    · rw [hz, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← hr t t1 (by omega), getElem!_pos r.val t (by omega)]
  · rintro it it' r e ⟨-, lr, hr⟩
    simp only [family.piece_weights_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, fun u u1 u2 => hr u u1 (by omega)⟩
theorem noise_weight_spec (h : IsRow x ρ) {a set G S} (ha : IsSet a G) (hs : IsSet set S) (hG : G.length ≤ 7)
    (hu : 1 ≤ (G ∩ S).length ∧ (G ∩ S).length ≤ min G.length ρ.T) :
    family.noise_weight x a set ⦃ r => r.val = ρ.noiseWeight G.length (G ∩ S).length ⦄ := by
  obtain ⟨ho, hd⟩ := h.counted.odd
  have b := abs_le.1 ((rows_weigh ρ h.1).2.1 _ hG (G ∩ S).length (by omega))
  unfold family.noise_weight
  refine spec_bind (odd_spec h) fun o eo => ?_
  simp only [lift, bind_tc_ok]
  have e4 : (UScalar.hcast .I64 o).val = ρ.odd := by rw [UScalar.hcast_val_eq, eo]; exact b64 (by rw [abs_lt]; omega)
  step as ⟨n, hn⟩
  refine spec_bind (size_spec ha) fun k ek => spec_bind (size_spec (ha.inter hs.1)) fun u eu => ?_
  refine spec_bind (weight_spec h k u (by rw [ek, eu]; exact hu)) fun w ew => ?_
  have e5 : n.val * w.val = ρ.noiseWeight G.length (G ∩ S).length := by rw [hn, e4, ew, ek, eu]; rfl
  have mx : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
  have mn : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
  refine spec_mono (I64.mul_spec (by omega) (by omega)) fun r hr => by rw [hr, e5]
end Sh
end Refine.RimeEarned.Pieces
