import Refine.Glaze.Proof.Normal.Series
import Refine.Glaze.Proof.Draw
import Refine.Glaze.Statement.Parts.Comb
/-! # The comb -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx Nm
namespace Cm
theorem table : nats tables.COMB.val = Glaze.combIntegers := by unfold tables.COMB; decide +kernel
/-- The count of leading ones among the first k bits. -/
def ones (p : ℕ → Bool) (k : ℕ) : ℕ := ((List.range k).takeWhile p).length
theorem ones_le (p k) : ones p k ≤ k := (List.takeWhile_prefix p).length_le.trans (by simp)
theorem ones_succ (p k) : ones p (k + 1) = if ones p k = k ∧ p k then k + 1 else ones p k := by
  unfold ones
  rw [List.range_succ, List.takeWhile_append, List.length_range]
  by_cases h : ((List.range k).takeWhile p).length = k <;> by_cases c : p k <;> simp [h, c]
theorem chain_spec {f i} (d) (h : Gives d f i) (n : Usize) (hn : n.val < 2 ^ 20) :
    comb.exponential_loop0 ⟨0#usize, n⟩ d 0#u64 1#u64 ⦃ d' k o => Gives d' f (i + 8 * n.val) ∧ k.val = ones (fairBit f i) n.val ∧
      o.val = if k.val = n.val then 1 else 0 ⦄ := by
  unfold comb.exponential_loop0
  refine index_loop _ (fun t (s : draw.Draw × U64 × U64) => Gives s.1 f (i + 8 * t) ∧ s.2.1.val = ones (fairBit f i) t ∧
    s.2.2.val = if s.2.1.val = t then 1 else 0) _ _ _ _ (by simp) ⟨h, rfl, rfl⟩ ?_ ?_
  · rintro t it it' ⟨d, k, o⟩ ht e ⟨g, a1, a2⟩
    dsimp only at g a1 a2
    simp only [comb.exponential_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, d1, ex, g1⟩
    have le := ones_le (fairBit f i) t.val
    have vo : (o &&& x).val = if k.val = t.val ∧ fairBit f i t.val then 1 else 0 := by
      rw [UScalar.val_and, a2, fairBit, ← ex]
      by_cases c : k.val = t.val
      · simp only [c, if_true, Nat.one_and_eq_mod_two, true_and, decide_eq_true_eq]; split <;> omega
      · simp [c]
    have ht : t.val < n.val := ht
    have : (o &&& x).val ≤ 1 := by rw [vo]; split <;> omega
    step as ⟨k1, ek⟩
    have v1 : k1.val = ones (fairBit f i) (t.val + 1) := by rw [ek, vo, ones_succ, ← a1]; split <;> omega
    refine ⟨_, rfl, g1, v1, ?_⟩
    show (o &&& x).val = if k1.val = t.val + 1 then 1 else 0
    rw [ek, vo]; split <;> split <;> omega
  · rintro it it' ⟨d, k, o⟩ e a
    simp only [comb.exponential_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
theorem point_spec (j : U64) (hj : j.val < 128) (n : Usize) (hn : n.val = 128) :
    comb.exponential_loop1 ⟨0#usize, n⟩ j 0#u64 ⦃ p => p.val = Glaze.combIntegers.getD j.val 0 ⦄ := by
  unfold comb.exponential_loop1
  refine index_loop _ (fun t (p : U64) => p.val = if j.val < t then Glaze.combIntegers.getD j.val 0 else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro t it it' p ht e a
    have ht : t.val < 128 := hn ▸ ht
    simp only [comb.exponential_loop1.body, e, bind_tc_ok, lift]
    have vt : (UScalar.cast .U64 t).val = t.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step with zero_mask as ⟨m, hm⟩
    have hm : Mask m (j.val = t.val) := hm.congr (by rw [UScalar.val_xor, vt]; exact Nat.xor_eq_zero_iff)
    step as ⟨x, ex⟩
    have vx : x.val = Glaze.combIntegers.getD t.val 0 := by
      rw [← table, ex, nats, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, a, hm.and_left, vx]
    by_cases c : j.val = t.val
    · rw [if_neg (by omega), if_pos c, if_pos (by omega), Nat.zero_or, c]
    · rw [if_neg c, Nat.or_zero]; exact if_congr (by omega) rfl rfl
  · rintro it it' p e a
    simp only [comb.exponential_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a.trans (if_pos (hn ▸ hj))⟩
theorem add_spec' (a b : U64) : comb.add a b ⦃ r => r.val = (a.val + b.val) % Moulin.P ⦄ := by
  unfold comb.add
  step as ⟨x, c1, e1⟩
  step as ⟨y, c2, e2⟩
  step as ⟨z, c3, e3⟩
  step as ⟨r, e⟩
  rw [e, e3, e1, e2, ← Nat.cast_add, ZMod.val_natCast]
theorem exponential_spec {f i} (d) (h : Gives d f i) (n : Usize) (far : U64) (hn : n.val < 2 ^ 20) :
    comb.exponential d n far ⦃ e d' => e.val = exponential f i n.val far.val ∧ Gives d' f (i + 8 * (n.val + 1)) ⦄ := by
  unfold comb.exponential
  step with chain_spec d h n hn as ⟨d1, k, o, g1, ek, eo⟩
  step as ⟨x, d2, ex, g2⟩
  simp only [lift, bind_tc_ok]
  have vj := and_low (x := x) (m := 127#u64) (k := 7) rfl
  step with point_spec (x &&& 127#u64) (by omega) (Array.to_slice tables.COMB).len (by simp) as ⟨p, ep⟩
  have unit : params.UNITS_PER_LN2 ⦃ u => u.val = 3 * 2 ^ 37 ⦄ := by
    unfold params.UNITS_PER_LN2; step as ⟨u, e⟩; rw [e, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits])
  step with unit as ⟨u, eu⟩
  have le := ones_le (fairBit f i) n.val
  have : k.val * u.val ≤ 2 ^ 20 * (3 * 2 ^ 37) := Nat.mul_le_mul (by omega) eu.le
  step as ⟨a, ea⟩
  step with add_spec' a p as ⟨near, en⟩
  step with zero_mask as ⟨m, hm⟩
  have hm : Mask m (k.val = n.val) := hm.congr (by
    rw [UScalar.val_xor, eo, Nat.xor_eq_zero_iff]; show _ = 1 ↔ _; split <;> omega)
  refine ⟨?_, g2⟩
  have pick : near ^^^ (m &&& (near ^^^ far)) = if k.val = n.val then far else near := by
    rw [← hm.swap_left near far]
    refine ueq ?_
    show near.bv ^^^ (m.bv &&& _) = near.bv ^^^ (_ &&& m.bv)
    rw [BitVec.and_comm]
  rw [pick, exponential, ← ones, ← ek, ← ex]
  split
  · rfl
  · rw [en, ea, eu, ep, vj]; rfl
theorem foldlM_from {τ : Type} (a : ℕ) (g : τ → Option τ) (n : ℕ) (t : τ) :
    (List.range' 0 n).foldlM (fun p _ => g p) t = (List.range' a n).foldlM (fun p _ => g p) t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_concat, List.range'_concat, List.foldlM_append, List.foldlM_append, ih]; rfl
theorem share_runs {f i} (d) (h : Gives d f i) (v : U64) (t : Usize) (ht : 1 ≤ t.val) :
    Runs (comb.share d v t) (draws (below Moulin.P f) (t.val - 1) i) fun r y =>
      (∃ last < Moulin.P, nats r.1.val = y.1 ++ [last]) ∧ (((nats r.1.val).sum : ℕ) : F) = v.val ∧ Gives r.2 f y.2 := by
  unfold comb.share
  refine Runs.step ?_; step as ⟨l0, c0, e0⟩
  have loop : Runs (comb.share_loop ⟨1#usize, t⟩ d (alloc.vec.Vec.with_capacity U64 t) l0) (draws (below Moulin.P f) (t.val - 1) i)
      fun r y => nats r.2.1.val = y.1 ∧ y.1.length = t.val - 1 ∧ Canon r.2.2 ∧ fp r.2.2 + (y.1.sum : ℕ) = v.val ∧ Gives r.1 f y.2 := by
    unfold comb.share_loop
    rw [draws_eq_foldlM, foldlM_from 1]
    refine Runs.index_loop _ _ (fun k (s : draw.Draw × Vec U64 × Fp) (y : List ℕ × ℕ) => nats s.2.1.val = y.1 ∧
      y.1.length = k - 1 ∧ Canon s.2.2 ∧ fp s.2.2 + (y.1.sum : ℕ) = v.val ∧ Gives s.1 f y.2) _ 1#usize t _ _ ht
      ⟨rfl, rfl, c0, by simpa using e0, h⟩ ?_ ?_
    · rintro k it it' ⟨d, out, last⟩ ⟨xs, j⟩ k1 k2 e ⟨a1, a2, a3, a4, g⟩
      dsimp only at a1 a2 a3 a4 g ⊢
      simp only [comb.share_loop.body, e, bind_tc_ok]
      refine Runs.step ?_; step as ⟨P, eP⟩
      have r := below_runs d P g (by rw [eP]; decide) (by rw [eP]; decide)
      rw [eP] at r
      refine Runs.map r ?_
      rintro ⟨s, d1⟩ ⟨x, j'⟩ _ ⟨b1, g1⟩
      dsimp only at b1 g1
      step as ⟨w, c1, e1⟩
      step as ⟨l, c2, e2⟩
      have : out.val.length = k.val - 1 := by rw [← a2, ← a1]; simp
      have k1 : 1 ≤ k.val := k1
      step as ⟨o, eo⟩
      refine ⟨_, rfl, by rw [← b1, ← a1]; simp [eo, nats], by simp; omega, c2, ?_, g1⟩
      show fp l + ((xs ++ [x]).sum : ℕ) = _
      rw [e2, e1, b1, List.sum_append, List.sum_singleton, Nat.cast_add, ← a4]; ring
    · rintro it it' ⟨d, out, last⟩ y e a
      simp only [comb.share_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  cases e : draws (below Moulin.P f) (t.val - 1) i with
  | none => rw [e] at loop; rw [show comb.share_loop _ _ _ _ = .div from loop]; show _ = _; simp
  | some y =>
    rw [e] at loop
    refine Runs.some (spec_bind loop ?_)
    rintro ⟨d1, out, last⟩ ⟨a1, a2, a3, a4, g⟩
    dsimp only at a1 a3 a4 g
    step as ⟨x, ex⟩
    have : out.val.length = t.val - 1 := by rw [← a2, ← a1]; simp
    step as ⟨o, eo⟩
    have no : nats o.val = y.1 ++ [x.val] := by rw [eo, ← a1]; simp [nats]
    refine ⟨⟨_, ex ▸ ZMod.val_lt _, no⟩, ?_, g⟩
    rw [no, List.sum_append, List.sum_singleton, Nat.cast_add, ex, ZMod.natCast_zmod_val, add_comm, a4]
end Cm
theorem combs : Combs := ⟨Cm.table, fun d _ _ g => ⟨Cm.exponential_spec d g, Cm.share_runs d g⟩⟩

end Refine.Glaze
