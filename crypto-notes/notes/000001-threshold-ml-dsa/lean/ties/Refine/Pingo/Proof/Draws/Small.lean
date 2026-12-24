import Refine.Pingo.Proof.Draws.Wide
import Refine.Pingo.Proof.Squares.Words
import Refine.Glaze.Proof.Rotation.Loops
/-! # Products of short polynomials -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Finset Sq
abbrev Ints := Std.Array I64 256#usize

/-- The coefficients of y, continued with X^256 = -1. -/
def ext (y : Fin 256 → ℤ) (m : ℤ) : ℤ := (if 0 ≤ m ∧ m < 256 then 1 else -1) * y (.ofNat 256 (m % 256).toNat)
def atN (x : Fin 256 → ℤ) (i : ℕ) : ℤ := x (.ofNat 256 i)
theorem ext_le {y : Fin 256 → ℤ} {B : ℤ} (h : ∀ i, |y i| ≤ B) (m : ℤ) : |ext y m| ≤ B := by
  unfold ext; split <;> simpa using h _
theorem ext_pos (y : Fin 256 → ℤ) (j : Fin 256) (m : ℤ) (h : m = j.val) : ext y m = y j := by
  have := j.2
  rw [ext, if_pos (by omega), one_mul]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem ext_neg (y : Fin 256 → ℤ) (j : Fin 256) (m : ℤ) (h : m = j.val - 256 ∨ m = j.val + 256) : ext y m = -y j := by
  have := j.2
  rw [ext, if_neg (by omega), neg_one_mul]; congr 2; exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem spin_ext (x y : Fin 256 → ℤ) (k : Fin 256) : spin x y k = ∑ i ∈ range 256, atN x i * ext y (k.val - i) := by
  rw [spin, ← Fin.sum_univ_eq_sum_range (fun i => atN x i * ext y (k.val - i)) 256, ← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun e _ => ?_
  have v : (k - e).val = (256 - e.val + k.val) % 256 := Fin.val_sub k e
  have := e.2; have := k.2
  have a : atN x e.val = x e := by rw [atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Int.cast_id, a]
  by_cases c : e.val ≤ k.val
  · rw [if_pos (by rw [Fin.le_def]; omega), ext_pos y (k - e) _ (by omega)]
  · rw [if_neg (by rw [Fin.le_def]; omega), ext_neg y (k - e) _ (by omega)]; ring
theorem ints_at {ty} {l : List (IScalar ty)} {x : Fin 256 → ℤ} (h : IntsAre l x) (i : ℕ) (hi : i < 256) : (l[i]!).val = atN x i := by
  have l1 : l.length = 256 := by have := congrArg List.length h; rwa [ints, List.length_map, List.length_ofFn] at this
  have := congrArg (·[i]!) h
  simp only [ints] at this
  rw [getElem!_pos _ _ (by rw [List.length_map]; omega), getElem!_pos _ _ (by rw [List.length_ofFn]; omega), List.getElem_map, List.getElem_ofFn] at this
  rw [getElem!_pos _ _ (by omega), this, atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem ints_of {ty} {l : List (IScalar ty)} {x : Fin 256 → ℤ} (hl : l.length = 256) (h : ∀ k : Fin 256, (l[k.val]!).val = x k) : IntsAre l x := by
  refine List.ext_getElem (by rw [ints, List.length_map, List.length_ofFn, hl]) fun i h1 h2 => ?_
  have hi : i < 256 := by rwa [List.length_ofFn] at h2
  have := h ⟨i, hi⟩
  rw [getElem!_pos _ _ (by dsimp only; omega)] at this
  simp only [ints, List.getElem_map, List.getElem_ofFn]; exact this
theorem N_val : wide.N = 256#usize := by simp [wide.N]
theorem narrow (x : I64) (h : |x.val| < 2 ^ 31) : (IScalar.cast .I64 (IScalar.cast .I32 x)).val = x.val := by
  have a : (IScalar.cast .I32 x).val = x.val := by rw [IScalar.cast_val_eq]; exact Glaze.Rotation.bmod_small (k := 31) h
  rw [IScalar.cast_val_eq, a]; exact Glaze.Rotation.bmod_small (k := 31) h
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact Glaze.Rotation.bmod_small (k := 63) h
/-- One more product of short values. -/
theorem more (s x y : I64) (n : ℕ) (hn : n < 256) (hs : |s.val| ≤ n * (2 ^ 55 - 2 ^ 26)) (hx : |x.val| < 2 ^ 29) (hy : |y.val| ≤ 2 ^ 26) :
    let r := core.num.I64.wrapping_add s (core.num.I64.wrapping_mul (IScalar.cast .I64 (IScalar.cast .I32 x)) (IScalar.cast .I64 (IScalar.cast .I32 y)))
    r.val = s.val + x.val * y.val ∧ |r.val| ≤ (n + 1 : ℕ) * (2 ^ 55 - 2 ^ 26) := by
  have p : |x.val * y.val| ≤ 2 ^ 55 - 2 ^ 26 := by rw [abs_mul]; exact (mul_le_mul (show |x.val| ≤ 2 ^ 29 - 1 by omega) hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 (IScalar.cast .I32 x)) (IScalar.cast .I64 (IScalar.cast .I32 y))).val = x.val * y.val := by
    rw [core.num.I64.wrapping_mul_val_eq, narrow x (by omega), narrow y (by omega)]; exact Glaze.Rotation.bmod_small (k := 63) (by omega)
  have t : |s.val + x.val * y.val| ≤ (n + 1 : ℕ) * (2 ^ 55 - 2 ^ 26) := (abs_add_le _ _).trans (by push_cast; linarith)
  have : (n : ℤ) ≤ 255 := by omega
  intro r
  have e : r.val = s.val + x.val * y.val := by rw [add64 _ _ (by rw [m]; push_cast at t; linarith), m]
  exact ⟨e, e ▸ t⟩
theorem wipe64 {N : Usize} (a : Std.Array I64 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  simp [hm]

theorem turned_spec (b : Ints) (y) (hb : IntsAre b.val y) (hy : ∀ i, |y i| ≤ 2 ^ 26) :
    wide.turned b ⦃ t => ∀ n : ℕ, n < 512 → (t.val[n]!).val = ext y (255 - n) ⦄ := by
  unfold wide.turned wide.turned_loop
  rw [N_val]
  refine index_loop _ (fun k (t : Std.Array I64 512#usize) => ∀ n : ℕ, n < 512 → 255 - n % 256 < k → (t.val[n]!).val = ext y (255 - n)) _ _ _ _
    (by simp) (fun _ _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro j it it' t hj e h
    have hj : j.val < 256 := by simpa using hj
    simp only [wide.turned_loop.body, e, bind_tc_ok, N_val]
    step with get_spec b j (by simpa using hj) as ⟨x, hx⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with upd_spec t i2 x (by scalar_tac) as ⟨t1, ht1⟩
    step with get_spec b j (by simpa using hj) as ⟨x', hx'⟩
    have vx : x.val = y ⟨j.val, hj⟩ := by rw [hx, ints_at hb _ hj, atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
    have bx := abs_le.1 (vx ▸ hy ⟨j.val, hj⟩)
    rw [← hx] at hx'; subst hx'
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨z, hz⟩
    step with upd_spec t1 i6 z (by scalar_tac) as ⟨t2, ht2⟩
    refine ⟨_, rfl, fun n hn c => ?_⟩
    rw [ht2, set_get _ _ _ _ (by scalar_tac), ht1, set_get _ _ _ _ (by scalar_tac)]
    split_ifs with c1 c2
    · rw [hz, vx, ext_neg y ⟨j.val, hj⟩ _ (.inl (by dsimp only; omega))]
    · rw [vx, ext_pos y ⟨j.val, hj⟩ _ (by dsimp only; omega)]
    · exact h n hn (by omega)
  · intro it it' t e h
    simp only [wide.turned_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun n hn => h n hn (by simp; omega)⟩

theorem add_small_spec (a b out : Ints) (x y z : Fin 256 → ℤ) (ha : IntsAre a.val x) (hb : IntsAre b.val y) (ho : IntsAre out.val z)
    (bx : ∀ i, |x i| < 2 ^ 29) (by' : ∀ i, |y i| ≤ 2 ^ 26) (bz : ∀ k, |z k + spin x y k| < 2 ^ 63) :
    wide.add_small a b out ⦃ r => IntsAre r.val fun k => z k + spin x y k ⦄ := by
  unfold wide.add_small
  step with turned_spec b y hb by' as ⟨t, ht⟩
  have main : wide.add_small_loop0 ⟨0#usize, wide.N⟩ a out t ⦃ r => IntsAre r.val fun k => z k + spin x y k ⦄ := by
    unfold wide.add_small_loop0
    rw [N_val]
    refine spec_mono (fill_loop _ (fun k v => v.val = atN z k + ∑ i ∈ range 256, atN x i * ext y (k - i)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
    · intro k it it' o _ hk e _ same
      have hk : k.val < 256 := by simpa using hk
      simp only [wide.add_small_loop0.body, e, bind_tc_ok, N_val, lift]
      step as ⟨i0, h0⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨row, hrow, lrow⟩
      have rv (i : ℕ) (hi : i < 256) : (row.val[i]!).val = ext y (k.val - i) := by
        rw [hrow, ← show (255 : ℤ) - (i1.val + i : ℕ) = k.val - i by omega, ← ht _ (by omega)]
        simp only [List.slice]
        rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]; simp
      have inner : wide.add_small_loop0_loop0 ⟨0#usize, 256#usize⟩ a row 0#i64 ⦃ s =>
          s.val = ∑ i ∈ range 256, atN x i * ext y (k.val - i) ∧ |s.val| ≤ 256 * (2 ^ 55 - 2 ^ 26) ⦄ := by
        unfold wide.add_small_loop0_loop0
        refine index_loop _ (fun n (s : I64) => s.val = ∑ i ∈ range n, atN x i * ext y (k.val - i) ∧ |s.val| ≤ n * (2 ^ 55 - 2 ^ 26)) _ _ _ _
          (by simp) (by simp) ?_ ?_
        · intro i it it' s hi e ⟨s1, s2⟩
          have hi : i.val < 256 := by simpa using hi
          simp only [wide.add_small_loop0_loop0.body, e, bind_tc_ok, lift]
          step with get_spec a i (by simpa using hi) as ⟨u, hu⟩
          have : i.val < row.val.length := by scalar_tac
          step as ⟨w, hw⟩
          rw [← getElem!_pos row.val _ this] at hw
          have vu : u.val = atN x i := by rw [hu, ints_at ha _ hi]
          have vw : w.val = ext y (k.val - i.val) := by rw [hw, rv _ hi]
          obtain ⟨m1, m2⟩ := more s u w i.val hi s2 (vu ▸ bx _) (vw ▸ ext_le by' _)
          exact ⟨_, rfl, by rw [m1, sum_range_succ, s1, vu, vw], m2⟩
        · intro it it' s e h
          simp only [wide.add_small_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, h.1, h.2⟩
      step with inner as ⟨s, s1, s2⟩
      step with get_spec o k (by simpa using hk) as ⟨u, hu⟩
      step with upd_spec o k _ (by simpa using hk) as ⟨o', ho'⟩
      have vu : u.val = atN z k := by rw [hu, same _ (.inr le_rfl), ints_at ho _ hk]
      have := bz ⟨k.val, hk⟩
      rw [spin_ext, show z ⟨k.val, hk⟩ = atN z k by rw [atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)] at this
      refine ⟨_, ?_, by rw [ho']⟩
      rw [add64 _ _ (by rw [vu, s1]; exact this), vu, s1]
    · intro it it' o e
      simp [wide.add_small_loop0.body, e]
    · refine ints_of (by simp) fun k => ?_
      rw [hr.1 k.val (by simp) (by simp), spin_ext, atN]; congr 2; exact Fin.ext (by simp only [Fin.ofNat]; omega)
  step with main as ⟨r, hr⟩
  step with wipe64 t
  exact hr
end Dr

end Refine.Pingo
