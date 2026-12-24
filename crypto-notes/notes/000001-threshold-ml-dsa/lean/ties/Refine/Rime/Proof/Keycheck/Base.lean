import Refine.Rime.Proof.Keycheck.Word
import Rime.Model.FewerAttempts
/-! # Bounds under which the key check and the accept test are exact, and inner products -/
namespace Rime.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime

/-- Each value has size B at most. -/
def Small {ι : Type} (B : ℕ) (f : ι → ℤ) : Prop := ∀ i, (f i).natAbs ≤ B
/-- Both parts have values of size B at most. -/
def Both (B : ℕ) (x : Pair) : Prop := Small B x.1 ∧ Small B x.2
/-- The table t holds the thresholds of the accept test for Z. -/
def TrialsAre (t : Array U64 64#usize) (Z : ℕ) : Prop := ∀ j : Fin 64, ((t.val[j.val]!).val : ℤ) = (powers Z 64 192).getD j 0
/-- The table t is that of the floor rule for Z, and its entries lie below 2^96. -/
def ExpsAre (t : Array U128 80#usize) (Z : ℕ) : Prop :=
  ∀ j : Fin 80, ((t.val[j.val]!).val : ℤ) = (powers (2 ^ 32 * Z) 80 160).getD j 0 ∧ (t.val[j.val]!).val < 2 ^ 96
/-- The integers of the key check keep each word of the code inside its type. -/
def Tame (nb nom lam : ℕ) (off : ℤ) : Prop :=
  nb ≤ 9 ∧ 0 < nom ∧ nom < 2 ^ 63 ∧ 4352 * 4 ^ nb * (2 ^ 88 / nom) ≤ 2 ^ 90 ∧ lam ≤ 64 ∧ off.natAbs ≤ 2 ^ 40
instance (nb nom lam : ℕ) (off : ℤ) : Decidable (Tame nb nom lam off) := by unfold Tame; infer_instance
theorem rows_tame : ∀ ρ ∈ allowed, Tame ρ.nb ρ.nom ρ.tilt ρ.off ∧ 2 ^ 30 ≤ ρ.Z ∧ ρ.Z < 2 ^ 60 ∧ ρ.L ≤ 6 ∧ ρ.lnMZ < 2 ^ 40 :=
  anyK (by decide +kernel) fun _ _ x => x
/-- A share that passes the key check is short. -/
theorem keyCheck_small {nb nom lam : ℕ} {off : ℤ} {N : Pair} (h : keyCheck nb nom lam off N = true) : Both (2 ^ nb) N := by
  simp only [keyCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : ∀ x : ℤ, -2 ^ nb ≤ x ∧ x < 2 ^ nb → x.natAbs ≤ 2 ^ nb := fun x hx => by
    zify; exact abs_le.2 ⟨hx.1, hx.2.le⟩
  exact ⟨fun i => e _ (h.1.1 i), fun i => e _ (h.1.2 i)⟩
theorem small_iff_size {n : ℕ} (B : ℕ) (f : Fin n → ℤ) : Small B f ↔ size f ≤ B := size_le_iff.symm
/-- A product with a challenge of weight w. -/
theorem Small.scale {n B w : ℕ} {c : Fin 256 → ℤ} (hc : ∑ k, |c k| ≤ w) {v : Vec n ℤ} (hv : Small B v) : Small (w * B) (scale c v) :=
  (small_iff_size _ _).2 ((size_scale_le hc v).trans (Nat.mul_le_mul_left _ ((small_iff_size _ _).1 hv)))

namespace Kern
theorem index_get {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx => by rw [hx, getElem!_pos a.val i.val (by simpa using h)]
theorem slice_get {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun x hx => by rw [hx, getElem!_pos a.val i.val h]
theorem get_set {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (x : T) (h : i.val < N.val) (m : ℕ) :
    (a.set i x).val[m]! = if m = i.val then x else a.val[m]! := by
  simp only [Array.set_val_eq]
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using h)]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
theorem index_pz (a : Poly) (i : Usize) (h : i.val < 256) : Array.index_usize a i ⦃ x => x.val = pz a ⟨i.val, h⟩ ⦄ :=
  spec_mono (index_get a i (by simpa using h)) fun _ hx => hx ▸ rfl
theorem neg_spec (x : I32) (h : x.val.natAbs ≤ 2 ^ 31 - 1) : (-. x : Result I32) ⦃ y => y.val = -x.val ⦄ :=
  HNeg.hNeg.step x fun e => by scalar_tac
/-- A sum or a product that wraps is the sum or the product, if that fits 64 bits. -/
theorem wrapping_add_i64 (x y : I64) (h : (x.val + y.val).natAbs < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrapping_mul_i64 (x y : I64) (h : (x.val * y.val).natAbs < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem cast_32_64 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; show Int.bmod _ (2 ^ 32) = _; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
theorem cast_64_32 (x : I64) (h : x.val.natAbs < 2 ^ 31) : (IScalar.cast .I32 x).val = x.val := by
  rw [IScalar.cast_val_eq]; show Int.bmod _ (2 ^ 32) = _; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
theorem part_vz (n : ℕ) (v : List Poly) (l : Fin n) : part (vz n v) l = pz v[l.val]! := by
  funext k
  have := k.isLt
  simp only [part, vz, coef, pz, finProdFinEquiv_apply_val]
  rw [show (k.val + 256 * l.val) / 256 = l.val by omega, show (k.val + 256 * l.val) % 256 = k.val by omega]
theorem small_part {n B : ℕ} {v : List Poly} (h : Small B (vz n v)) {l : ℕ} (hl : l < n) : Small B (pz v[l]!) :=
  fun k => by rw [← part_vz n v ⟨l, hl⟩]; exact h _
theorem dot_vz {n : ℕ} (a b : List Poly) : dot (vz n a) (vz n b) = ∑ l ∈ range n, dot (pz a[l]!) (pz b[l]!) := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => dot (pz a[l]!) (pz b[l]!)) n, dot, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [← part_vz, ← part_vz]; rfl
end Kern
open Kern

theorem dot_spec (a b : Poly) {A B : ℕ} (ha : Small A (pz a)) (hb : Small B (pz b)) (h : 256 * (A * B) < 2 ^ 63) :
    arith.dot a b ⦃ r => r.val = dot (pz a) (pz b) ∧ r.val.natAbs ≤ 256 * (A * B) ⦄ := by
  unfold arith.dot arith.dot_loop
  refine range_loop _ 256 (fun i (x : I64) => x.val = ∑ k ∈ range i, (a.val[k]!).val * (b.val[k]!).val ∧
    x.val.natAbs ≤ i * (A * B)) _ _ _ rfl (by simp) (by exact ⟨by simp, by simp⟩) ?_ ?_
  · rintro i it it' s hi e ⟨h3, h4⟩
    unfold arith.dot_loop.body
    dsimp only at h3 h4 ⊢; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (index_pz a _ hi) fun x hx => spec_bind (index_pz b _ hi) fun y hy => ?_
    have hk : (x.val * y.val).natAbs ≤ A * B := by rw [Int.natAbs_mul, hx, hy]; exact Nat.mul_le_mul (ha _) (hb _)
    have hi' : (i.val + 1) * (A * B) ≤ 256 * (A * B) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hi'
    have hx' := cast_32_64 x
    have hy' := cast_32_64 y
    generalize IScalar.cast .I64 x = u at hx'
    generalize IScalar.cast .I64 y = v at hy'
    rw [← hx', ← hy'] at hk
    have hz := wrapping_mul_i64 u v (by omega)
    generalize core.num.I64.wrapping_mul u v = z at hz
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← hz] at hk
    rw [wrapping_add_i64 s z (by omega), sum_range_succ, add_mul, one_mul]
    exact ⟨by rw [h3, hz, hx', hy', hx, hy]; rfl, by omega⟩
  · rintro it s e ⟨h3, h4⟩
    unfold arith.dot_loop.body
    dsimp only at h3 h4 ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3.trans (Fin.sum_univ_eq_sum_range (fun k => (a.val[k]!).val * (b.val[k]!).val) 256).symm, h4⟩
theorem dots_spec {n : ℕ} (a b : Slice Poly) (hn : a.val.length = n) (hn' : n ≤ b.val.length) {A B : ℕ} (ha : Small A (vz n a.val))
    (hb : Small B (vz n b.val)) (h : n * 256 * A * B < 2 ^ 63) :
    arith.dots a b ⦃ r => r.val = dot (vz n a.val) (vz n b.val) ∧ r.val.natAbs ≤ n * 256 * A * B ⦄ := by
  rw [show n * 256 * A * B = n * (256 * (A * B)) by ring] at h ⊢
  unfold arith.dots arith.dots_loop
  refine range_loop _ n (fun i (s : I64) => s.val = ∑ l ∈ range i, dot (pz a.val[l]!) (pz b.val[l]!) ∧
    s.val.natAbs ≤ i * (256 * (A * B))) _ _ _ (by simpa using hn) (by simp) (by exact ⟨by simp, by simp⟩) ?_ ?_
  · rintro i it it' s hi e ⟨h3, h4⟩
    unfold arith.dots_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_get a _ (by omega)) fun x hx => spec_bind (slice_get b _ (by omega)) fun y hy => ?_
    have hi' : (i.val + 1) * (256 * (A * B)) ≤ n * (256 * (A * B)) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hi'
    refine spec_bind (dot_spec x y (A := A) (B := B) (hx ▸ small_part ha hi) (hy ▸ small_part hb hi) (by omega)) fun d ⟨d1, d2⟩ => ?_
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hz, sum_range_succ, h3, d1, hx, hy]
    · rw [add_mul, one_mul]; omega
  · rintro it s e ⟨h3, h4⟩
    unfold arith.dots_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3.trans (dot_vz a.val b.val).symm, h4⟩
theorem dots_vec {n : ℕ} (a b : alloc.vec.Vec Poly) (hn : a.val.length = n) (hn' : n ≤ b.val.length) {A B : ℕ}
    (ha : Small A (vz n a.val)) (hb : Small B (vz n b.val)) (h : n * 256 * A * B < 2 ^ 63) :
    arith.dots a.deref b.deref ⦃ r => r.val = dot (vz n a.val) (vz n b.val) ∧ r.val.natAbs ≤ n * 256 * A * B ⦄ := by
  have := dots_spec a.deref b.deref (n := n) (A := A) (B := B)
  rw [deref_val, deref_val] at this
  exact this hn hn' ha hb h
end Rime.Tie
