import CorrelatedParts.Proof.Embed
import CorrelatedParts.Proof.Linear
import CorrelatedParts.Statement.Signer
import RoomLocal.Tables.Proof.Glue
/-! # The premises on numbers at the rows -/
noncomputable section
namespace CorrelatedParts.Proof
open Common Common.Gauss Finset Real
open RoomLocal.Tables.Proof (two_rpow_le shifted)
set_option maxRecDepth 100000

theorem ϑ_small {w : ℝ} (h : 100 ≤ w) : ϑ w ≤ 1 / 2 ^ 200 := by
  have h1 := pi_sq_gt; have h2 := log_two_lt_d9
  refine (delta_antitone (by norm_num) (show 10 ≤ √w from le_sqrt_of_sq_le (by linarith))).trans
    ((delta_le_rpow (k := (200 : ℕ)) (by norm_num) (by nlinarith) (by push_cast; nlinarith)).trans_eq ?_)
  rw [rpow_neg zero_le_two, rpow_natCast, one_div]
theorem emb_small {N h : ℕ} {κ v : ℝ × ℝ} (hh : h ≤ 64) (w : 100 ≤ least₂ N κ v) : Λemb N h κ v < 1 / 2 ^ 101 := by
  have a := ϑ_small w
  have a0 : 0 ≤ ϑ (least₂ N κ v) := delta_nonneg _
  have b : (2 : ℝ) ^ (-112.8 : ℝ) ≤ 0.58 / 2 ^ 112 :=
    shifted (y := -0.8) (by norm_num) (two_rpow_le (a := 4) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have c : (h : ℝ) ≤ 64 := by exact_mod_cast hh
  have d := mul_le_mul c a a0 (by norm_num)
  unfold Λemb; norm_num at *; linarith
/-- The premises on the key, from tests on rational numbers. -/
theorem keeps_of {h f k₁ k₂ u₁ u₂ : ℕ} {a₁ a₂ w : ℚ} {ρ : ℝ × ℝ} (e₁ : ρ.1 ^ 2 = a₁) (e₂ : ρ.2 ^ 2 = a₂)
    (t : 2 ≤ h ∧ h ≤ 64 ∧ 100 ≤ w ∧ ∀ x ∈ [(k₁, u₁, a₁), (k₂, u₂, a₂)], 0 < x.1 ∧ 0 < x.2.1 ∧ 1 / 2 ^ 18 < x.2.2 ∧
      2 ^ 20 * x.2.2 ≤ h ^ 2 * (1 / x.1 + f / x.2.1 : ℚ)⁻¹ + h * x.2.1 ∧ w ≤ x.2.1 / 2 ∧ w ≤ (1 / x.1 + (h + f : ℕ) / x.2.1 : ℚ)⁻¹) :
    Keeps h f (k₁, k₂) (u₁, u₂) ρ ∧ w ≤ least₂ (h + f) (k₁, k₂) (u₁, u₂) ∧ Λemb (h + f) h (k₁, k₂) (u₁, u₂) < 1 / 2 ^ 101 := by
  obtain ⟨h2, h64, w0, t⟩ := t
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := t _ (List.mem_cons_self ..)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := t _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  dsimp only at b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
  have one {k u : ℕ} (a : w ≤ u / 2) (b : w ≤ (1 / k + (h + f : ℕ) / u : ℚ)⁻¹) : (w : ℝ) ≤ least (h + f) k u := 
    le_min ((Rat.cast_le.2 a).trans_eq (by push_cast; rfl)) ((Rat.cast_le.2 b).trans_eq (by push_cast; rfl))
  have two {k u : ℕ} {a : ℚ} (b : 2 ^ 20 * a ≤ h ^ 2 * (1 / k + f / u : ℚ)⁻¹ + h * u) : 2 ^ 20 * (a : ℝ) ≤ spread h f k u := by
    have := (Rat.cast_le (K := ℝ)).2 b
    unfold spread narrowed; push_cast at this ⊢; exact this
  have three {a : ℚ} (b : 1 / 2 ^ 18 < a) : 1 / 2 ^ 18 < (a : ℝ) := by have := (Rat.cast_lt (K := ℝ)).2 b; push_cast at this; exact this
  have l : (w : ℝ) ≤ least₂ (h + f) (k₁, k₂) (u₁, u₂) := le_min (one b5 b6) (one c5 c6)
  have s := emb_small h64 (le_trans (by exact_mod_cast w0) l)
  exact ⟨⟨h2, ⟨Nat.cast_pos.2 b1, Nat.cast_pos.2 c1, Nat.cast_pos.2 b2, Nat.cast_pos.2 c2⟩, ⟨e₁ ▸ three b3, e₂ ▸ three c3⟩, ⟨e₁ ▸ two b4, e₂ ▸ two c4⟩,
    s.le.trans (by norm_num)⟩, l, s⟩
theorem Λs_le (r : Row) (t : (r.N * (2 ^ 64 * r.K) * (2820 * (0.7423 / 2 ^ 92) + 3 / 2 ^ 118) + (r.N + 1) * (2816 * (0.7423 / 2 ^ 92) + 1 / 2 ^ 118) +
    2 * 2 ^ 64 * r.N ^ 2 * 1280 * (0.9331 / 2 ^ 105) : ℚ) ≤ 0.04) : r.Λs ≤ 0.04 := by
  have s1 : (2 : ℝ) ^ (-92.43 : ℝ) ≤ 0.7423 / 2 ^ 92 := shifted (y := -0.43) (by norm_num) (two_rpow_le (a := 43) (b := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have s2 : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 118 := shifted (y := -0.1) (by norm_num) (rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
  have s3 : (2 : ℝ) ^ (-105.1 : ℝ) ≤ 0.9331 / 2 ^ 105 := shifted (y := -0.1) (by norm_num) (two_rpow_le (a := 1) (b := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have := (Rat.cast_le (K := ℝ)).2 t
  push_cast at this
  refine le_trans ?_ (this.trans_eq (by norm_num))
  unfold Row.Λs Row.qa
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    (mul_le_mul_of_nonneg_left s3 (by positivity))
/-- The split of Proposition 2 is linear in `x`, since `x²` is rational. -/
def commonAt (h f : ℕ) (x : ℚ) : ℚ := (1 + x * (1 - 1 / ((h + f : ℕ) - 1)) - f / h) / (h + f : ℕ) ^ 2
def partAt (h f : ℕ) (x : ℚ) : ℚ := (1 + 2 * x + ((h + f : ℕ) - 1) * f / h) / (h + f : ℕ) ^ 2
theorem best_mem {h f : ℕ} {lo hi : ℚ} (h2 : 2 ≤ h) (t : 0 ≤ hi ∧ lo ^ 2 ≤ ((h + f : ℕ) - 1) * f / h ∧ ((h + f : ℕ) - 1) * f / h ≤ hi ^ 2) :
    (commonAt h f lo ≤ bestCommon h f ∧ bestCommon h f ≤ commonAt h f hi) ∧ (partAt h f lo ≤ bestPart h f ∧ bestPart h f ≤ partAt h f hi) ∧
      (partAt h f lo - commonAt h f lo : ℚ) ≤ bestPart h f - bestCommon h f ∧ bestPart h f - bestCommon h f ≤ (partAt h f hi - commonAt h f hi : ℚ) := by
  have a : (lo : ℝ) ≤ root h f := le_sqrt_of_sq_le (by exact_mod_cast t.2.1)
  have b : root h f ≤ hi := sqrt_le_iff.2 ⟨by exact_mod_cast t.1, by exact_mod_cast t.2.2⟩
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have n1 : (1 : ℝ) ≤ (h + f : ℕ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) f]
  have x2 : root h f ^ 2 = ((h + f : ℕ) - 1) * f / h := by rw [eq_div_iff (by linarith), mul_comm]; exact root_sq (by omega)
  have c : bestCommon h f = (1 + root h f * (1 - 1 / ((h + f : ℕ) - 1)) - f / h) / (h + f : ℕ) ^ 2 := by
    have : (f : ℝ) / h = root h f ^ 2 / ((h + f : ℕ) - 1) := by rw [x2]; field_simp
    rw [bestCommon, this]; ring
  have d : bestPart h f = (1 + 2 * root h f + ((h + f : ℕ) - 1) * f / h) / (h + f : ℕ) ^ 2 := by rw [bestPart, ← x2]; ring
  have i0 : (0 : ℝ) ≤ 1 / ((h + f : ℕ) - 1) := by positivity
  have i1 : (1 : ℝ) / ((h + f : ℕ) - 1) ≤ 1 := (div_le_one (by linarith)).2 n1
  simp only [c, d, commonAt, partAt, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, ← sub_div]
  generalize (1 : ℝ) / ((h + f : ℕ) - 1) = i at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> refine div_le_div_of_nonneg_right ?_ (sq_nonneg _) <;> nlinarith
theorem ceil_of {k : ℕ} {c lo hi : ℚ} {c' x : ℝ} (e : c' = c) (c0 : 0 ≤ c) (a : (lo : ℝ) ≤ x ∧ x ≤ hi) (t : k - 1 < c * lo ∧ c * hi ≤ k) : (k : ℤ) = ⌈c' * x⌉ := by
  have c1 : (0 : ℝ) ≤ c := by exact_mod_cast c0
  have t1 : (k : ℝ) - 1 < c * lo := by exact_mod_cast t.1
  have t2 : (c : ℝ) * hi ≤ k := by exact_mod_cast t.2
  rw [e, eq_comm, Int.ceil_eq_iff]; push_cast
  exact ⟨t1.trans_le (mul_le_mul_of_nonneg_left a.1 c1), (mul_le_mul_of_nonneg_left a.2 c1).trans t2⟩
/-- The root `x`, rounded down to twelve places. -/
def rootLo (h f : ℕ) : ℚ := Nat.sqrt ((h + f - 1) * f * 10 ^ 24 / h) / 10 ^ 12
theorem rowsFit : RowsFit := by
  refine ⟨rfl, fun r hr => ?_⟩
  have n := (by decide +kernel : ∀ r ∈ rows, let fair (a : ℕ) := (Rime.Lemmas.Sampler.ladder a 1).sum
    (AllLive.V₀ < r.V ∧ 0 < r.bnd ∧ 0 < r.m) ∧ r.h + r.f = r.N ∧ r.N < 2 * r.K + 3 ∧ r.bits ∈ [10, 11] ∧ r.K ≤ 2 ^ 16 ∧ 2 ≤ r.α ∧
    (∀ a ∈ [(32 * r.V, r.V), r.κ, r.v, (2 ^ 31, 1)], 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 ≤ 496 * 4 ^ 12 ∧ a.2 ≤ 496 * 4 ^ 12 ∧ 2289 + 20 * fair a.1 + 24 * fair a.2 ≤ 5440) ∧
    2 ≤ r.h ∧ r.tab.length = 20 * r.m + 2 ∧ ∀ x ∈ r.tab, x ≤ 2 ^ 63) r hr
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  have k := keeps_of (h := r.h) (f := r.f) (k₁ := r.κ.1) (k₂ := r.κ.2) (u₁ := r.v.1) (u₂ := r.v.2) (a₁ := 7.34 ^ 2) (a₂ := 1.503 ^ 2) (w := 3409) (ρ := widths)
    (by norm_num [widths]) (by norm_num [widths]) (by clear * - hr; revert r; decide +kernel)
  rw [n2] at k
  obtain ⟨c, p, o⟩ := best_mem (h := r.h) (f := r.f) (lo := rootLo r.h r.f) (hi := rootLo r.h r.f + 1 / 10 ^ 12) n8 (by clear * - hr; revert r; decide +kernel)
  refine ⟨n1, n2, n3, n4, n5, n6, n7, k.1, by exact_mod_cast k.2.1, k.2.2, Λs_le r (by clear * - hr; revert r; decide +kernel), ?_, ?_, n9⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨ceil_of (c := 2 ^ 20 * 7.34 ^ 2) (by norm_num [widths]) (by norm_num) c ?_, ceil_of (c := 2 ^ 20 * 7.34 ^ 2) (by norm_num [widths]) (by norm_num) o ?_⟩,
      ceil_of (c := 2 ^ 20 * 1.503 ^ 2) (by norm_num [widths]) (by norm_num) c ?_, ceil_of (c := 2 ^ 20 * 1.503 ^ 2) (by norm_num [widths]) (by norm_num) o ?_⟩ <;>
      clear * - hr <;> revert r <;> decide +kernel
  · have t := (by decide +kernel : ∀ r ∈ rows, (r.share / 100 - 0.005 : ℚ) ≤ r.h * partAt r.h r.f (rootLo r.h r.f) ∧
      r.h * partAt r.h r.f (rootLo r.h r.f + 1 / 10 ^ 12) ≤ r.share / 100 + 0.005) r hr
    have t1 := (Rat.cast_le (K := ℝ)).2 t.1; have t2 := (Rat.cast_le (K := ℝ)).2 t.2
    rw [Rat.cast_mul, Rat.cast_natCast] at t1 t2
    have p1 := mul_le_mul_of_nonneg_left p.1 (Nat.cast_nonneg (α := ℝ) r.h); have p2 := mul_le_mul_of_nonneg_left p.2 (Nat.cast_nonneg (α := ℝ) r.h)
    generalize ((partAt r.h r.f (rootLo r.h r.f) : ℚ) : ℝ) = x at *
    generalize ((partAt r.h r.f (rootLo r.h r.f + 1 / 10 ^ 12) : ℚ) : ℝ) = y at *
    push_cast at t1 t2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
theorem roomRows : RoomRows := by
  refine ⟨by decide +kernel, fun r hr kind => ?_⟩
  intro h κ v ρ ϱ
  have n := (by decide +kernel : ∀ r ∈ RoomLocal.rows, r.kind = 2 → r.N - r.f + r.f = r.N ∧ (r.width = .narrow ∨ r.width = .wide ∧
    (2 ^ 20 * 36 : ℚ) ≤ (r.N - r.f : ℕ) ^ 2 * (1 / r.v₁ + r.f / r.v₂ : ℚ)⁻¹ + (r.N - r.f : ℕ) * r.v₂ ∧
    ((r.N - r.f : ℕ) ^ 2 * (1 / r.v₁ + r.f / r.v₂ : ℚ)⁻¹ + (r.N - r.f : ℕ) * r.v₂ : ℚ) ≤ 2 ^ 20 * 100 ^ 2)) r hr kind
  have e : ρ ^ 2 = ((2.7 ^ 2 + 1 / 2 ^ 18 : ℚ) : ℝ) := (sq_sqrt (by norm_num)).trans (by norm_num)
  have k := keeps_of (h := h) (f := r.f) (k₁ := r.v₁) (k₂ := r.v₁) (u₁ := r.v₂) (u₂ := r.v₂) (w := 100) (ρ := (ρ, ρ)) e e
    (by clear * - hr kind; revert r; decide +kernel)
  rw [n.1] at k
  refine ⟨n.1, k.1.two, k.1.pos, (ϑ_small (by exact_mod_cast k.2.1)).trans (by norm_num), k.2.2, n.2.imp (⟨·, k.1⟩) fun ⟨a, b, c⟩ => ⟨a, ?_, ?_⟩⟩
  · have := (Rat.cast_le (K := ℝ)).2 b
    rw [le_div_iff₀ (by norm_num)]
    refine le_sqrt_of_sq_le (le_trans (by norm_num) (this.trans_eq ?_))
    simp only [spread, narrowed, κ, v, h]; push_cast; rfl
  · have := (Rat.cast_le (K := ℝ)).2 c
    rw [div_le_iff₀ (by norm_num)]
    refine sqrt_le_iff.2 ⟨by norm_num, le_trans (le_of_eq ?_) (this.trans (by norm_num))⟩
    simp only [spread, narrowed, κ, v, h]; push_cast; rfl
end CorrelatedParts.Proof
