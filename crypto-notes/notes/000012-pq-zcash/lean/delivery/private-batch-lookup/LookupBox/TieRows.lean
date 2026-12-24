import LookupBox.Ring
import LookupBox.RowTableTests
/-! The join of the link and the build identity: the rows that the link proves give M W + E = Rot(c). -/
open Finset Matrix
namespace LookupBox.BuildRelation
variable {Q ρ ι κ : Type*} [CommRing Q] [Fintype ρ] [Fintype ι] [Fintype κ]
/-- The row of block i read mod (q, X^n + 1) with w = W phi: the noise-free query under phi. a' = a is the build chain (n - 2 levels);
    a' = a with T + 1 is the link's table W[k, d, m], all m < n. -/
def Row (a' a : Aut Q) (P : Par Q ρ ι κ) (B : ℕ → Blk Q ρ ι κ) (c : ℕ → Q) (i : ℕ) (φ : Q) : Prop :=
  M a' B i 0 (Wm a P fun _ => φ) + E a' B 0 i 0 (fun _ => φ) = c i * φ
/-- The rows without phi: c_i is the recomposed dS_(i+1), and <dS, mu> + <dB, la> = c. -/
def Shares (P : Par Q ρ ι κ) (B : ℕ → Blk Q ρ ι κ) (c : ℕ → Q) (last : ℕ) : Prop := ∀ i < last,
  c i = (B (i+1)).rS + gad P.g2 (B (i+1)).dS ∧ (B (i+1)).dS ⬝ᵥ P.mu + (B (i+1)).dB ⬝ᵥ P.la = c (i+1)
/-- The row under ONE secret and the share rows give MW + E = Rot(c) for all k secrets, every prefix and mask rounding. -/
theorem rows_suffice (a' a : Aut Q) {P : Par Q ρ ι κ} {B : ℕ → Blk Q ρ ι κ} {c : ℕ → Q} {last i u : ℕ} (sh : Shares P B c last)
    (hu : i + u ≤ last) (S : ℕ → Q) (h : Row a' a P B c i (S 0)) (rM : Q) :
    M a' B i u (Wm a P S) + E a' B rM i u S = (c (i+u) + rM) * S u := by
  induction u with
  | zero => simp only [Row, M, E, Wm, range_zero, sum_empty, add_zero] at h ⊢; linear_combination h
  | succ u ih =>
    have ih := ih (by omega)
    have s1 := sw (RingHom.id Q) P.g2 (B (i+u+1)).dS P.mu (S (u+1)) (S u)
    have s2 : (B (i+u+1)).dB ⬝ᵥ (fun j => P.la j * S (u+1)) = (B (i+u+1)).dB ⬝ᵥ P.la * S (u+1) := by
      simp only [dotProduct, sum_mul, mul_assoc]
    simp only [RingHom.id_apply] at s1
    simp only [M, E, Wm, add_tsub_cancel_right] at ih ⊢
    rw [sum_range_succ, sum_range_succ, sum_range_succ, s1, s2, ← Nat.add_assoc]
    linear_combination ih + S u * (sh (i+u) hu).1 + S (u+1) * (sh (i+u) hu).2
/-- Every build passes the rows. -/
theorem rows_of_rel {a : Aut Q} (hτ : ∀ z, a.τ (a.τ z) = z) {P : Par Q ρ ι κ} {B last al c' c} (R : Rel a P B last al c' c) :
    Shares P B c last ∧ ∀ i ≤ last, ∀ φ, Row a a P B c i φ :=
  ⟨fun i hi => ⟨R.hS i hi, by rw [R.hc _ hi, R.hc' i hi]⟩, fun i hi φ => by simpa [Row] using MW_E hτ R (u := 0) hi 0 fun _ => φ⟩
variable {m : ℕ} {K : Type*} [CommRing K]
/-- The first challenge of the link, on the build's own objects: if the identity fails, the rows pass at all r draws phi with entries in S
    for at most a |S|^-r share (2^-120). -/
theorem fold_id {q : ℕ} [Fact q.Prime] (a' a : Aut (Rg m (ZMod q))) (P : Par (Rg m (ZMod q)) ρ ι κ) (B : ℕ → Blk (Rg m (ZMod q)) ρ ι κ)
    (c : ℕ → Rg m (ZMod q)) (last i u : ℕ) (sh : Shares P B c last) (hu : i + u ≤ last) (rM : Rg m (ZMod q)) (v : ℕ → Rg m (ZMod q))
    (bad : M a' B i u (Wm a P v) + E a' B rM i u v ≠ (c (i+u) + rM) * v u) (S : Finset (ZMod q)) (r : ℕ)
    (s : Finset (Fin r → Fin (N m) → ZMod q)) (hs : ∀ φ ∈ s, ∀ t, (∀ j, φ t j ∈ S) ∧ Row a' a P B c i (mk (φ t))) :
    s.card * S.card ^ r ≤ (S.card ^ N m) ^ r := by
  let D : Rg m (ZMod q) →+ Rg m (ZMod q) := .mk' (fun φ => M a' B i 0 (Wm a P fun _ => φ) + E a' B 0 i 0 (fun _ => φ) - c i * φ) fun y z => by
    rw [show (fun _ : ℕ => y + z) = (fun _ => y) + fun _ => z from rfl, Wm_add, M_add, E_add]; ring
  have lin (φ : Fin (N m) → ZMod q) : ∑ j, φ j • D (x ^ (j : ℕ)) = D (mk φ) := by
    rw [mk, map_sum]; exact sum_congr rfl fun j _ => by rw [← ZMod.map_smul, Algebra.smul_def]; rfl
  have := Tie.draws_le (fun j : Fin (N m) => D (x ^ (j : ℕ))) (fun e => bad (rows_suffice a' a sh hu v (sub_eq_zero.1 (by
    have := lin (co (v 0))
    rw [mk_co, sum_eq_zero fun j _ => by rw [show D (x ^ (j : ℕ)) = 0 from congrFun e j, smul_zero]] at this
    exact this.symm)) rM)) S r s fun φ h t => ⟨(hs φ h t).1, (lin _).trans (sub_eq_zero.2 (hs φ h t).2)⟩
  simpa using this
open Polynomial
/-- the representative of degree < n -/
noncomputable abbrev lift (z : Rg m K) : K[X] := AdjoinRoot.modByMonicHom monic z
/-- tau_m(w)(zeta) for the build's automorphisms is the E* of the xi-test (Est, c = 1 or 2n - 1). -/
theorem tau_eval [Nontrivial K] (h : Bool) (l : ℕ) (z : Rg m K) (ζ : K) : (lift ((au m K).at h l z)).eval ζ =
    ∑ i : Fin (N m), co z i * Tie.sx (N m) (ζ ^ ·) (5 ^ l * ((if h then 2 * N m - 1 else 1) * i)) := by
  rw [hom_mk, lift, map_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [(at_gen ..).1, (at_gen ..).2, ← pow_mul, show ∀ (c : K) (y : Rg m K), cst c * y = c • y from fun c y => (Algebra.smul_def c y).symm,
    map_smul, eval_smul, show ∀ k, (x : Rg m K) ^ k = AdjoinRoot.mk _ (X ^ k) by simp [x], AdjoinRoot.modByMonicHom_mk, Tie.Z_eq Npos, ex,
    smul_eq_mul, mul_comm _ (5 ^ l), mul_assoc]
/-- A true row over Z[X] between representatives is the identity in R_q. -/
theorem int_row {J : Type*} [Fintype J] (q : ℕ) (u a : J → Rg m ℤ) (k h : ℤ[X])
    (e : ∑ j, lift (u j) * lift (a j) = C (q : ℤ) * k + (X ^ N m + 1) * h) :
    red (Int.castRingHom (ZMod q)) (∑ j, u j * a j) = 0 := by
  have := congrArg (fun p => red (Int.castRingHom (ZMod q)) (AdjoinRoot.mk (X ^ N m + 1) p)) e
  simp only [map_sum (AdjoinRoot.mk _), map_add (AdjoinRoot.mk _) (_ * _), map_mul (AdjoinRoot.mk _), AdjoinRoot.mk_self, zero_mul, add_zero,
    AdjoinRoot.mk_leftInverse monic _, eq_intCast, Int.cast_natCast] at this
  rw [this, map_mul, map_natCast, map_natCast, ← map_natCast (cst (m := m) (K := ZMod q)), ZMod.natCast_self, map_zero, zero_mul]
end LookupBox.BuildRelation
