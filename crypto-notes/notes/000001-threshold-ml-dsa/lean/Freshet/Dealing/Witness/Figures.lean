import Freshet.Dealing.Witness.Committee
import Freshet.Dealing.Witness.FiguresTerms
/-! # The joined bound in figures (proofs of `JoinedFigures`, `JoinedAttempts`, `ShowingAttempts` and `LocksValue`)

The sizes of a committee bound each term of `bound`. The theorems take the claims `CommitteeFit` and `Unforgeable` as premises,
which `Dealing.Witness.Main` meets. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Finset

namespace Figures
/-! ## The sizes of a committee -/
theorem rowOf_L (f : ℕ) : 256 ≤ (rowOf f).L ∧ (rowOf f).L ≤ 1024 := by
  unfold rowOf; split_ifs <;> exact ⟨by decide, by decide⟩
theorem keptAt_le {N K : ℕ} (h : 4 ≤ N) : keptAt N K ≤ K * (rowOf ((N - 1) / 3)).L := by
  unfold keptAt
  generalize K * (rowOf ((N - 1) / 3)).L = x
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  have h1 : x * ((N - 1) / 3 + 1) ≤ x * N := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.succ_mul]; omega

section Sizes
variable {N : ℕ} {C : Finset (Fin N)} {U K : ℕ} {pre : Bytes} {start : ℕ} {first : Fin U → ℕ}
theorem committee_card : (Fintype.card (committee N C U K pre start first).views.F : ℝ) = Common.q ^ 9 := by
  rw [← Nat.card_eq_fintype_card]
  show ((Nat.card (GaloisField Common.q 9) : ℕ) : ℝ) = _
  rw [GaloisField.card Common.q 9 (by norm_num)]; push_cast; rfl
theorem committee_views (hK : K ≤ 16) : (committee N C U K pre start first).V ≤ 16384 :=
  Nat.mul_le_mul hK (rowOf_L _).2
theorem committee_lots (h4 : 4 ≤ N) (hK : K ≤ 16) : (committee N C U K pre start first).Λ ≤ 16688 := by
  have h1 := keptAt_le (K := K) h4
  have h2 : K * (rowOf ((N - 1) / 3)).L ≤ 16 * 1024 := Nat.mul_le_mul hK (rowOf_L _).2
  show K * (1 + 15) + keptAt N K + 48 ≤ _
  omega
theorem committee_perMove (h4 : 4 ≤ N) (hN : N ≤ 128) (hK : K ≤ 16) :
    (committee N C U K pre start first).perMove ≤ 2 ^ 36 := by
  have h1 := committee_lots (C := C) (pre := pre) (start := start) (first := first) h4 hK
  have h2 := committee_views (C := C) (pre := pre) (start := start) (first := first) hK
  have h3 : (committee N C U K pre start first).K * (committee N C U K pre start first).D ≤ 16 * 43 :=
    Nat.mul_le_mul hK (show (N - 1) / 3 + 1 ≤ 43 by omega)
  have h0 : (committee N C U K pre start first).N ≤ 128 := hN
  unfold Setting.perMove
  calc _ ≤ (128 + 8) * (16688 + 8) * (16384 + 16 * 43 + 8) := by gcongr
    _ ≤ _ := by norm_num

/-- **The bound in figures**, for any adversary of the preparation's game. -/
theorem bound_fig (hfit : CommitteeFit) (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3) (hK1 : 1 ≤ K) (hK : K ≤ 16)
    (hU : U ≤ 2 ^ 40)
    (o₀ : (committee N C U K pre start first).views.S.Off) (𝒜 : Adversary (committee N C U K pre start first))
    {qh qm : ℕ} {εM εS : ℝ} (hh : qh ≤ 2 ^ 128) (hm : qm ≤ 2 ^ 64)
    (hsol : Solvers (rowOf (committee N C U K pre start first).f).widths o₀ 𝒜 εM εS) :
    bound 2002 (rowOf (committee N C U K pre start first).f).widths (1 / 2 ^ 77) (16 / 2 ^ 1000) Rows.imageE (1 / 2 ^ 200)
        o₀ 𝒜 qh qm ≤
      forged 𝒜 + 1.005 * ((committee N C U K pre start first).L + 1) * K * U * (εM + εS) +
        1.001 * ((committee N C U K pre start first).L + 1) * K * U / 2 ^ 160 +
        2.001 * (qh + (2 * N + K + 10) * qm + N * U * K) / Common.q ^ 9 +
        (qh + qm * (committee N C U K pre start first).perMove) / 2 ^ 255 := by
  obtain ⟨hw, -, -, hS, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have hp := committee_perMove (C := C) (pre := pre) (start := start) (first := first) h4 hN hK
  have hl := committee_lots (C := C) (pre := pre) (start := start) (first := first) h4 hK
  have hF := committee_card (C := C) (K := K) (pre := pre) (start := start) (first := first)
  have hL : (committee N C U K pre start first).L ≤ 1024 := (rowOf_L _).2
  have eN : (committee N C U K pre start first).N = N := rfl
  have eU : (committee N C U K pre start first).U = U := rfl
  have eK : (committee N C U K pre start first).K = K := rfl
  have er : (committee N C U K pre start first).reps = 16 := rfl
  generalize committee N C U K pre start first = G at *
  obtain ⟨-, -, -, hk, he⟩ := Rows.rowsFit_core _ hw
  have hb := Rows.rowsBudget_core _ hw
  rw [← hS] at hk he hb
  have ecap : G.views.S.cap = G.L := rfl
  have hq : G.coreCalls 2002 qh qm ≤ 2 ^ 129 := by unfold Setting.coreCalls; omega
  have hmp : qm * G.perMove ≤ 2 ^ 64 * 2 ^ 36 := Nat.mul_le_mul hm hp
  have hd := deal_fig (G := G) (Q := qh + qm * G.perMove) (by omega) er (by omega) (by omega) (by omega)
  have eg : Views.gCalls G.views (qh + (G.K + 2) * qm) qm = qh + (2 * N + K + 10) * qm + N * U * K := by
    show qh + (G.K + 2) * qm + (2 * G.N + 8) * qm + G.N * (G.U * G.K) = _
    rw [eN, eU, eK]; ring
  have h1 : (2 * N + K + 10) * qm ≤ (2 * 128 + 16 + 10) * 2 ^ 64 := Nat.mul_le_mul (by omega) hm
  have h2 : N * U * K ≤ 128 * 2 ^ 40 * 16 := Nat.mul_le_mul (Nat.mul_le_mul hN hU) hK
  have hlock := lock_fig hF (Q := qh + (2 * N + K + 10) * qm + N * U * K) (by omega)
  unfold bound
  rw [eg]
  calc _ ≤ forged 𝒜 + ((qh + qm * G.perMove : ℕ) : ℝ) / 2 ^ 255 +
        ∑ _j ∈ range (G.U * G.K), ((G.views.S.cap : ℝ) + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) +
          2.001 * ((qh + (2 * N + K + 10) * qm + N * U * K : ℕ) : ℝ) / Common.q ^ 9 :=
        add_le_add (add_le_add (add_le_add le_rfl hd) (sum_le_sum fun j _ =>
          perKey_fig (ecap ▸ hL) hk he hb hq o₀ _ hsol.1 hsol.2.1 fun guess => hsol.2.2 j guess)) hlock
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, ecap]
        rw [eU, eK]; push_cast; ring

/-- **The same for sessions of 1,024 views**, at most `A 2^20` of them. -/
theorem bound_attempts (hfit : CommitteeFit) {A : ℕ} (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3)
    (hV : K * (rowOf ((N - 1) / 3)).L = 1024) (hA : A ≤ 256) (hU : U ≤ A * 2 ^ 20)
    (o₀ : (committee N C U K pre start first).views.S.Off) (𝒜 : Adversary (committee N C U K pre start first))
    {qh qm : ℕ} {εM εS : ℝ} (hh : qh ≤ 2 ^ 128) (hm : qm ≤ 2 ^ 64)
    (hsol : Solvers (rowOf (committee N C U K pre start first).f).widths o₀ 𝒜 εM εS) :
    bound 2002 (rowOf (committee N C U K pre start first).f).widths (1 / 2 ^ 77) (16 / 2 ^ 1000) Rows.imageE (1 / 2 ^ 200)
        o₀ 𝒜 qh qm ≤
      forged 𝒜 + 1.01 * A * 2 ^ 30 * (εM + εS) + 1.01 * A / 2 ^ 130 +
        1.01 * (qh + (2 * N + K + 10) * qm + N * U * K) / 2 ^ 206 +
        (qh + qm * (committee N C U K pre start first).perMove) / 2 ^ 255 := by
  have hL := (rowOf_L ((N - 1) / 3)).1
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero fun e => by rw [e] at hV; omega
  have hK4 : K ≤ 4 := by
    have : K * 256 ≤ K * (rowOf ((N - 1) / 3)).L := Nat.mul_le_mul_left _ hL
    omega
  refine (bound_fig hfit h4 hN hC hK1 (by omega) (by omega) o₀ 𝒜 hh hm hsol).trans ?_
  have hε : 0 ≤ εM + εS := add_nonneg hsol.1 hsol.2.1
  have hLK : (((committee N C U K pre start first).L : ℝ) + 1) * K ≤ 1028 := by
    have : ((rowOf ((N - 1) / 3)).L + 1) * K ≤ 1028 := by rw [Nat.add_mul, Nat.mul_comm, hV]; omega
    exact_mod_cast this
  have hU' : (U : ℝ) ≤ A * 2 ^ 20 := by exact_mod_cast hU
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hLU : (((committee N C U K pre start first).L : ℝ) + 1) * K * U ≤ 1028 * (A * 2 ^ 20) := by gcongr
  have hX : (0 : ℝ) ≤ qh + (2 * N + K + 10) * qm + N * U * K := by positivity
  generalize ((qh : ℝ) + (2 * N + K + 10) * qm + N * U * K) = X at *
  generalize εM + εS = ε at *
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) le_rfl
  · refine mul_le_mul_of_nonneg_right ?_ hε
    calc _ = 1.005 * ((((committee N C U K pre start first).L : ℝ) + 1) * K * U) := by ring
      _ ≤ 1.005 * (1028 * (A * 2 ^ 20)) := by gcongr
      _ = A * (1.005 * 1028 * 2 ^ 20) := by ring
      _ ≤ A * (1.01 * 2 ^ 30) := mul_le_mul_of_nonneg_left (by norm_num) hA0
      _ = _ := by ring
  · calc _ = 1.001 * ((((committee N C U K pre start first).L : ℝ) + 1) * K * U) / 2 ^ 160 := by ring
      _ ≤ 1.001 * (1028 * (A * 2 ^ 20)) / 2 ^ 160 := by gcongr
      _ = A * (1.001 * 1028 * 2 ^ 20 / 2 ^ 160) := by ring
      _ ≤ A * (1.01 / 2 ^ 130) := mul_le_mul_of_nonneg_left (by norm_num) hA0
      _ = _ := by ring
  · rw [q_real]
    calc _ = X * (2.001 / 8380417 ^ 9) := by ring
      _ ≤ X * (1.01 / 2 ^ 206) := mul_le_mul_of_nonneg_left (by norm_num) hX
      _ = _ := by ring

/-- All statistical terms together, at `2^128` calls, with room for `2^-128` more. -/
theorem attempts_total {A qh qm p : ℕ} (hN : N ≤ 128) (hK : K ≤ 16) (hA : A ≤ 256) (hU : U ≤ A * 2 ^ 20) (hh : qh ≤ 2 ^ 128)
    (hm : qm ≤ 2 ^ 64) (hp : p ≤ 2 ^ 36) :
    1.01 * (A : ℝ) / 2 ^ 130 + 1.01 * (qh + (2 * N + K + 10) * qm + N * U * K) / 2 ^ 206 + (qh + qm * p) / 2 ^ 255 +
      qh / 2 ^ 256 ≤ 1.02 / 2 ^ 78 := by
  have h0 : (K : ℝ) ≤ 16 := by exact_mod_cast hK
  have h1 : (A : ℝ) ≤ 256 := by exact_mod_cast hA
  have h2 : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have h3 : (U : ℝ) ≤ 256 * 2 ^ 20 := by exact_mod_cast hU.trans (Nat.mul_le_mul_right _ hA)
  have h4 : (qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have h5 : (qm : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
  have h6 : (p : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hp
  calc _ ≤ 1.01 * (256 : ℝ) / 2 ^ 130 + 1.01 * (2 ^ 128 + (2 * 128 + 16 + 10) * 2 ^ 64 + 128 * (256 * 2 ^ 20) * 16) / 2 ^ 206 +
        (2 ^ 128 + 2 ^ 64 * 2 ^ 36) / 2 ^ 255 + 2 ^ 128 / 2 ^ 256 := by gcongr
    _ ≤ _ := by norm_num
theorem keys_le {x : ℕ} (hV : K * (rowOf x).L = 1024) : 1 ≤ K ∧ K ≤ 16 := by
  have : K * 256 ≤ K * (rowOf x).L := Nat.mul_le_mul_left _ (rowOf_L _).1
  exact ⟨Nat.pos_of_ne_zero fun e => by rw [e] at hV; omega, by omega⟩
end Sizes

theorem imageE_pos : 0 ≤ Rows.imageE := Freshet.Witness.Design.imageE_bounds.1
end Figures

/-! ## The claims -/
open Figures

theorem joined_figures (hfit : CommitteeFit) (h : Unforgeable) : JoinedFigures := by
  intro N C U K pre start first h4 hN hC hK1 hK hU G o₀ 𝒜 qh qm εM εS c1 c2 hh hm hsol
  obtain ⟨-, a1, a2, -, a3, a4, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  exact (h _ 2002 a1 a2 _ _ _ _ _ a3 imageE_pos a4 (by positivity) o₀ 𝒜 qh qm c1 c2).trans
    (bound_fig hfit h4 hN hC hK1 hK hU o₀ 𝒜 hh hm hsol)

theorem joined_attempts (hfit : CommitteeFit) (h : Unforgeable) : JoinedAttempts := by
  intro N C U K A pre start first h4 hN hC hV hA1 hA hU G o₀ 𝒜 qh qm εM εS c1 c2 hh hm hsol
  obtain ⟨hK1, hK⟩ := keys_le hV
  obtain ⟨-, a1, a2, -, a3, a4, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have main := (h _ 2002 a1 a2 _ _ _ _ _ a3 imageE_pos a4 (by positivity) o₀ 𝒜 qh qm c1 c2).trans
    (bound_attempts hfit h4 hN hC hV hA hU o₀ 𝒜 hh hm hsol)
  have tot := attempts_total hN hK hA hU hh hm
    (committee_perMove (C := C) (pre := pre) (start := start) (first := first) h4 hN hK)
  have h0 : (0 : ℝ) ≤ qh / 2 ^ 256 := by positivity
  exact ⟨main, main.trans (by linarith)⟩

theorem showing_attempts (hfit : CommitteeFit) (h : Showing.Unforgeable) : ShowingAttempts := by
  intro N C U K A pre start first h4 hN hC hV hA1 hA hU G o₀ 𝒜 qh qm εM εS c1 c2 hh hm hsol
  obtain ⟨hK1, hK⟩ := keys_le hV
  obtain ⟨-, a1, a2, -, a3, a4, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have main := (h _ 2002 a1 a2 _ _ _ _ _ a3 imageE_pos a4 (by positivity) o₀ 𝒜 qh qm c1 c2).trans
    (add_le_add (bound_attempts hfit h4 hN hC hV hA hU o₀ (Showing.toBase 𝒜) hh hm hsol) le_rfl)
  have tot := attempts_total hN hK hA hU hh hm
    (committee_perMove (C := C) (pre := pre) (start := start) (first := first) h4 hN hK)
  exact main.trans (by linarith)

theorem locks_value : LocksValue := by
  refine ⟨fun G hG => ⟨field_cap hG, lt_of_lt_of_le ?_ (le_lock hG _), fun A hA => lt_of_lt_of_le ?_ (le_lock hG _)⟩,
    fun N C U K A pre start first hA hA2 => ?_⟩
  · rw [q_real]; norm_num
  · have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    rw [q_real]
    calc _ = A * ((1.01 : ℝ) / 2 ^ 130) := by ring
      _ < A * (2 * 2 ^ 77 / 8380417 ^ 9) := mul_lt_mul_of_pos_left (by norm_num) hA'
      _ = _ := by push_cast; ring
  · have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have up := lock_fig (committee_card (C := C) (K := K) (pre := pre) (start := start) (first := first))
      (Q := A * 2 ^ 75) (by omega)
    rw [q_real] at up
    calc _ ≤ _ := up
      _ = A * (2.001 * 2 ^ 75 / 8380417 ^ 9) := by push_cast; ring
      _ < A * (1 / 2 ^ 130) := mul_lt_mul_of_pos_left (by norm_num) hA'
      _ = _ := by ring
end Freshet.Dealing.Witness
