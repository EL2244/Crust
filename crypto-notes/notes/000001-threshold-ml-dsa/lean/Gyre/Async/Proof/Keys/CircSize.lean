import Gyre.Async.Proof.Fallback.Size
import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Signing.StageSizes
open Common
noncomputable section
set_option linter.unusedSectionVars false
namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {p : Setup L} {s : Sid ℕ (V L)}

theorem need1_le (hk : s.hd.kind = .sign) (hm : s.m ≤ 128) (hf : s.f ≤ 64) (he : degree s.committee ≤ 16) {τ : ℕ} (hτ : τ ≤ 32) :
    p.sizes.need1 s τ true ≤ τ * 137077 + 1589248 := by
  have hs : ∀ k, p.sizes.size1 s τ true k ≤ 99328 := fun k => by
    have h1 : [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD k 1536 ≤ 88901 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
    have h2 : Plan.lg (p.sizes.len s τ k) ≤ 22 :=
      lg_le ((Nat.mul_le_mul hτ h1).trans (by norm_num))
    have h3 : s.m * p.sizes.masksK s τ k ≤ 128 * 48 := Nat.mul_le_mul hm (by unfold Plan.Sizes.masksK; omega)
    have h4 : (s.f + s.m * p.sizes.masksK s τ k) * degree s.committee ≤ 6208 * 16 := Nat.mul_le_mul (by omega) he
    rw [Plan.Sizes.size1, if_pos (rfl : true = true)]
    split_ifs
    · exact h4
    · exact Nat.zero_le _
  have hb := before_le_mul hs (p.sizes.nsteps s)
  have hn : p.sizes.nsteps s = 11 := if_pos hk
  have ho : p.sizes.own s τ = τ * 137077 := if_pos hk
  rw [hn] at hb
  unfold Plan.Sizes.need1
  rw [ho, hn]
  omega

structure Ranges (p : Setup L) (s : Sid ℕ (V L)) : Prop where
  (kind : s.hd.kind = .sign) (m : s.m ≤ 128) (f : 2 * s.f + 1 ≤ s.t) (t : s.t ≤ s.m) (a : s.m ≤ s.t + s.f)
  (e : degree s.committee ≤ 16) (B : p.B ≤ 32)

theorem Ranges.rows (h : Ranges p s) : p.sizes.rows1 s ≤ 6000000 ∧ p.sizes.rows1 s * (s.m - s.f) ≤ 6000000 := by
  obtain ⟨hk, hm, hf, ht, ha, he, hB⟩ := h
  have h1 := need1_le (p := p) hk hm (by omega) he hB
  have h2 := need1_le (p := p) hk hm (by omega) he (show 1 ≤ 32 by omega)
  have k1 := cdiv_mul_le (p.sizes.need1 s p.B true) (s.m - s.f)
  have k2 := cdiv_mul_le (p.sizes.need1 s 1 true) (s.t - s.f)
  have k3 := cdiv_le (p.sizes.need1 s p.B true) (s.m - s.f)
  have k4 := cdiv_le (p.sizes.need1 s 1 true) (s.t - s.f)
  have k5 := Nat.mul_le_mul_left (Plan.cdiv (p.sizes.need1 s 1 true) (s.t - s.f))
    (show s.m - s.f ≤ (s.t - s.f) * 2 by omega)
  have e : p.sizes.rows1 s = max (Plan.cdiv (p.sizes.need1 s p.B true) (s.m - s.f))
    (Plan.cdiv (p.sizes.need1 s 1 true) (s.t - s.f)) := if_pos hk
  rw [← Nat.mul_assoc] at k5
  rw [e]
  rcases max_cases (Plan.cdiv (p.sizes.need1 s p.B true) (s.m - s.f)) (Plan.cdiv (p.sizes.need1 s 1 true) (s.t - s.f)) with
    ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega

theorem Ranges.tau (h : Ranges p s) (η : Shape) : p.sizes.tau s η ≤ 64 := by
  by_cases hA : Plan.Allowed s η
  · have h1 := p.sizes.need1_le (s := s) hA
    obtain ⟨-, x, hx, e, -⟩ := hA
    have hx1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hx).1).2
    have h2 := Nat.mul_le_mul_left (p.sizes.rows1 s) (show η.eta ≤ s.m - s.f by omega)
    have h3 := h.rows.2
    have ho : p.sizes.own s (p.sizes.tau s η) = p.sizes.tau s η * 137077 := if_pos h.kind
    unfold Plan.Sizes.need1 at h1
    omega
  · rw [Plan.Sizes.tau, if_neg fun k => hA k.2]
    omega

end Gyre.Async.Game.Sg

set_option linter.unusedSectionVars false
namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {s : Sid ℕ (V L)}

theorem len_le {τ : ℕ} (hτ : τ ≤ 64) (k : ℕ) : p.sizes.len s τ k ≤ 5689664 := by
  have h1 : [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD k 1536 ≤ 88901 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
  exact Nat.mul_le_mul hτ h1
theorem cols_lt {τ : ℕ} (hτ : τ ≤ 64) (k : ℕ) : p.sizes.cols s τ k < 2 ^ 23 :=
  lt_of_le_of_lt ((cdiv_le_self _ _).trans (len_le hτ k)) (by norm_num)
theorem roundsM_le (hf : s.f ≤ 63) {τ : ℕ} (hτ : τ ≤ 64) (k : ℕ) :
    Plan.lg (p.sizes.cols s τ k) + Plan.lg (s.f + 1) ≤ 28 := by
  by_cases h : s.f + 1 ≤ 32
  · exact Nat.add_le_add (lg_le (n := 23) (cols_lt hτ k).le) (lg_le (n := 5) h)
  · have h1 : p.sizes.cols s τ k ≤ 2 ^ 18 :=
      cdiv_le_of ((len_le hτ k).trans (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 18) (show 33 ≤ s.f + 1 by omega))))
    exact (Nat.add_le_add (lg_le h1) (lg_le (n := 6) (by omega))).trans (by norm_num)

theorem Ranges.f_le (h : Ranges p s) : s.f ≤ 63 := by have := h.f; have := h.t; have := h.m; omega
theorem Ranges.members (h : Ranges p s) {τ : ℕ} (hτ : τ ≤ 64) (k : ℕ) :
    s.m * p.sizes.perMember s τ k * p.sizes.e s ≤ 256000 := by
  have h1 := roundsM_le (p := p) h.f_le hτ k
  have h2 : p.sizes.perMember s τ k ≤ 125 := by
    have := h.f_le
    unfold Plan.Sizes.perMember Plan.Sizes.masksM
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul h.m h2) h.e
theorem Ranges.need2 (h : Ranges p s) {τ : ℕ} (hτ : τ ≤ 64) : p.sizes.need2 s τ ≤ (s.f + 1) * 2 ^ 27 ∧
    p.sizes.need2 s 0 ≤ 2 ^ 27 := by
  have hn : p.sizes.nsteps s = 11 := if_pos h.kind
  have hf := h.f_le
  have he : p.sizes.e s ≤ 16 := h.e
  unfold Plan.Sizes.need2 Plan.Sizes.saltAt
  rw [hn]
  refine ⟨(Nat.add_le_add (before_le_mul (b := (s.f + 1) * 5947776) (fun k => ?_) 11) he).trans (by omega),
    (Nat.add_le_add (before_le_mul (b := 256000) (fun k => ?_) 11) he).trans (by norm_num)⟩
  · have h1 := h.members hτ k
    have h2 := cdiv_mul_le (p.sizes.len s τ k) (s.f + 1)
    have h3 := len_le (p := p) (s := s) hτ k
    have h4 : s.f * s.f * p.sizes.cols s τ k ≤ (s.f + 1) * (p.sizes.cols s τ k * (s.f + 1)) := by
      rw [Nat.mul_assoc, Nat.mul_comm s.f (p.sizes.cols s τ k)]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    have h5 : (s.f + 1) * (p.sizes.cols s τ k * (s.f + 1)) ≤ (s.f + 1) * 5689728 :=
      Nat.mul_le_mul_left _ (le_trans h2 (by omega))
    unfold Plan.Sizes.size2
    split_ifs <;> omega
  · have h1 := h.members (show 0 ≤ 64 by omega) k
    have h2 : p.sizes.cols s 0 k = 0 := Nat.le_zero.1 ((cdiv_le_self _ _).trans (by simp [Setup.sizes, Base.Setup.sizes]))
    unfold Plan.Sizes.size2
    rw [h2]
    split_ifs <;> omega
theorem Ranges.later (h : Ranges p s) (H : Bytes → Common.Out) (k : Key) {prev : List Shape} (hp : prev ≠ []) :
    (p.circ H k).rows s prev ≤ 2 ^ 27 := by
  have hf := h.f
  match prev, hp with
  | [y], _ =>
    show Plan.cdiv (p.sizes.need2 s (p.sizes.tau s y)) y.eta ≤ _
    by_cases hA : Plan.Allowed s y
    · obtain ⟨-, x, hx, e, -⟩ := hA
      have hx1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hx).1).1
      exact cdiv_le_of ((h.need2 (h.tau y)).1.trans (Nat.mul_le_mul_right _ (by omega)))
    · rw [Plan.Sizes.tau, if_neg fun k => hA k.2]
      exact (cdiv_le_self _ _).trans (h.need2 (h.tau y)).2
  | [y, _], _ =>
    exact cdiv_le_of ((Nat.sub_le _ _).trans ((h.need2 (h.tau y)).1.trans (Nat.mul_le_mul_right _ (by omega))))
  | _ :: _ :: _ :: _, _ => exact Nat.zero_le _
end Gyre.Async.Game.Sg
