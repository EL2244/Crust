import Gyre.Async.Proof.Keys.CircSize
import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Lemmas.Sizes
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical

variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {s : Sd L}

structure Ranges (p : Setup L) (s : Sd L) : Prop where
  (m : s.m ≤ 128) (f : 2 * s.f + 1 ≤ s.t) (t : s.t ≤ s.m) (a : s.m ≤ s.t + s.f)
  (target : s.hd.kind ≠ .sign → s.n' ≤ 128 ∧ s.d' ≤ 128) (e : degree s.committee ≤ 16) (B : p.B ≤ 32)

theorem ranges_of {c : Ctx Fq (V L) ℕ} (hr : c.committeeOk s.committee = true)
    (ht : s.hd.kind ≠ .sign → c.committeeOk s.hd.target = true) (hm : s.t ≤ s.m ∧ s.m ≤ s.t + s.a)
    (he : degree s.committee ≤ 16) (hB : p.B ≤ 32) : Ranges p s := by
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hr ht
  have h1 : s.m ≤ s.n := (List.length_filter_le _ _).trans (by simp [Sid.positions])
  have h2 : s.a ≤ s.f := Nat.min_le_left _ _
  refine ⟨h1.trans hr.1.1.1.2.2, hr.1.1.2.2.1, hm.1, by omega, fun hk => ?_, he, hB⟩
  obtain ⟨⟨⟨⟨-, -, k1⟩, -, k2, k3⟩, -⟩, -⟩ := ht hk
  have k4 : s.hd.target.a ≤ s.hd.target.f := Nat.min_le_left _ _
  exact ⟨k1, by unfold Sid.d' Committee.d; omega⟩

theorem Ranges.first (h : Ranges p s) (hk : s.hd.kind = .sign) : Sg.Ranges p s :=
  ⟨hk, h.m, h.f, h.t, h.a, h.e, h.B⟩

theorem Ranges.tau (h : Ranges p s) (η : Shape) : p.counts.tau s η ≤ 64 := by
  rw [tau_eq]
  by_cases hk : s.hd.kind = .sign
  · exact (h.first hk).tau η
  · rw [tau_zero p hk]
    omega

theorem Ranges.len_key (h : Ranges p s) (hk : s.hd.kind ≠ .sign) (n k : ℕ) : p.counts.len s n k ≤ 1381904 := by
  have := (h.target hk).1
  simp only [Setup.counts, if_neg hk, Plan.mldsa]
  cases hs : s.hd.kind
  · exact absurd hs hk
  · simp only
    omega
  · simp only
    split_ifs <;> omega

theorem Ranges.len (h : Ranges p s) (η : Shape) (k : ℕ) : p.counts.len s (p.counts.tau s η) k ≤ 64 * 88901 := by
  by_cases hk : s.hd.kind = .sign
  · have h1 : [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD k 1536 ≤ 88901 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
    rw [len_sign p hk]
    exact Nat.mul_le_mul (h.tau η) h1
  · exact (h.len_key hk _ k).trans (by norm_num)

theorem Ranges.nmask (_h : Ranges p s) (u H τ υ π strm) {prev : List Shape} (_hp : ∀ y ∈ prev, s.t - s.f ≤ y.eta) :
    (p.params u τ υ π (p.circuit u H) strm).nmask s prev < 60 := masks_lt s prev
end Gyre.Async.Game
