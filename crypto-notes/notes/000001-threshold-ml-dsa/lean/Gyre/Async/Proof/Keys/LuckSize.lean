import Gyre.Async.Proof.Keys.CircSize
import Gyre.Async.Proof.Keys.GoodFits
open Gyre.Async.Game Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Coupling.Luck
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical

variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {s : Sd L}

structure Ranges (p : Game.Setup L) (s : Sd L) : Prop where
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

theorem Ranges.cK (h : Ranges p s) (η : Shape) (k : ℕ) : Plan.lg (p.counts.len s (p.counts.tau s η) k) ≤ 28 :=
  lg_le ((h.len η k).trans (by norm_num))

theorem Ranges.need_key (h : Ranges p s) (hk : s.hd.kind ≠ .sign) : p.counts.need1 s 0 true ≤ 2000000 := by
  obtain ⟨hn, hd⟩ := h.target hk
  have hs : ∀ k, p.counts.size1 s 0 true k ≤ 95232 := fun k => by
    have h2 : Plan.lg (p.counts.len s 0 k) ≤ 21 := lg_le ((h.len_key hk 0 k).trans (by norm_num))
    have h3 : s.m * p.counts.masksK s 0 k ≤ 128 * 46 := Nat.mul_le_mul h.m (by unfold Plan.Sizes.masksK; omega)
    have := h.m; have := h.f; have := h.t
    have h4 : (s.f + s.m * p.counts.masksK s 0 k) * degree s.committee ≤ 5952 * 16 := Nat.mul_le_mul (by omega) h.e
    rw [Plan.Sizes.size1, if_pos (rfl : true = true)]
    split_ifs
    · exact h4
    · exact Nat.zero_le _
  have hb := before_le_mul hs (p.counts.nsteps s)
  have ho : p.counts.own s 0 = p.counts.h0 s + s.d' * p.counts.width s + (s.n' * s.chunks' * 3584 + 8) := if_neg hk
  have he := Plan.head_eq (P := ℕ) (A := V L) p.B s
  have e1 : p.counts.h0 s = (Plan.mldsa p.B).h0 s := rfl
  have e2 : p.counts.width s = (Plan.mldsa p.B).width s := rfl
  unfold Plan.Sizes.need1
  rw [ho, e1, e2]
  cases hs : s.hd.kind
  · exact absurd hs hk
  · rw [nsteps_reshare p hs] at hb ⊢
    rw [(he.2 hs).1, (he.2 hs).2, show s.chunks' = 1 by simp [Sid.chunks', hs]]
    omega
  · rw [nsteps_keygen p hs] at hb ⊢
    rw [(he.1 hs).1, (he.1 hs).2, show s.chunks' = 3 by simp [Sid.chunks', hs]]
    omega

theorem Ranges.rows (h : Ranges p s) : p.counts.rows1 s ≤ 6000000 := by
  by_cases hk : s.hd.kind = .sign
  · rw [rows1_eq p hk]
    exact (h.first hk).rows.1
  · have e : p.counts.rows1 s = Plan.cdiv (p.counts.need1 s 0 true) (s.t - s.f) := if_neg hk
    have := cdiv_le (p.counts.need1 s 0 true) (s.t - s.f)
    have := h.need_key hk; have := h.m; have := h.t
    omega

theorem chunks_le (s : Sd L) : s.chunks ≤ 3 := by
  unfold Sid.chunks
  cases s.out with
  | none => simp
  | some o => simp only [Option.map_some, Option.getD_some, Body.chunks]; split_ifs <;> omega

theorem Ranges.f_le (h : Ranges p s) : s.f ≤ 63 := by have := h.f; have := h.t; have := h.m; omega
theorem Ranges.cM (h : Ranges p s) {n k : ℕ} (hl : p.counts.len s n k ≤ 64 * 88901) :
    Plan.lg (p.counts.cols s n k) + Plan.lg (s.f + 1) ≤ 28 := by
  have hf := h.f_le
  by_cases h' : s.f + 1 ≤ 32
  · exact Nat.add_le_add (lg_le (n := 23) ((cdiv_le_self _ _).trans (hl.trans (by norm_num)))) (lg_le (n := 5) h')
  · have h1 : p.counts.cols s n k ≤ 2 ^ 18 :=
      cdiv_le_of (hl.trans (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 18) (show 33 ≤ s.f + 1 by omega))))
    exact (Nat.add_le_add (lg_le h1) (lg_le (n := 6) (by omega))).trans (by norm_num)
theorem Ranges.need2_key (h : Ranges p s) (hk : s.hd.kind ≠ .sign) (n : ℕ) : p.counts.need2 s n ≤ 2 ^ 28 := by
  have hf := h.f_le
  have hn : p.counts.nsteps s ≤ 2 := by
    cases hs : s.hd.kind
    · exact absurd hs hk
    · rw [nsteps_reshare p hs]; omega
    · rw [nsteps_keygen p hs]
  have he : p.counts.e s ≤ 16 := h.e
  refine (Nat.add_le_add (before_le_mul (b := 88000000) (fun k => ?_) _) he).trans (by omega)
  have h3 := h.len_key hk n k
  have h0 := h.cM (n := n) (k := k) (h3.trans (by norm_num))
  have h1 : s.m * p.counts.perMember s n k * p.counts.e s ≤ 128 * 125 * 16 :=
    Nat.mul_le_mul (Nat.mul_le_mul h.m (by unfold Plan.Sizes.perMember Plan.Sizes.masksM; omega)) h.e
  have h2 := cdiv_mul_le (p.counts.len s n k) (s.f + 1)
  have h4 : s.f * s.f * p.counts.cols s n k ≤ 63 * (p.counts.cols s n k * (s.f + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_comm s.f (p.counts.cols s n k)]
    exact Nat.mul_le_mul hf (Nat.mul_le_mul_left _ (by omega))
  have h5 : p.counts.cols s n k * (s.f + 1) ≤ 1381968 := le_trans h2 (by omega)
  unfold Plan.Sizes.size2
  split_ifs <;> omega
theorem need2_eq (hk : s.hd.kind = .sign) (n : ℕ) : p.counts.need2 s n = p.sizes.need2 s n := by
  have h1 : p.counts.size2 s n = p.sizes.size2 s n := by
    funext k
    simp only [Plan.Sizes.size2, Plan.Sizes.perMember, Plan.Sizes.masksM, Plan.Sizes.cols, len_sign p hk]
    simp [Setup.counts, Plan.mldsa, Game.Setup.sizes, Base.Setup.sizes, hk]
  have h2 : p.sizes.nsteps s = 11 := if_pos hk
  have h3 : p.counts.e s = p.sizes.e s := rfl
  rw [Plan.Sizes.need2, Plan.Sizes.need2, Plan.Sizes.saltAt, Plan.Sizes.saltAt, h1, nsteps_sign p hk, h2, h3]
theorem rounds_le (s : Sd L) (prev : List Shape) : rounds s prev ≤ 15 := by
  unfold rounds
  split_ifs
  · exact lg_le (by have := chunks_le s; omega)
  · exact Nat.zero_le _
theorem Ranges.rows_le (h : Ranges p s) (u : Public) (H : Bytes → Common.Out) (prev : List Shape) :
    (p.circuit u H).rows s prev ≤ 2 ^ 28 := by
  by_cases hp : prev = []
  · subst hp
    exact h.rows.trans (by norm_num)
  by_cases hk : s.hd.kind = .sign
  · refine le_trans (le_of_eq ?_) (((h.first hk).later H ⟨0, 0, 0⟩ hp).trans (by norm_num))
    match prev, hp with
    | [y], _ => exact show p.counts.rows2 s y = p.sizes.rows2 s y by simp only [Plan.Sizes.rows2, tau_eq, need2_eq hk]
    | [y, y'], _ =>
      exact show p.counts.rows3 s y y' = p.sizes.rows3 s y y' by
        simp only [Plan.Sizes.rows3, Plan.Sizes.rows2, tau_eq, need2_eq hk]
    | _ :: _ :: _ :: _, _ => rfl
  · match prev, hp with
    | [y], _ => exact (cdiv_le_self _ _).trans (h.need2_key hk _)
    | [y, _], _ => exact (cdiv_le_self _ _).trans ((Nat.sub_le _ _).trans (h.need2_key hk _))
    | _ :: _ :: _ :: _, _ => exact Nat.zero_le _
theorem prods_le (u : Public) (H : Bytes → Common.Out) (s η vals k) :
    ((p.circuit u H).prods s η vals k).length ≤ p.counts.len s (p.counts.tau s η) k := by
  show ((p.whole u H).prods s η vals k).length ≤ _
  rw [prods_eq]
  split_ifs with hs
  · rw [len_sign p hs, tau_eq]
    exact Sg.prods_len k
  · rw [List.length_map]
    exact products_len p hs _ k
theorem reads_pre (u : Public) (H : Bytes → Common.Out) {s η k r} (hr : r ∈ (p.circuit u H).reads s η (.pre k)) :
    ∃ k', r = .pre k' := by
  change r ∈ (if s.hd.kind = .sign then (p.base H (p.keyAt u s)).reads s η (.pre k) else
    if k < p.counts.nsteps s then (List.range k).map .pre else []) at hr
  simp only [Setup.base] at hr
  split_ifs at hr <;> first | (obtain ⟨k', -, rfl⟩ := List.mem_map.1 hr; exact ⟨k', rfl⟩) | cases hr
end Gyre.Async.Coupling.Luck
