import Refine.ChainBoard.Statement
import Refine.Seed.Proof.Parse

/-! # Each size that a cover can give lies within the bound on tables -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas.Std Refine.Seed Finset

theorem pads_sum {pl} (h : PlanOk pl) (k : ℕ) : ∑ u ∈ Icc 1 k, padLen pl u = padAt pl (k + 1) := by
  obtain ⟨-, -, -, -, h0, h1, -⟩ := Proof.layout pl h
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, h1 (k + 1) (by omega)]

theorem packed_sum (x : ℕ → ℕ) (k : ℕ) : 2 * ∑ u ∈ Icc 1 k, packedLen (x u) ≤ 3 * ∑ u ∈ Icc 1 k, x u + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), packedLen]; omega

theorem split_count {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (hr : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    l.length + ((List.range' 1 n).filter (· ∉ l)).length = n := by
  have p : ((List.range' 1 n).filter (· ∈ l)).Perm l :=
    (List.perm_ext_iff_of_nodup ((List.nodup_range' ..).filter _) (h.imp fun c => c.ne)).2 fun a => by
      simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_iff]
      exact ⟨fun c => c.2, fun c => ⟨by have := hr a c; omega, c⟩⟩
  have := List.length_eq_length_filter_add (l := List.range' 1 n) (· ∈ l)
  rw [p.length_eq, List.length_range'] at this
  simpa using this.symm

theorem size_le (D st root cover n) (hs : SetupOk st) (hn : st.n.val ≤ n) :
    ∀ size ∈ tableSize st D root cover, size + 4 + 6753 * st.n.val ≤ largest st.plan n := by
  intro size h
  unfold tableSize at h
  obtain ⟨-, h⟩ := Proof.Parse.ite_some h
  obtain ⟨⟨run, dealers, missing, helpers, rest⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold headOf at hv
  obtain ⟨⟨-, -, d1, -, d2, d3⟩, hv⟩ := Proof.Parse.ite_some hv
  obtain ⟨coin, -, e⟩ := Option.map_eq_some_iff.1 hv
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, e1, e2, e3, -⟩ := e
  have cnt := split_count (Proof.Trees.setOf_rising _ 96) fun x hx => ⟨(Proof.Parse.setOf_le _ _ x hx).1, d1 x hx⟩
  rw [e2, e3] at d3
  rw [e2, e1] at cnt
  rw [e1] at d2
  obtain ⟨n4, -, hf, ht, hp⟩ := hs
  have hh : missing.length * helpers.length = missing.length * (2 * st.f.val + 1) := by
    rw [d3]; split <;> simp [*]
  dsimp only [largest]
  rw [hh]
  generalize dealers.length = nd at *
  generalize missing.length = nm at *
  generalize st.n.val = N at *
  generalize st.f.val = f at *
  generalize st.t.val = t at *
  obtain ⟨a, ha⟩ : ∃ a, f = nm + a := ⟨f - nm, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, (n - 1) / 3 = f + b := ⟨(n - 1) / 3 - f, by omega⟩
  have et : nd - t = a := by omega
  have s1 := packed_sum (fun u => 21 * nd + padLen st.plan u * (nd - t) + (padLen st.plan u + 21) * (nm * (2 * f + 1)))
    (rowsOf st.plan)
  have s2 : ∑ u ∈ Icc 1 (rowsOf st.plan), (21 * nd + padLen st.plan u * (nd - t) +
      (padLen st.plan u + 21) * (nm * (2 * f + 1))) = 21 * nd * rowsOf st.plan + padAt st.plan (rowsOf st.plan + 1) * a +
        pairsLen st.plan * (nm * (2 * f + 1)) := by
    simp only [sum_add_distrib, ← sum_mul, pads_sum hp, sum_const, Nat.card_Icc, smul_eq_mul, et, pairsLen, maskAt,
      Nat.add_sub_cancel]
    ring
  have s3 : padAt st.plan (rowsOf st.plan + 1) ≤ pairsLen st.plan := Nat.le_add_right _ _
  rw [s2] at s1
  rw [hb]
  generalize padAt st.plan (rowsOf st.plan + 1) = P at *
  generalize pairsLen st.plan = Q at *
  generalize rowsOf st.plan = R at *
  have t1 : 21 * nd * R ≤ 21 * n * R := by gcongr; omega
  have t2 : nm * (2 * f + 1) + a ≤ (f + b) * (2 * (f + b) + 1) := by subst ha; nlinarith [Nat.zero_le (a * a), Nat.zero_le (nm * a)]
  have t3 : P * a + Q * (nm * (2 * f + 1)) ≤ Q * (f + b) * (2 * (f + b) + 1) :=
    calc P * a + Q * (nm * (2 * f + 1)) ≤ Q * a + Q * (nm * (2 * f + 1)) := by gcongr
      _ = Q * (nm * (2 * f + 1) + a) := by ring
      _ ≤ Q * ((f + b) * (2 * (f + b) + 1)) := by gcongr
      _ = _ := by ring
  rw [packedLen]
  omega

end Refine.ChainBoard.Proof
