import Refine.SeedEngine.Proof.Full.Rules.Grow
import Refine.SeedEngine.Proof.Full.Sorted
import Refine.SeedEngine.Proof.Full.Least
/-! # The lines and counts of a check are those that the check asks for -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (cuts cutIn upto)
variable {c : Program} {n : ℕ} {X : Type} {C : Check.Checks X} {R : Ring × Ring × ℕ}

theorem cutIn_zero {n : ℕ} (h : 1 < n) : cutIn n 0 = min 8 n := by
  unfold cutIn
  rw [List.find?_eq_none.2 fun b _ => by simp; omega]; rfl
theorem cuts_later {k n : ℕ} (h : n ≤ 2 ^ k) : Check.Later n (cuts k 0 n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [cuts]
    split
    · rename_i a
      refine ⟨a, cutIn_zero a, ih ?_⟩
      rw [cutIn_zero a]
      show (n + min 8 n - 1) / min 8 n ≤ _
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      have : 2 ≤ min 8 n := by omega
      have := Nat.mul_le_mul_left (2 ^ k) this
      rw [Nat.succ_mul]; omega
    · show n ≤ 1
      omega
/-- The check ring C has the rings and the group of R. -/
def Names (C : Check.Checks X) (R : Ring × Ring × ℕ) : Prop := R ∈ rings ∧ C.small = R.1 ∧ C.whole = R.2.1 ∧ C.pack = R.2.2
theorem namesK : Names Check.checkK (.Bit, .K, 256) := ⟨by simp [rings], rfl, rfl, rfl⟩
theorem namesF : Names Check.checkF (.Residue, .F, 11) := ⟨by simp [rings], rfl, rfl, rfl⟩
theorem namesP : Names Check.checkP (.Short, .P26, 26) := ⟨by simp [rings], rfl, rfl, rfl⟩
theorem Names.lane (x : Names C R) : LaneRing R.1 ∧ ¬ LaneRing R.2.1 ∧ ¬ Whole R.1 ∧ Whole R.2.1 := by
  have := x.1
  simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> simp [LaneRing, Whole]
theorem lineOk_of (h : Firm c n) (x : Names C R) {i : ℕ} (hi : i < c.plan.lines.val.length) (y : LineFits c (line c.plan i))
    (hr : (line c.plan i).ring = R.1 ∨ (line c.plan i).ring = R.2.1) : Check.LineOk C c.plan i := by
  obtain ⟨l1, l2, l3, l4⟩ := x.lane
  have f1 := (h.lines _ (mem_get hi)).1.served
  have f2 := h.starless (mem_get hi)
  obtain ⟨-, y2, y3, y4⟩ := y
  have small : LaneRing (line c.plan i).ring → (line c.plan i).ring = C.small := fun z => x.2.1 ▸ hr.resolve_right fun e => l2 (e ▸ z)
  refine ⟨fun d hd => ?_, fun a ha => ⟨small (y3 a ha).1, (y3 a ha).1, (y3 a ha).2.1⟩, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := y2 d hd
    exact ⟨small (a1.1.imp id .inr), a1, a2, a3, a4, f2, a5, a6⟩
  · unfold Check.RowOk
    change Served (line c.plan i).ring at f1
    change (line c.plan i).form.star = none at f2
    generalize line c.plan i = L at *
    generalize L.slot = s at *
    cases s <;> simp only at y4 ⊢
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := y4
      exact ⟨x.2.2.1 ▸ hr.resolve_left fun e => l3 (e ▸ .inl a1), a2, a3, f2, a4, a5, a1 ▸ a6.imp fun _ z => ⟨z.1, z.2.1⟩⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := y4
      refine ⟨a1.1, fun e => a2 (e.elim (fun e => (e.trans x.2.2.1) ▸ l4) fun e => ?_), a3, fun a ha => (a4 a ha).1, fun u hu => ((a5 u hu).told (.inl rfl)).1⟩
      exact absurd (e.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr (.inl e)))) f1.not_wide

section
variable {P : Plan} {among : List ℕ} {f : Folds} (x : Names C R)
  (h1 : nats f.small.val = linesIn P among R.1) (h2 : nats f.whole.val = linesIn P among R.2.1) (h3 : ∀ i ∈ Check.order f, Check.LineOk C P i)
  (h4 : ∀ i ∈ among, (line P i).form.star = none)
include x h1 h2 h3 h4
theorem groups_singles : Check.groups C P f = groups P among R ∧ Check.singles C P f = singles P among R := by
  have ne : R.1 ≠ R.2.1 := (Code.rings_ok x.1).1
  have ng : C.small ≠ .Large := fun e => by
    have := (Code.rings_ok x.1).2.2.2.1
    rw [← x.2.1, e] at this; simp [Served, PlainRing] at this
  unfold Check.groups Check.singles Check.smallProducts groups singles
  rw [if_neg ng, if_neg ng, Nat.add_zero, h1, h2]
  refine ⟨congrArg List.sum (List.map_congr_left fun i hi => ?_), ?_⟩
  · have r : (line P i).ring = C.small := x.2.1 ▸ of_decide_eq_true (List.mem_filter.1 hi).2
    unfold Check.takes
    cases e : (line P i).dot with
    | none => rw [Option.elim_none, if_pos r, x.2.2.2]; rfl
    | some d => simp [((h3 i (List.mem_append_left _ (h1 ▸ hi))).1 d e).2.2.2.2.1]
  · rw [List.sum_eq_zero (l := (linesIn P among R.1).map (Check.starLanes P)) fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      simp [Check.starLanes, h4 i (List.mem_filter.1 hi).1], Nat.add_zero, Nat.add_comm]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun i hi => ?_))
    have r : (line P i).ring ≠ C.small := by rw [of_decide_eq_true (List.mem_filter.1 hi).2, x.2.1]; exact ne.symm
    unfold Check.takes
    cases e : (line P i).dot with
    | none => rw [Option.elim_none, if_neg r]
    | some d => exact absurd ((h3 i (List.mem_append_right _ (h2 ▸ hi))).1 d e).1 r
/-- The counts of a batch, and those of a run on groups of products. -/
theorem counts_eights (hs : groups P among R + singles P among R < 2 ^ 32) (hb : nats f.blocks.val = eights P among R)
    (hp : f.split = decide (Splits P among R)) (hr : P.run = true → ¬ Single P among R) : Check.Counts C P f := by
  obtain ⟨e1, e2⟩ := groups_singles x h1 h2 h3 h4
  have pk := (Code.rings_ok x.1).2.2.1
  unfold Check.Counts
  simp only [e1, e2, hb, hp, decide_eq_true_eq, x.2.2.1, x.2.2.2]
  refine ⟨Iff.rfl, ?_⟩
  have up : ∀ a b, 0 < b → upto a b ≤ a := fun a b hb => Build.Code.Rows.upto_le hb
  split <;> rename_i a
  · have ne : eights P among R ≠ [] := by unfold eights; rw [if_pos a]; split <;> simp
    rw [if_neg fun y => hr y.1 ⟨y.2, ne⟩]
    unfold eights
    rw [if_pos a]
    generalize hb' : (if groups P among R = 0 ∧ singles P among R < 8 then singles P among R + 1 else 8) = b
    have : 0 < b := by rw [← hb']; split <;> omega
    have u1 := up (groups P among R) b this
    have u2 := up (singles P among R + 1) b this
    have u3 := up (upto (groups P among R) b) 8 (by omega)
    have u4 := up (upto (singles P among R + 1) b) 8 (by omega)
    have m1 : R.2.2 * upto (groups P among R) b ≤ 256 * 2 ^ 32 := Nat.mul_le_mul pk (by omega)
    have m2 : R.2.2 * upto (upto (groups P among R) b) 8 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul pk (by omega)
    split
    · exact ⟨_, rfl, cuts_later (by show R.2.2 * upto (upto _ b) 8 + upto (upto _ b) 8 ≤ _; omega)⟩
    · exact ⟨_, rfl, cuts_later (by show R.2.2 * upto _ b + upto _ b ≤ _; omega)⟩
  · have : nats f.blocks.val = [] := by rw [hb]; unfold eights; exact if_neg a
    simpa [nats] using this
theorem counts_run (hs : groups P among R + singles P among R < 2 ^ 32) {after : ℕ} (hb : nats f.blocks.val = counts P among after R)
    (hp : f.split = decide (Splits P among R)) (hr : P.run = true) : Check.Counts C P f := by
  unfold counts at hb
  split at hb <;> rename_i s
  · obtain ⟨e1, e2⟩ := groups_singles x h1 h2 h3 h4
    have a : P.parties.folds = true ∧ 0 < groups P among R + singles P among R := by
      by_contra y
      exact s.2 (by unfold eights; exact if_neg y)
    unfold Check.Counts
    simp only [e1, e2, hb, hp, decide_eq_true_eq, x.2.2.1]
    refine ⟨Iff.rfl, ?_⟩
    rw [if_pos a, if_pos ⟨hr, s.1⟩]
    exact ⟨least_small _ _, (least_facts _ _).2.1⟩
  · exact counts_eights x h1 h2 h3 h4 hs hb hp fun _ => s
end
/-- The lines of a ring have a size under the cap. -/
theorem size_lt (h : Firm c n) {f : Folds} (h1 : (Check.order f).Nodup) (h2 : ∀ i ∈ Check.order f, i < c.plan.lines.val.length) :
    ((Check.order f).map fun i => (line c.plan i).count.val * ((line c.plan i).form.products.val.length + 1) + Check.starLanes c.plan i +
      Check.joined c.plan i).sum < cap := by
  have a := (Code.sum_among c.plan.lines.val Code.weightOf h1 h2).trans h.sums.2.2.1
  have := h.small
  refine lt_of_le_of_lt ((List.sum_le_sum fun i hi => ?_).trans a) (by unfold cap; omega)
  have s : Check.starLanes c.plan i = 0 := by
    unfold Check.starLanes; rw [show (line c.plan i).form.star = none from h.starless (mem_get (h2 i hi))]; rfl
  rw [s]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Code.dotted_le _)
theorem order_nodup {P : Plan} {among : List ℕ} {f : Folds} (hR : R ∈ rings) (h : among.Nodup) (h1 : nats f.small.val = linesIn P among R.1)
    (h2 : nats f.whole.val = linesIn P among R.2.1) : (Check.order f).Nodup := by
  unfold Check.order
  rw [h1, h2]
  refine List.nodup_append.2 ⟨h.filter _, h.filter _, fun a ha b hb e => (Code.rings_ok hR).1 ?_⟩
  rw [← of_decide_eq_true (List.mem_filter.1 ha).2, e, of_decide_eq_true (List.mem_filter.1 hb).2]

end Refine.SeedEngine.Batch.Full
