import Refine.FrazilRobust.Proof.Safe.Plans.Base
import Refine.SeedEngine.Proof.Full.Least
import Refine.SeedEngine.Proof.Full.Sorted
import Refine.SeedEngine.Proof.Full.Rules.Counts
/-! # The levels and rounds of a check -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngineFirm.Builder (rings inSlot bySlot linesOf groups singles eights Single fewest counts stands standing openRound commitRound taking
  tallied onFirm)
open Refine.SeedEngine.Batch.Build (upto cuts Binary Makes)
open Refine.SeedEngine.Batch.Full (least)
variable {c : Program} {after : ℕ} {P : Plan} {lines : List ℕ} {all : List (Ring × Ring × ℕ)} {R : Ring × Ring × ℕ}

/-- The ring a counts as this ring. -/
def Likes (a ring : Ring) : Prop := a = ring ∨ Binary a ∧ Binary ring
theorem mem_inSlot {s i ring} : i ∈ inSlot P lines s ring ↔ i ∈ lines ∧ (line P i).slot.elim 0 (·.val) = s ∧ Likes (line P i).ring ring := by
  simp only [inSlot, List.mem_filter, decide_eq_true_eq, Likes]
theorem mem_bySlot {i ring} : i ∈ bySlot P lines ring ↔
    i ∈ lines ∧ (line P i).slot.elim 0 (·.val) < P.terms.slots.val ∧ Likes (line P i).ring ring := by
  simp only [bySlot, List.mem_flatMap, List.mem_range, mem_inSlot]
  exact ⟨fun ⟨_, a, b, e, d⟩ => ⟨b, e ▸ a, d⟩, fun ⟨a, b, d⟩ => ⟨_, b, a, rfl, d⟩⟩
theorem mem_linesOf {i} : i ∈ linesOf P lines R ↔ i ∈ lines ∧ (line P i).slot.elim 0 (·.val) < P.terms.slots.val ∧
    (Likes (line P i).ring R.1 ∨ Likes (line P i).ring R.2.1) := by
  simp only [linesOf, List.mem_append, mem_bySlot]; tauto
theorem ring_cases (hR : R ∈ rings c) : R = (.Bit, .K, 256) ∨ R = (.Residue, .F, 11) ∨ R = (.Short, .P26, 26) ∨
    R = (.Z (c.wide.getD 1#usize), .L (c.wide.getD 1#usize), 256) := by simpa [rings, Full.rings] using hR
theorem taking_sub : (taking P lines all).Sublist all := List.filter_sublist
theorem cuts_short {k j m : ℕ} (h : m ≤ 8 ^ j) : (cuts k 0 m).length ≤ j := by
  induction k generalizing j m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [cuts]
    split
    · rename_i a
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by cases j <;> [(rw [pow_zero] at h; omega); rfl]⟩
      refine Nat.succ_le_succ (ih ?_)
      have : 0 < 8 ^ j := by positivity
      rw [Full.cutIn_zero a, upto, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      rw [pow_succ] at h
      rcases le_total 8 m with e | e
      · rw [min_eq_left e]; omega
      · rw [min_eq_right e, Nat.succ_mul]; have := Nat.le_mul_of_pos_left m this; omega
    · exact Nat.zero_le _
theorem entries_lt (hR : R.2.2 ≤ 256) {g w b : ℕ} (hb : 0 < b) (h : g + w < 2 ^ 33) :
    R.2.2 * upto g b + upto (w + 1) b ≤ 8 ^ 14 ∧ R.2.2 * upto (upto g b) 8 + upto (upto (w + 1) b) 8 ≤ 8 ^ 14 := by
  have up (a b) (hb : 0 < b) : upto a b ≤ a := Build.Code.Rows.upto_le hb
  have u1 := up g b hb
  have u2 := up (w + 1) b hb
  have u3 := up (upto g b) 8 (by omega)
  have u4 := up (upto (w + 1) b) 8 (by omega)
  have m1 : R.2.2 * upto g b ≤ 256 * 2 ^ 33 := Nat.mul_le_mul hR (by omega)
  have m2 : R.2.2 * upto (upto g b) 8 ≤ 256 * 2 ^ 33 := Nat.mul_le_mul hR (by omega)
  omega
theorem eights_small (hR : R.2.2 ≤ 256) (h : groups P lines R + singles P lines R < 2 ^ 33) :
    (eights P lines R).length ≤ 16 ∧ ∀ b ∈ eights P lines R, 2 ≤ b ∧ b ≤ 8 := by
  unfold eights
  dsimp only
  split
  · rename_i e
    generalize hb : (if groups P lines R = 0 ∧ singles P lines R < 8 then singles P lines R + 1 else 8) = b
    have : 2 ≤ b ∧ b ≤ 8 := by rw [← hb]; split <;> omega
    obtain ⟨x, y⟩ := entries_lt hR (b := b) (by omega) h
    have x := cuts_short (k := 64) x
    have y := cuts_short (k := 64) y
    have z := fun m => (Full.Code.cuts_small 64 m).2
    split <;> simp only [List.length_cons, List.forall_mem_cons]
    exacts [⟨by omega, this, by omega, z _⟩, ⟨by omega, this, z _⟩]
  · simp
theorem single_pos (h : Single P lines R) : P.parties.folds = true ∧ 0 < singles P lines R := by
  by_contra e
  exact h.2.2 (by unfold eights; exact if_neg fun z => e ⟨z.1, by have := h.2.1; omega⟩)
theorem fewest_nil : fewest P lines R = [] ↔ counts P lines after all R = [] := by
  unfold fewest counts
  split
  · rename_i s
    have a (k) : least (singles P lines R) k ≠ [] := List.length_pos_iff.1 (Full.least_length .. ▸ Full.depth_pos (single_pos s).2 k)
    exact iff_of_false (a _) (a _)
  · rfl
/-- The round whose coins weigh the rows of a ring. -/
def weighedAt (P : Plan) (lines : List ℕ) (after : ℕ) (all : List (Ring × Ring × ℕ)) (R : Ring × Ring × ℕ) : ℕ :=
  if P.run then if counts P lines after all R = [] then commitRound P lines after all - 1
    else openRound P lines after all - 1 - (counts P lines after all R).length else after
theorem open_lt : openRound P lines after all < commitRound P lines after all := Nat.lt_succ_of_le (le_max_left ..)
theorem after_le : after ≤ stands P lines after R := le_max_left ..
theorem counts_fit (hR : R ∈ all) (h : counts P lines after all R ≠ []) :
    stands P lines after R + (counts P lines after all R).length + 1 ≤ openRound P lines after all := by
  have a : stands P lines after R + (fewest P lines R).length + 1 ≤ openRound P lines after all :=
    le_most (List.mem_map.2 ⟨R, hR, if_neg (mt fewest_nil.1 h)⟩)
  unfold fewest counts at *
  split <;> rename_i s
  · rw [if_pos s, Full.least_length] at a
    have := Full.depth_le_levels (n := singles P lines R) (l := openRound P lines after all - 1 - stands P lines after R) (by omega)
    rw [Full.least_length]; omega
  · rwa [if_neg s] at a
theorem in_time (hR : R ∈ taking P lines all) : let l := counts P lines after all R; let w := weighedAt P lines after all R
    (l ≠ [] → after < openRound P lines after all) ∧ w + l.length < commitRound P lines after all ∧ after ≤ w := by
  have o := open_lt (P := P) (lines := lines) (after := after) (all := all)
  have a := after_le (P := P) (lines := lines) (after := after) (R := R)
  have b : stands P lines after R < commitRound P lines after all :=
    Nat.lt_succ_of_le (le_max_of_le_right (le_most (List.mem_map_of_mem hR)))
  have f := counts_fit (P := P) (lines := lines) (after := after) (taking_sub.subset hR)
  unfold weighedAt
  by_cases e : counts P lines after all R = []
  · cases P.run <;> simp [e] <;> omega
  · have := f e
    cases P.run <;> simp [e] <;> omega
section
variable (hs : ∀ R ∈ rings c, groups P lines R + singles P lines R < 2 ^ 33)
include hs
theorem either_small (hR : R ∈ rings c) (k : ℕ) : let l := if Single P lines R then least (singles P lines R) k else eights P lines R
    l.length ≤ 33 ∧ ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8 := by
  have := hs R hR
  dsimp only
  split
  · exact ⟨by rw [Full.least_length]; exact Full.depth_le_of (by omega) k, Full.least_small _ _⟩
  · exact (eights_small (by rcases ring_cases hR with rfl | rfl | rfl | rfl <;> simp) this).imp_left (·.trans (by norm_num))
theorem commit_le {S : ℕ} (hS : after ≤ S ∧ ∀ i ∈ lines, standing P i ≤ S) : commitRound P lines after (rings c) ≤ S + 35 := by
  have s (R) : stands P lines after R ≤ S := max_le hS.1 (most_map fun i hi => hS.2 i (mem_linesOf.1 hi).1)
  have a : openRound P lines after (rings c) ≤ S + 34 := most_map fun R hR => by
    have := s R
    have : (fewest P lines R).length ≤ 33 := (either_small hs hR 0).1
    split <;> omega
  have b : most ((taking P lines (rings c)).map (stands P lines after)) ≤ S := most_map fun R _ => s R
  unfold commitRound; omega
end
/-- The groups and whole products of lines with no dot. -/
theorem sizes_le {n : ℕ} (hl : lines.Nodup ∧ ∀ i ∈ lines, i < P.lines.val.length) (hR : R ∈ rings c) (dot : ∀ L ∈ P.lines.val, L.dot = none)
    (h : (P.lines.val.map fun L => L.count.val * L.form.products.val.length + L.form.star.elim 0 fun a => (node P a.2.val).count.val).sum ≤ n) :
    groups P lines R + singles P lines R ≤ 3 * n := by
  have p : 0 < R.2.2 := by rcases ring_cases hR with rfl | rfl | rfl | rfl <;> simp
  have one (s ring) (f : ℕ → ℕ) (hf : ∀ i ∈ lines, f i ≤ (line P i).count.val * (line P i).form.products.val.length +
      (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val) : ((inSlot P lines s ring).map f).sum ≤ n :=
    (List.sum_le_sum fun i m => hf i (mem_inSlot.1 m).1).trans ((Full.Code.sum_among P.lines.val _ (hl.1.filter _)
      fun i m => hl.2 i (mem_inSlot.1 m).1).trans h)
  have a : groups P lines R ≤ n := most_map fun s _ => one s _ _ fun i _ =>
    (Nat.mul_le_mul_right _ (Build.Code.Rows.upto_le p)).trans (Nat.le_add_right ..)
  have b : singles P lines R ≤ n + n := most_map fun s _ => Nat.add_le_add
    (one s _ _ fun i m => by rw [show (line P i).dot = none from dot _ (bang_mem (hl.2 i m))]; simp) (one s _ _ fun i _ => Nat.le_add_right ..)
  omega

end Refine.RobustPlans
