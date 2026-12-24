import Refine.SeedEngineFirm.Proof.Builder.Mode
import Refine.SeedEngine.Proof.Full.Rules.Folds
/-! # The sizes and rounds of a check of a firm program -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec most upto cuts Binary le_most most_le)
open Full (Firm least lineWires mem_get)
variable {c : Program} {n after : ℕ} {P : Plan} {lines : List ℕ} {all : List (Ring × Ring × ℕ)} {R : Ring × Ring × ℕ}

/-! ## Lines -/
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
theorem bySlot_nodup (h : lines.Nodup) (ring : Ring) : (bySlot P lines ring).Nodup :=
  List.nodup_flatMap.2 ⟨fun _ _ => h.filter _, List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ e _ a b =>
    e ((mem_inSlot.1 a).2.1.symm.trans (mem_inSlot.1 b).2.1)⟩
theorem bySlot_length (h : lines.Nodup) (ring : Ring) : (bySlot P lines ring).length ≤ lines.length :=
  (List.subperm_of_subset (bySlot_nodup h ring) fun _ a => (mem_bySlot.1 a).1).length_le
theorem ring_cases (hR : R ∈ rings c) : R = (.Bit, .K, 256) ∨ R = (.Residue, .F, 11) ∨ R = (.Short, .P26, 26) ∨
    R = (.Z (c.wide.getD 1#usize), .L (c.wide.getD 1#usize), 256) := by simpa [rings, Full.rings] using hR
theorem rings_ok (hR : R ∈ rings c) : 0 < R.2.2 ∧ R.2.2 ≤ 256 ∧ ∀ a, Likes a R.1 → ¬ Likes a R.2.1 := by
  rcases ring_cases hR with rfl | rfl | rfl | rfl <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro a (rfl | ⟨⟨k, rfl⟩, -⟩) <;> simp [Likes, Binary]
theorem linesOf_nodup (h : lines.Nodup) (hR : R ∈ rings c) : (linesOf P lines R).Nodup :=
  List.nodup_append.2 ⟨bySlot_nodup h _, bySlot_nodup h _, fun _ a _ b e =>
    (rings_ok hR).2.2 _ (mem_bySlot.1 a).2.2 (e ▸ (mem_bySlot.1 b).2.2)⟩
theorem taking_sub : (taking P lines all).Sublist all := List.filter_sublist
theorem taking_length : (taking P lines (rings c)).length ≤ 4 := taking_sub.length_le

/-! ## Counts -/
theorem sum_filter (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) : ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : p a <;> simp [e, ih]
theorem most_add (l : List ℕ) {f g : ℕ → ℕ} {B : ℕ} (h : ∀ a b, f a + g b ≤ B) : most (l.map f) + most (l.map g) ≤ B := by
  have a (b) : most (l.map f) ≤ B - g b := most_le fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; have := h a b; omega
  have b : most (l.map g) ≤ B - most (l.map f) := most_le fun x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; have := a b; have := h 0 b; omega
  have := a 0; omega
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
/-- The entries after the first level, or after the first two. -/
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

/-! ## Rounds -/
/-- The round whose coins weigh the rows of a ring. -/
def weighedAt (P : Plan) (lines : List ℕ) (after : ℕ) (all : List (Ring × Ring × ℕ)) (R : Ring × Ring × ℕ) : ℕ :=
  if P.run then if counts P lines after all R = [] then commitRound P lines after all - 1
    else openRound P lines after all - 1 - (counts P lines after all R).length else after
theorem open_lt : openRound P lines after all < commitRound P lines after all := Nat.lt_succ_of_le (le_max_left ..)
theorem after_le : after ≤ stands P lines after R := le_max_left ..
/-- The levels fit between the round after which the lines stand and Open. -/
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
    (l ≠ [] → w + l.length < openRound P lines after all) ∧ w + l.length < commitRound P lines after all ∧
      (P.run = true → stands P lines after R ≤ w) ∧ (P.run = false → w = after) := by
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
theorem le_stands {i : ℕ} (hi : i ∈ linesOf P lines R) : standing P i ≤ stands P lines after R :=
  le_max_of_le_right (le_most (List.mem_map_of_mem hi))

/-! ## On a program -/
namespace Sized
variable (h : Firm c n)
include h
theorem slots_le : c.plan.terms.slots.val ≤ 11 := by obtain ⟨-, -, a, -, -, b, d⟩ := h.terms; omega
theorem checks (hR : R ∈ rings c) : Full.Checks R.2.1 := by
  rcases ring_cases hR with rfl | rfl | rfl | rfl
  iterate 3 exact .inl (by simp [Full.Whole])
  refine .inr ⟨.inr ⟨rfl, _, rfl, ?_⟩, _, rfl⟩
  cases e : c.wide with
  | none => simp
  | some b => exact h.wide b e
theorem standing_le {i : ℕ} (hi : i < c.plan.lines.val.length) : standing c.plan i ≤ n := by
  obtain ⟨-, s, -, a, b, -⟩ := h.lines _ (mem_get hi)
  refine most_le fun y hy => ?_
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    exact (h.wire ((List.mem_append.1 hw).elim (a w) fun z => (s w z).2)).2.2.1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact (h.shown (b u (Option.mem_toList.1 hu))).2
variable (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length)
include hl
theorem length_le : lines.length ≤ n :=
  ((List.subperm_of_subset (l₂ := List.range _) hl.1 fun i hi => List.mem_range.2 (hl.2 i hi)).length_le.trans (by simp)).trans h.lines_le
theorem sizes_le (hR : R ∈ rings c) : groups c.plan lines R + singles c.plan lines R ≤ 2 * n := by
  obtain ⟨p, -, apart⟩ := rings_ok hR
  have a := (Full.Code.sum_among c.plan.lines.val Full.Code.weightOf hl.1 hl.2).trans h.sums.2.2.1
  have b := (Full.Code.sum_among c.plan.lines.val (Full.starOf c.plan) hl.1 hl.2).trans h.stars
  refine most_add _ fun s t => le_trans ?_ ((Nat.add_le_add a b).trans (by omega))
  simp only [inSlot, sum_filter, ← List.sum_map_add, decide_eq_true_eq]
  refine List.sum_le_sum fun i _ => ?_
  change _ ≤ Full.Code.weightOf (line c.plan i) + Full.starOf c.plan (line c.plan i)
  have x := apart (line c.plan i).ring
  unfold Likes at x
  generalize line c.plan i = L at *
  have u (k) (hk : k ≤ L.count.val) : k * L.form.products.val.length ≤ (L.count.val + 1) * (L.form.products.val.length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have u1 := u _ (Build.Code.Rows.upto_le (a := L.count.val) p)
  have u2 := u _ le_rfl
  have u3 : _ ≤ Full.joinedOf L := Full.Code.dotted_le L
  have u4 : L.form.star.elim 0 (fun a => (node c.plan a.2.val).count.val) ≤ Full.starOf c.plan L := by
    unfold Full.starOf starWires; cases L.form.star <;> simp
  unfold Full.Code.weightOf Full.Code.dottedOf at *
  split_ifs with e1 e2 e3 <;> first | omega | tauto
theorem either_small (hR : R ∈ rings c) (k : ℕ) :
    let l := if Single c.plan lines R then least (singles c.plan lines R) k else eights c.plan lines R
    l.length ≤ 33 ∧ ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8 := by
  have := sizes_le h hl hR
  have := h.small
  dsimp only
  split
  · exact ⟨by rw [Full.least_length]; exact Full.depth_le_of (by omega) k, Full.least_small _ _⟩
  · exact (eights_small (rings_ok hR).2.1 (by omega)).imp_left (·.trans (by norm_num))
theorem fewest_small (hR : R ∈ rings c) : (fewest c.plan lines R).length ≤ 33 ∧ ∀ b ∈ fewest c.plan lines R, 2 ≤ b ∧ b ≤ 8 :=
  either_small h hl hR 0
theorem counts_small (hR : R ∈ rings c) (after all) :
    (counts c.plan lines after all R).length ≤ 33 ∧ ∀ b ∈ counts c.plan lines after all R, 2 ≤ b ∧ b ≤ 8 := either_small h hl hR _
theorem stands_le (after R) : stands c.plan lines after R ≤ max n after :=
  max_le (le_max_right ..) ((most_le fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact standing_le h (hl.2 i (mem_linesOf.1 hi).1)).trans (le_max_left ..))
theorem rounds_le (after : ℕ) :
    openRound c.plan lines after (rings c) ≤ max n after + 34 ∧ commitRound c.plan lines after (rings c) ≤ max n after + 35 := by
  have a : openRound c.plan lines after (rings c) ≤ max n after + 34 := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    have := stands_le h hl after R
    have := (fewest_small h hl hR).1
    split <;> omega
  have b : most ((taking c.plan lines (rings c)).map (stands c.plan lines after)) ≤ max n after := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact stands_le h hl after R
  exact ⟨a, by unfold commitRound; omega⟩
end Sized

end Refine.SeedEngineFirm.Builder
