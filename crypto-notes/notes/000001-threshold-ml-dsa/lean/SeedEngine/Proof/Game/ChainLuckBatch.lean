import SeedEngine.Proof.Game.Tape
import SeedEngine.Proof.CheckRing
/-! The error of the first claim is the weighted sum of the rows, and uniform weights keep a false row. -/
noncomputable section
namespace SeedEngine.Proof.Game.ChainLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

section Lists
variable {Λ σ ι β : Type} [CommRing Λ]

theorem sum_filter_slots [Fintype σ] (L : List (σ × β)) (f : σ × β → Λ) :
    ∑ s, ((L.filter fun t => t.1 = s).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have e (s : σ) : (((a :: L).filter fun t => t.1 = s).map f).sum =
        (if a.1 = s then f a else 0) + ((L.filter fun t => t.1 = s).map f).sum := by
      by_cases h : a.1 = s <;> simp [List.filter_cons, h]
    simp only [e, sum_add_distrib, ih, sum_ite_eq, mem_univ, if_true, List.map_cons, List.sum_cons]

theorem sum_getElem (L : List β) (f : β → Λ) : (L.map f).sum = ∑ i ∈ range L.length, (L[i]?.map f).getD 0 := by
  induction L with
  | nil => simp
  | cons a L ih => simp [sum_range_succ', ih, add_comm]

/-- A layout that holds each entry once keeps the sum. -/
theorem sum_layout (L : List β) (f : β → Λ) (N : ℕ) (lay : ℕ → Option ℕ)
    (h : ∀ i < L.length, ∃! n, n < N ∧ lay n = some i) :
    ∑ n ∈ range N, ((lay n).bind fun i => L[i]?.map f).getD 0 = (L.map f).sum := by
  have e (n : ℕ) : ((lay n).bind fun i => L[i]?.map f).getD 0 =
      ∑ i ∈ range L.length, if lay n = some i then (L[i]?.map f).getD 0 else 0 := by
    rcases lay n with _ | j
    · simp
    · simp only [Option.bind_some, Option.some.injEq, sum_ite_eq, mem_range]
      split_ifs with hj
      · rfl
      · rw [List.getElem?_eq_none (not_lt.1 hj)]; rfl
  simp only [e]
  rw [sum_comm, sum_getElem]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := h i (mem_range.1 hi)
  rw [sum_eq_single n (fun m hm ne => if_neg fun k => ne (h3 m ⟨mem_range.1 hm, k⟩)) (fun k => absurd (mem_range.2 h1) k),
    if_pos h2]

/-- Weights with one or two factors keep a value that is not zero. -/
theorem weights_pairs {A B : Type} [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B] (g : A × Option B → Λ) (h : g ≠ 0) :
    mean (unif ((A → Λ) × (B → Λ))) (fun α => ind (∑ a, α.1 a.1 * ((a.2.map α.2).getD 1 * g a) = 0)) ≤ 2 / residues Λ := by
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h
  let col : (B → Λ) → A → Λ := fun β a => g (a, none) + ∑ b, β b * g (a, some b)
  have e (α : A → Λ) (β : B → Λ) : ∑ a : A × Option B, α a.1 * ((a.2.map β).getD 1 * g a) = ∑ a, α a * col β a := by
    simp [col, Fintype.sum_prod_type, Fintype.sum_option, mul_add, mul_sum]
  have first : mean (unif (B → Λ)) (fun β => ind (col β = 0)) ≤ 1 / residues Λ := by
    by_cases k : (fun b => g (a₀.1, some b)) = 0
    · refine mean_le _ fun β _ => (ind_neg fun z => ha ?_).le.trans zero_le
      have k' (b : B) : g (a₀.1, some b) = 0 := congrFun k b
      have z' : g (a₀.1, none) = 0 := by simpa [col, k'] using congrFun z a₀.1
      obtain ⟨a, _ | b⟩ := a₀
      exacts [z', k' b]
    · exact (mean_ind_mono _ fun β _ hβ => eq_neg_of_add_eq_zero_right (congrFun hβ a₀.1)).trans
        ((blinds Λ B _).2 k (-g (a₀.1, none)))
  rw [mean_unif_prod, mean_comm]
  refine (mean_le_add_bad _ (g' := fun _ => 1 / residues Λ) (B := fun β => col β = 0)
    (fun _ => mean_ind_le_one ..) fun β _ hβ => ?_).trans ?_
  · simpa only [e] using (blinds Λ A (col β)).2 hβ 0
  · rw [mean_const, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_div]
    gcongr
end Lists

variable {P : G.Program} {c : G.Rg}

/-- The weighted sum of the rows. -/
def rowSum (P : G.Program) (c : G.Rg) (W : G.World) (v : G.Seen) : (G.ring c).Λ :=
  (P.lines.map fun l => P.omega c v l * (P.row c none W v l).value).sum

theorem rows_sum {Λ : Type} [CommRing Λ] (L : List G.Line) (R : G.Line → G.Row Λ) (ω : G.Line → Λ) :
    ∑ s, (((L.flatMap fun l => ((R l).prods.filter fun t => t.1 = s).map fun t => (ω l * t.2.1, t.2.2)).map
      fun a => a.1 * a.2).sum - -(L.map fun l => ω l * (R l).lin s).sum) = (L.map fun l => ω l * (R l).value).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have e := sum_filter_slots (R l).prods fun t => ω l * t.2.1 * t.2.2
    have e' : ((R l).prods.map fun t => ω l * t.2.1 * t.2.2).sum = ω l * ((R l).prods.map fun a => a.2.1 * a.2.2).sum := by
      simp only [mul_assoc, List.sum_map_mul_left]
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Row.value,
      List.map_map, Function.comp_def, sub_neg_eq_add, sum_add_distrib, mul_add, mul_sum, ← e', ← e]
    ring

theorem plain_error (W : G.World) (v : G.Seen) :
    ∑ s, (((P.entries c none W v s).map fun a => a.1 * a.2).sum - (P.batch c none W v).Z s) = rowSum P c W v :=
  rows_sum P.lines (P.row c none W v) (P.omega c v)

theorem batch_error (hP : P.Shape X) (hc : P.Folds c) (W : G.World) (v : G.Seen) :
    (P.batch c none W v).error (P.blocks c).prod = rowSum P c W v := by
  rw [← plain_error, Triple.error]
  refine sum_congr rfl fun s _ => congrArg (· - _) ?_
  have h := hP.folds c none W v s
  rw [if_pos hc] at h
  rw [← hP.joins, ← sum_layout _ _ _ _ fun i hi => h i hi.le, SeedEngine.inner]
  refine sum_congr rfl fun n _ => ?_
  simp only [Program.batch]
  rcases P.layout c s n with _ | i
  · simp
  · simp only [Option.map_some, Option.getD_some, Option.bind_some]
    rcases (P.products c none W v s)[i]? with _ | a <;> simp

theorem weights_le (hP : P.Shape X) (hs : P.Separates) {W : G.World} (hW : P.Values W.toHand) {v : G.Seen}
    (h : ∃ l, (P.row c none W v l).value ≠ 0) :
    mean (unif ((G.A → (G.ring c).Λ) × (G.B → (G.ring c).Λ))) (fun α => ind ((P.lines.map fun l =>
      α.1 (P.pair l).1 * (((P.pair l).2.map α.2).getD 1 * P.scale c l) * (P.row c none W v l).value).sum = 0)) ≤
      2 / residues (G.ring c).Λ := by
  obtain ⟨l₀, hl⟩ := h
  refine le_trans (le_of_eq (congrArg _ (funext fun α => ind_congr (Eq.congr_left ?_))))
    (weights_pairs (fun a => ∑ l with P.pair l = a, P.scale c l * (P.row c none W v l).value) fun z =>
      hl (hs c W v hW (P.pair l₀) (congrFun z _) l₀ rfl))
  rw [← List.sum_toFinset _ hP.lines.1, eq_univ_of_forall fun l => List.mem_toFinset.2 (hP.lines.2 l),
    ← sum_fiberwise univ P.pair]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [(mem_filter.1 hl).2]
  ring

end SeedEngine.Proof.Game.ChainLuck
