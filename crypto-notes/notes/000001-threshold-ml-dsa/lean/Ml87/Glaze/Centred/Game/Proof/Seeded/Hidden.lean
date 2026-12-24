import Ml87.Glaze.Centred.Game.Proof.Seeded.Cells
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Hidden` at the constants of ML-DSA-87.
/-! # The names that the corrupt parties do not hold -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Classical Function
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {oneKey : Bool} {C : Finset (Party ρ)} {d : Deal ρ} {r : Rest ρ}

/-- The points that belong to a name which no party of `C` holds. -/
def Hidden (C : Finset (Party ρ)) : Ora₄ ρ → Prop
  | .piece _ U => C ⊆ U.1 | .noiseKey G _ | .noise _ G => Disjoint C G | _ => True
/-- The names that `C` holds come from `a`, and the others from `b`. -/
def mix (C : Finset (Party ρ)) (a b : Names ρ) : Names ρ :=
  (b.1, fun U => if C ⊆ U.1 then b.2.1 U else a.2.1 U, b.2.2.1, fun G => if Disjoint C G then b.2.2.2 G else a.2.2.2 G)
theorem mean_swap {X : Type} [Fintype X] [Nonempty X] {m : X → X → X} (back : ∀ a b, m (m a b) (m b a) = a) (F : X → ℝ≥0∞) :
    mean (Common.unif X) F = mean (Common.unif X) fun a => mean (Common.unif X) fun b => F (m a b) := by
  have inv : Involutive fun p : X × X => (m p.1 p.2, m p.2 p.1) := fun p => Prod.ext (back ..) (back ..)
  have := mean_unif_equiv inv.toPerm fun p => F p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (congrArg _ (funext fun a => (mean_const _ (F a)).symm)).trans this.symm
theorem mean_mix (C : Finset (Party ρ)) (F : Names ρ → ℝ≥0∞) :
    mean (Common.unif _) F = mean (Common.unif _) fun a => mean (Common.unif _) fun b => F (mix C a b) :=
  mean_swap (fun a b => Prod.ext rfl (Prod.ext (funext fun U => by simp only [mix]; split <;> rfl)
    (Prod.ext rfl (funext fun G => by simp only [mix]; split <;> rfl)))) F
theorem guess (v : B32) : mean (Common.unif B32) (fun b => ind (b = v)) = (2 ^ 256)⁻¹ := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 32 = 2 ^ 256 by norm_num,
    Nat.cast_pow, Nat.cast_ofNat]
theorem guess_at {ι : Type} [Fintype ι] [Fintype (ι → B32)] (i : ι) (v : B32) :
    mean (Common.unif (ι → B32)) (fun b => ind (b i = v)) = (2 ^ 256)⁻¹ :=
  (mean_unif_congr (Equiv.funSplitAt i B32) fun y => ind (y.1 = v)).trans (by simp only [mean_unif_prod, mean_const, guess])
/-- A group with an estimate that holds no party of `C` shares a piece that `C` lacks. -/
def Lacks (C : Finset (Party ρ)) : Prop := ∀ G, ρ.noise G ≠ none → G ≠ ∅ → Disjoint C G → ∃ U : PieceSet ρ, C ⊆ U.1 ∧ Disjoint U.1 G
theorem rows_groups : ∀ ρ ∈ rows, ρ.T' ≤ ρ.N ∧ ρ.groups.length ≤ ρ.N - ρ.T := by decide +kernel
theorem lacks (row : ρ ∈ rows) (h : #C ≤ ρ.T - 1) : Lacks C := fun G e ne apart => by
  obtain ⟨l, l'⟩ := rows_groups ρ row
  have : #G - 1 < ρ.groups.length := by simpa [Row.noise, ne] using e
  have pos := card_pos.2 (nonempty_iff_ne_empty.2 ne)
  obtain ⟨U, a, b, c⟩ := exists_subsuperset_card_eq (n := ρ.T - 1) (subset_compl_iff_disjoint_right.2 apart) h (by
    rw [card_compl, Fintype.card_fin]; omega)
  exact ⟨⟨U, c⟩, a, subset_compl_iff_disjoint_right.1 b⟩
/-- A hidden point holds a value only if it names a hidden string. -/
theorem hit (h : Lacks C) (a : Names ρ) {z : Ora₄ ρ} (hz : Hidden C z) :
    mean (Common.unif (Names ρ)) (fun b => ind (table oneKey d r (mix C a b) z ≠ none)) ≤ (2 ^ 256)⁻¹ := by
  have by₁ (v) : mean (Common.unif (Names ρ)) (fun b => ind (b.1 = v)) = (2 ^ 256)⁻¹ := by simp only [mean_unif_prod, mean_const, guess]
  have by₂ (U v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.1 U = v)) = (2 ^ 256)⁻¹ := by
    simp only [mean_unif_prod, mean_const, guess_at]
  have by₃ (v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.2.1 = v)) = (2 ^ 256)⁻¹ := by simp only [mean_unif_prod, mean_const, guess]
  have by₄ (G v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.2.2 G = v)) = (2 ^ 256)⁻¹ := by
    simp only [mean_unif_prod, mean_const, guess_at]
  have cond {α : Type} {P : Prop} [Decidable P] {x : α} (h : (if P then some x else none) ≠ none) : P := by_contra fun c => h (if_neg c)
  cases z with
  | stream x => exact (mean_mono _ fun b _ => ind_mono fun c => (cond c).symm).trans (by₁ x).le
  | whole x => exact (mean_mono _ fun b _ => ind_mono fun c => (cond c).2.symm).trans (by₃ x).le
  | matrix x => exact (mean_le _ fun b _ => (ind_neg fun c => c rfl).le).trans zero_le
  | piece x U => exact (mean_mono _ fun b _ => ind_mono fun c => ((cond c).2.trans (if_pos hz)).symm).trans (by₂ U x).le
  | noise x G =>
    by_cases e : G = ∅
    · exact (mean_mono _ fun b _ => ind_mono fun c => ((cond c).2.2.trans (if_pos e)).symm).trans (by₃ x).le
    · exact (mean_mono _ fun b _ => ind_mono fun c => (((cond c).2.2.trans (if_neg e)).trans (if_pos hz)).symm).trans (by₄ G x).le
  | noiseKey G l =>
    by_cases e : ρ.noise G ≠ none ∧ G ≠ ∅
    · obtain ⟨U, i, o⟩ := h G e.1 e.2 hz
      refine (mean_mono _ fun b _ => ind_mono fun c => ?_).trans (by₂ U ((l U).getD 0)).le
      simp only [(cond c).2.2.2, common, mix, if_pos o, if_pos i, Option.getD_some]
    · exact (mean_le _ fun b _ => (ind_neg fun c => e ⟨(cond c).2.1, (cond c).2.2.1⟩).le).trans zero_le
theorem anyOf_map {α β : Type} {P : α → Prop} {f : α → β} {v : β} (h : ∀ a, P a → f a = v) :
    (anyOf P).map f = if ∃ a, P a then some v else none := by
  unfold anyOf; split
  · next e => rw [Option.map_some, h _ e.choose_spec]
  · rfl
theorem common_mix {G : Finset (Party ρ)} (h : ¬ Disjoint C G) (a b : Names ρ) : common (mix C a b).2.1 G = common a.2.1 G := funext fun U => by
  simp only [common, mix]; split
  · next o => rw [if_neg fun i => h (o.mono_left i)]
  · rfl
theorem handed_mix {i : Party ρ} (h : i ∈ C) (a b : Names ρ) : handed oneKey (mix C a b).2.1 i = handed oneKey a.2.1 i := by
  rw [handed, handed, common_mix (by simpa using h)]
/-- The table after the set-up differs from the table of the reduction only at points that name a hidden string. -/
theorem near (h : Lacks C) (A : Mat) {held : Party ρ → Deal ρ} (e : ∀ i ∈ C, held i = d.heldBy i) (a : Names ρ) (z : Ora₄ ρ) :
    mean (Common.unif (Names ρ)) (fun b => ind (update (table oneKey d r (mix C a b)) (.matrix r.1) (some A) z ≠
      written oneKey C (r.1, A) held a.2.1 a.2.2.2 z)) ≤ (2 ^ 256)⁻¹ := by
  have same (s : ∀ b, update (table oneKey d r (mix C a b)) (.matrix r.1) (some A) z = written oneKey C (r.1, A) held a.2.1 a.2.2.2 z) :=
    (mean_le (Common.unif (Names ρ)) fun b _ => (ind_neg (not_not.2 (s b))).le).trans (zero_le (a := ((2 : ℝ≥0∞) ^ 256)⁻¹))
  have far (m : z ≠ .matrix r.1) (hz : Hidden C z) (s : written oneKey C (r.1, A) held a.2.1 a.2.2.2 z = none) :
      mean (Common.unif (Names ρ)) (fun b => ind (update (table oneKey d r (mix C a b)) (.matrix r.1) (some A) z ≠
        written oneKey C (r.1, A) held a.2.1 a.2.2.2 z)) ≤ (2 ^ 256)⁻¹ := by
    simpa only [update_of_ne m, s] using hit h a hz
  have none' {G : Finset (Party ρ)} (hz : Disjoint C G) : (anyOf fun i => i ∈ C ∩ G ∧ ¬ oneKey ∧ ρ.noise G ≠ none) = none :=
    dif_neg fun ⟨i, m, _⟩ => disjoint_left.1 hz (mem_inter.1 m).1 (mem_inter.1 m).2
  have some' {G : Finset (Party ρ)} (hz : ¬ Disjoint C G) : G ≠ ∅ ∧ ∃ i, i ∈ C ∩ G :=
    ⟨fun c => hz (c ▸ disjoint_empty_right _), not_disjoint_iff_nonempty_inter.1 hz⟩
  cases z with
  | stream x => exact far (by simp) trivial rfl
  | whole x => exact far (by simp) trivial rfl
  | matrix x =>
    refine same fun b => ?_
    by_cases c : x = r.1
    · subst c; simp [written]
    · rw [update_of_ne (by simpa using c)]; exact (if_neg c).symm
  | piece x U =>
    by_cases hz : C ⊆ U.1
    · refine far (by simp) hz ?_
      simp only [written, anyOf, sdiff_eq_empty_iff_subset.2 hz, notMem_empty, false_and, exists_false, dif_neg, not_false_eq_true,
        Option.map_none]
    · refine same fun b => (update_of_ne (by simp) ..).trans ?_
      obtain ⟨i, m⟩ := not_subset.1 hz
      refine .trans ?_ (anyOf_map (v := d.piece U) fun i m => by
        rw [e i (mem_sdiff.1 m.1).1, Deal.heldBy]; exact if_neg (mem_sdiff.1 m.1).2).symm
      simp only [table, mix, if_neg hz, exists_and_right, (⟨i, mem_sdiff.2 m⟩ : ∃ i, i ∈ C \ U.1), true_and]
  | noiseKey G l =>
    by_cases hz : Disjoint C G
    · exact far (by simp) hz (by simp only [written, none' hz, Option.map_none, ite_self])
    · refine same fun b => (update_of_ne (by simp) ..).trans ?_
      simp only [table, written, common_mix hz, anyOf_map (v := a.2.2.2 G) fun _ _ => rfl, exists_and_right, (some' hz).2, true_and]
      simp only [mix, if_neg hz, ← ite_and, ne_eq, (some' hz).1, not_false_eq_true, true_and, and_comm, and_assoc]
  | noise x G =>
    by_cases hz : Disjoint C G
    · exact far (by simp) hz (by simp only [written, none' hz, Option.map_none, ite_self])
    · refine same fun b => (update_of_ne (by simp) ..).trans ?_
      have v (i) (m : i ∈ C ∩ G ∧ ¬ oneKey ∧ ρ.noise G ≠ none) : (held i).estimate G - ∑ U with Disjoint U.1 G, (held i).piece U =
          d.estimate G - ∑ U with Disjoint U.1 G, d.piece U := by
        rw [e i (mem_inter.1 m.1).1, Deal.heldBy]
        exact congrArg₂ _ (if_pos (.inl (mem_inter.1 m.1).2)) (sum_congr rfl fun U o =>
          if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c (mem_inter.1 m.1).2)
      simp only [table, written, anyOf_map v, exists_and_right, (some' hz).2, true_and, if_neg (some' hz).1]
      simp only [mix, if_neg hz, ← ite_and, and_comm, and_assoc]

end Glaze.Game.Seeding
