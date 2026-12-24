import Ml87.Glaze.Groups.Proof.Seeds.Deal
import Ml87.Glaze.Groups.Proof.Key.Numbers
import Ml87.Glaze.Groups.Proof.Key.Windows
/-! # The names that the corrupt parties do not hold -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Sown
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {C : Finset (Party ρ)} {d : Deal ρ} {c : Coefs ρ} {r : Rest ρ}

theorem win_iff (k : ρ.Class) {G : Finset (Party ρ)} (ne : G.Nonempty) : Win G ↔ #G ≤ ρ.h := by
  refine ⟨fun ⟨x, e⟩ => e ▸ ((windows ρ k).1 x).trans_le (min_le_right ..), fun le => ?_⟩
  let x : Copy ρ := ⟨(G, ⟨0, Nat.succ_pos _⟩), ne, le.trans (k.sizes.2.2.2.2.1.trans (min_le_right ..)), by simp [Row.windows, le]⟩
  exact ⟨x, eq_of_subset_of_card_le (window_subset x) (((windows ρ k).1 x).trans (min_eq_left le)).ge⟩
/-- The points that belong to a name which no party of `C` holds. -/
def Hidden (C : Finset (Party ρ)) : Ora₄ ρ → Prop
  | .root G _ => Disjoint G C | .copy x _ => Disjoint x.window C | _ => True
/-- The names that `C` holds come from `a`, and the others from `b`. -/
def mix (C : Finset (Party ρ)) (a b : Names ρ) : Names ρ :=
  (b.1, fun H => if Disjoint H.1 C then b.2.1 H else a.2.1 H, b.2.2.1, fun G => if Disjoint G C then b.2.2.2 G else a.2.2.2 G)
theorem mean_mix (C : Finset (Party ρ)) (F : Names ρ → ℝ≥0∞) :
    mean (Common.unif _) F = mean (Common.unif _) fun a => mean (Common.unif _) fun b => F (mix C a b) :=
  mean_swap (fun a b => Prod.ext rfl (Prod.ext (funext fun U => by simp only [mix]; split <;> rfl)
    (Prod.ext rfl (funext fun G => by simp only [mix]; split <;> rfl)))) F
theorem guess_long (v : Dig) : mean (Common.unif Dig) (fun b => ind (b = v)) ≤ (2 ^ 256)⁻¹ := by
  rw [mean_ind_eq, unif_apply, card_Dig]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
theorem guess_long_at {ι : Type} [Fintype ι] [Fintype (ι → Dig)] (i : ι) (v : Dig) :
    mean (Common.unif (ι → Dig)) (fun b => ind (b i = v)) ≤ (2 ^ 256)⁻¹ :=
  (mean_unif_congr (Equiv.funSplitAt i Dig) fun y => ind (y.1 = v)).trans_le (by simp only [mean_unif_prod, mean_const, guess_long])
/-- The root of a window that misses `C` hashes a seed that `C` lacks. -/
def Lacks (C : Finset (Party ρ)) : Prop := ∀ G, Win G → Disjoint G C → ∃ H, Disjoint H C ∧ if #G = 1 then H = G else #H = ρ.h ∧ G ⊆ H
theorem lacks (k : ρ.Class) (h : #C < ρ.T) : Lacks C := fun G ⟨x, e⟩ apart => by
  by_cases one : #G = 1
  · exact ⟨G, apart, by rw [if_pos one]⟩
  have le : #G ≤ ρ.h := e ▸ ((windows ρ k).1 x).trans_le (min_le_right ..)
  have m := k.sizes.2.2.2.2.1.trans (min_le_right ..)
  have := k.sizes.2.1
  obtain ⟨H, a, b, c⟩ := exists_subsuperset_card_eq (n := ρ.h) (subset_compl_iff_disjoint_right.2 apart) le (by
    rw [card_compl, Fintype.card_fin]; unfold Row.m at m; omega)
  exact ⟨H, subset_compl_iff_disjoint_right.1 b, by rw [if_neg one]; exact ⟨c, a⟩⟩
/-- A hidden point holds a value only if it names a hidden string. -/
theorem hit (h : Lacks C) (a : Names ρ) {z : Ora₄ ρ} (hz : Hidden C z) :
    mean (Common.unif (Names ρ)) (fun b => ind (table d c r (mix C a b) z ≠ none)) ≤ (2 ^ 256)⁻¹ := by
  have by₁ (v) : mean (Common.unif (Names ρ)) (fun b => ind (b.1 = v)) ≤ (2 ^ 256)⁻¹ := by simp only [mean_unif_prod, mean_const, guess_long]
  have by₂ (U v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.1 U = v)) ≤ (2 ^ 256)⁻¹ := by
    simp only [mean_unif_prod, mean_const, guess_at, le_refl]
  have by₃ (i v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.2.1 i = v)) ≤ (2 ^ 256)⁻¹ := by simp only [mean_unif_prod, mean_const, guess_long_at]
  have by₄ (G v) : mean (Common.unif (Names ρ)) (fun b => ind (b.2.2.2 G = v)) ≤ (2 ^ 256)⁻¹ := by
    simp only [mean_unif_prod, mean_const, guess_long_at]
  have cond {α : Type} {P : Prop} [Decidable P] {x : α} (h : (if P then some x else none) ≠ none) : P := by_contra fun c => h (if_neg c)
  cases z with
  | stream x => exact (mean_mono _ fun b _ => ind_mono fun c => (cond c).symm).trans (by₁ x)
  | matrix x => exact (mean_le _ fun b _ => (ind_neg fun c => c rfl).le).trans zero_le
  | centre i x => exact (mean_mono _ fun b _ => ind_mono fun c => (cond c).symm).trans (by₃ i x)
  | copy x k => exact (mean_mono _ fun b _ => ind_mono fun c => ((cond c).trans (if_pos hz)).symm).trans (by₄ x.window k)
  | root G l =>
    by_cases e : Win G
    · obtain ⟨H, o, i⟩ := h G e hz
      have size : #H = 1 ∨ #H = ρ.h := by
        split at i
        exacts [.inl (i ▸ ‹_›), .inr i.1]
      refine (mean_mono _ fun b _ => ind_mono fun c => ?_).trans (by₂ ⟨H, size⟩ ((l H).getD 0))
      simp only [(cond c).2, under, entire, mix, if_pos o, if_pos i, dif_pos size, Option.getD_some]
    · exact (mean_le _ fun b _ => (ind_neg fun c => e (cond c).1).le).trans zero_le
theorem entire_mix {H : Finset (Party ρ)} (h : ¬ Disjoint H C) (a b : Names ρ) : entire (mix C a b).2.1 H = entire a.2.1 H := by
  simp only [entire, mix, if_neg h]
theorem under_mix {G : Finset (Party ρ)} (h : ¬ Disjoint G C) (a b : Names ρ) :
    under (entire (mix C a b).2.1) G = under (entire a.2.1) G := funext fun H => by
  simp only [under]
  refine ite_congr rfl (fun o => entire_mix (fun i => h ?_) a b) fun _ => rfl
  split at o
  exacts [o ▸ i, i.mono_left o.2]
theorem handed_mix {i : Party ρ} (h : i ∈ C) (a b : Names ρ) : handed (mix C a b).2.1 i = handed a.2.1 i := funext fun H => by
  simp only [handed]
  exact ite_congr rfl (fun o => entire_mix (fun e => disjoint_left.1 e (o.elim (fun o => o ▸ mem_singleton_self i) (·.2)) h) a b) fun _ => rfl
/-- The table after the set-up differs from the table of the reduction only at points that name a hidden string. -/
theorem near (k : ρ.Class) (h : Lacks C) (A : Mat) {held : Party ρ → Deal ρ} (e : ∀ i ∈ C, held i = d.heldBy i) (a : Names ρ) (z : Ora₄ ρ) :
    mean (Common.unif (Names ρ)) (fun b => ind (update (table d c r (mix C a b)) (.matrix r.1) (some A) z ≠
      written C (r.1, A) held a.2.1 a.2.2.2 z)) ≤ (2 ^ 256)⁻¹ := by
  have same (s : ∀ b, update (table d c r (mix C a b)) (.matrix r.1) (some A) z = written C (r.1, A) held a.2.1 a.2.2.2 z) :=
    (mean_le (Common.unif (Names ρ)) fun b _ => (ind_neg (not_not.2 (s b))).le).trans (zero_le (a := ((2 : ℝ≥0∞) ^ 256)⁻¹))
  have far (m : z ≠ .matrix r.1) (hz : Hidden C z) (s : written C (r.1, A) held a.2.1 a.2.2.2 z = none) :
      mean (Common.unif (Names ρ)) (fun b => ind (update (table d c r (mix C a b)) (.matrix r.1) (some A) z ≠
        written C (r.1, A) held a.2.1 a.2.2.2 z)) ≤ (2 ^ 256)⁻¹ := by
    simpa only [update_of_ne m, s] using hit h a hz
  cases z with
  | stream x => exact far (by simp) trivial rfl
  | centre i x => exact far (by simp) trivial rfl
  | matrix x =>
    refine same fun b => ?_
    by_cases c : x = r.1
    · subst c; simp [written]
    · rw [update_of_ne (by simpa using c)]; exact (if_neg c).symm
  | root G l =>
    by_cases hz : Disjoint G C
    · exact far (by simp) hz (if_neg fun c => c.1 hz)
    · refine same fun b => (update_of_ne (by simp) ..).trans ?_
      have ne : G.Nonempty := nonempty_iff_ne_empty.2 fun c => hz (c ▸ disjoint_empty_left _)
      simp only [table, written, under_mix hz, win_iff k ne, hz, not_false_eq_true, true_and]
      simp only [mix, if_neg hz]
  | copy x v =>
    by_cases hz : Disjoint x.window C
    · refine far (by simp) hz ?_
      have : (anyOf fun i => i ∈ C ∩ x.window) = none := dif_neg fun ⟨i, m⟩ => disjoint_left.1 hz (mem_inter.1 m).2 (mem_inter.1 m).1
      simp only [written, this, Option.map_none, ite_self]
    · refine same fun b => (update_of_ne (by simp) ..).trans ?_
      have v (i) (m : i ∈ C ∩ x.window) : (held i).copy x = d.copy x := by rw [e i (mem_inter.1 m).1]; exact if_pos (mem_inter.1 m).2
      obtain ⟨i, a, b⟩ := not_disjoint_iff.1 hz
      simp only [table, written, anyOf_map v, if_pos (⟨i, mem_inter.2 ⟨b, a⟩⟩ : ∃ i, i ∈ C ∩ x.window), mix, if_neg hz]

end Glaze.Game.Joined.Groups.Sown
