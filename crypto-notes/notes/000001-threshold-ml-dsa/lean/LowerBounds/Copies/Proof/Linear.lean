import LowerBounds.Copies.Statement.Forms
import LowerBounds.Copies.Proof.Sched
/-! # A linear lower bound on the count with unbounded delays

A family of `n` subsets of `g` points with `log n ≥ g h(ρ)` has mean size at least `ρ g`, so one round keeps a share `ρ` of it. We
take `ρ = p / 4000` for `p` from 1 to 1999. Each `p` gives an affine lower bound on the rounds that are left, as a function of
`log n`, and each follows from the one before. -/
noncomputable section
namespace LowerBounds.Copies
open Finset Function Real
variable {α : Type} [DecidableEq α] [Fintype α]

/-- From each family of `m` or more sets, `V` rounds of passing to the sets through a point stay above zero. -/
def Chain (α : Type) [DecidableEq α] : ℕ → ℕ → Prop
  | 0, m => 0 < m
  | V + 1, m => ∀ H : Finset (Finset α), m ≤ #H → ∃ y, Chain α V #{W ∈ H | y ∈ W}

theorem harris_chain {D Q : Finset (Finset α)} (hD : IsLowerSet (D : Set (Finset α)))
    (hQ : IsUpperSet (Q : Set (Finset α))) (hI : (Q : Set (Finset α)).Intersecting) {m V : ℕ} (hm : 2 * m ≤ #D)
    (hc : Chain α (V + 1) m) : ∃ y m', Chain α V m' ∧ 2 * m' ≤ #{W : Finset α | insert y W ∈ D \ Q} := by
  have h1 := hD.card_inter_le_finset hQ
  have h2 := hI.card_le
  rw [Fintype.card_finset] at h2
  have h3 : 2 * #(D ∩ Q) ≤ #D := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ Fintype.card α) ?_ (by positivity)
    nlinarith
  have h4 := card_sdiff_add_card_inter D Q
  obtain ⟨y, hy⟩ := hc (D \ Q) (by omega)
  refine ⟨y, _, hy, ?_⟩
  set S := {W ∈ D \ Q | y ∈ W}
  have h5 : #(S.image (erase · y)) = #S := card_image_of_injOn fun W hW W' hW' e => by
    rw [← insert_erase (mem_filter.1 hW).2, ← insert_erase (mem_filter.1 hW').2]; exact congrArg _ e
  have h6 : Disjoint S (S.image (erase · y)) := disjoint_left.2 fun W hW hW' => by
    obtain ⟨W', -, rfl⟩ := mem_image.1 hW'
    exact notMem_erase y W' (mem_filter.1 hW).2
  refine le_trans (by rw [card_union_of_disjoint h6]; omega) (card_le_card (s := S ∪ S.image (erase · y)) ?_)
  intro W hW
  simp only [mem_filter, mem_univ, true_and]
  rcases mem_union.1 hW with h | h
  · rw [insert_eq_of_mem (mem_filter.1 h).2]; exact (mem_filter.1 h).1
  · obtain ⟨W', hW', rfl⟩ := mem_image.1 h
    rw [insert_erase (mem_filter.1 hW').2]; exact (mem_filter.1 hW').1

theorem blocks_of_chain {N f V : ℕ} (hf : f < N) {C : Finset (Fin N)} (hC : #C = f)
    (hV : Chain {x : Fin N // x ∉ C} V (2 ^ (N - f - 1))) (rule : Rule (Fin N)) (hr : ∀ h, Tied f 1 (rule h)) :
    ∃ R, Live (f + 1) R ∧ Blocks rule R V := by
  classical
  let α := {x : Fin N // x ∉ C}
  have hα : Fintype.card α = N - f := by simp [α, hC]
  let cut : Finset (Fin N) → Finset α := fun U => U.subtype _
  have mem : ∀ U (x : α), x ∈ cut U ↔ x.1 ∈ U := fun U x => mem_subtype
  obtain ⟨R, hL, -, hB⟩ := play (T := f + 1) (by simpa) rule
    (fun V D => ∃ (F : Finset (Finset α)) (m : ℕ), IsLowerSet (F : Set (Finset α)) ∧ 2 * m ≤ #F ∧
      Chain α V m ∧ ∀ U, cut U ∈ F → U ∈ D)
    (fun D ⟨F, m, h1, h2, (h3 : 0 < m), h4⟩ => by
      obtain ⟨W, hW⟩ : F.Nonempty := card_pos.1 (by omega)
      exact h4 _ (h1 (show cut ∅ ≤ W from fun x hx => by simpa using (mem _ _).1 hx) hW))
    (fun V D h ⟨F, m, h1, h2, h3, h4⟩ => by
      let Q : Finset (Finset α) := {W | ∃ E ∈ rule h, cut E ⊆ W}
      have hU : IsUpperSet (Q : Set (Finset α)) := fun W W' hW hq => by
        simp only [Q, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
        obtain ⟨E, hE, hs⟩ := hq
        exact ⟨E, hE, hs.trans hW⟩
      have hI : (Q : Set (Finset α)).Intersecting := fun W hW W' hW' hd => by
        simp only [Q, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hW hW'
        obtain ⟨E, hE, hs⟩ := hW
        obtain ⟨E', hE', hs'⟩ := hW'
        refine (hr h).two hE hE' hC.le fun x hx => by_contra fun hc => ?_
        exact disjoint_left.1 hd (hs ((mem _ ⟨x, hc⟩).2 (mem_inter.1 hx).1)) (hs' ((mem _ _).2 (mem_inter.1 hx).2))
      obtain ⟨y, m', hm', hy⟩ := harris_chain h1 hU hI h2 h3
      have hcut : ∀ U, cut (insert y.1 C ∪ U) = insert y (cut U) := fun U => by
        ext x
        have := x.2
        rw [mem_insert, mem, mem, mem_union, mem_insert, Subtype.ext_iff]
        tauto
      refine ⟨insert y.1 C, by rw [card_insert_of_notMem y.2, hC], _, _, fun W W' hW hq => ?_, hy, hm',
        fun U hU' => ?_⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_sdiff] at hq ⊢
        exact ⟨h1 (insert_subset_insert y hW) hq.1, fun h => hq.2 (hU (insert_subset_insert y hW) h)⟩
      · simp only [mem_filter, mem_univ, true_and, mem_sdiff, ← hcut] at hU'
        exact ⟨h4 _ hU'.1, fun E hE hs => hU'.2 (mem_filter.2 ⟨mem_univ _, E, hE, subtype_mono hs⟩)⟩)
    V Set.univ [] ⟨univ, _, fun _ _ _ _ => mem_univ _, by
      rw [card_univ, Fintype.card_finset, hα, ← pow_succ']; exact (congrArg _ (by omega)).le, hV, fun _ _ => trivial⟩
  exact ⟨R, hL, hB⟩

/-- A large family has a point in a share `ρ` of its sets. -/
theorem heavy_of_log [Nonempty α] (H : Finset (Finset α)) {t ρ : ℝ} (ht : 0 < t) (ht1 : t < 1) (hH : 0 < #H)
    (h : Fintype.card α * (log (1 + t) - ρ * log t) ≤ log #H) : ∃ y, ρ * #H ≤ #{W ∈ H | y ∈ W} := by
  obtain ⟨y, -, hy⟩ := exists_max_image univ (fun y => #{W ∈ H | y ∈ W}) univ_nonempty
  refine ⟨y, ?_⟩
  set g := Fintype.card α
  have hg : (0 : ℝ) < g := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ W ∈ H, #W = ∑ x, #{W ∈ H | x ∈ W} := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun W _ => by simp
  have h2 : (∑ W ∈ H, (#W : ℝ)) ≤ g * #{W ∈ H | y ∈ W} := by
    have : ∑ x, #{W ∈ H | x ∈ W} ≤ g * #{W ∈ H | y ∈ W} := by simpa using sum_le_card_nsmul univ _ _ hy
    exact_mod_cast h1.trans_le this
  have h3 : ∑ W ∈ H, t ^ #W ≤ (1 + t) ^ g := by
    have := prod_one_add (f := fun _ : α => t) univ
    simp only [prod_const, card_univ] at this
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ => by positivity
  have hn : (0 : ℝ) < #H := by exact_mod_cast hH
  have h4 : (1 + t) ^ g ≤ #H * exp (ρ * g * log t) := by
    rw [← exp_log hn, ← exp_add, ← exp_log (show 0 < (1 + t) ^ g by positivity), log_pow, exp_le_exp]
    linarith
  have h5 : ∑ W ∈ H, exp (ρ * g * log t) * ((#W - ρ * g) * log t + 1) ≤ ∑ W ∈ H, t ^ #W := by
    refine sum_le_sum fun W _ => (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add, ← exp_log (show 0 < t ^ #W by positivity), log_pow]; congr 1; ring
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib] at h5
  simp only [sum_const, nsmul_eq_mul, mul_one] at h5
  have h6 := le_of_mul_le_mul_left ((h5.trans (h3.trans h4)).trans_eq (mul_comm _ _)) (exp_pos _)
  have h7 := log_neg ht ht1
  have h8 : #H * (ρ * g) ≤ ∑ W ∈ H, (#W : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left (a := (g : ℝ)) (by nlinarith) hg

/-- From `n ≥ exp s` sets, any `V < φ s + 1` rounds can be played. -/
def Lasts (α : Type) [DecidableEq α] (φ : ℝ → ℝ) : Prop :=
  ∀ (V n : ℕ) (s : ℝ), exp s ≤ n → V < φ s + 1 → Chain α V n

theorem Lasts.stage [Nonempty α] {φ : ℝ → ℝ} (hφ : Lasts α φ) {t ρ h l b : ℝ} (ht : 0 < t) (ht1 : t < 1) (hl : 0 < l)
    (hh : log (1 + t) - ρ * log t ≤ h) (hρ : exp (-l) ≤ ρ)
    (below : ∀ s < Fintype.card α * h, b + (s - Fintype.card α * h) / l ≤ φ s) :
    Lasts α fun s => b + (s - Fintype.card α * h) / l := by
  intro V
  induction V with
  | zero => intro n s hs _; exact_mod_cast (exp_pos s).trans_le hs
  | succ V ih =>
    intro n s hs hV
    by_cases hlow : s < Fintype.card α * h
    · exact hφ _ n s hs (hV.trans_le (by linarith [below s hlow]))
    intro H hH
    have h1 : exp s ≤ #H := hs.trans (by exact_mod_cast hH)
    have h2 : (0 : ℝ) < #H := (exp_pos s).trans_le h1
    obtain ⟨y, hy⟩ := heavy_of_log H (ρ := ρ) ht ht1 (by exact_mod_cast h2)
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ((not_lt.1 hlow).trans ((le_log_iff_exp_le h2).2 h1)))
    refine ⟨y, ih _ (s - l) (le_trans ?_ hy) ?_⟩
    · rw [sub_eq_neg_add, exp_add]; exact mul_le_mul hρ h1 (exp_pos _).le ((exp_pos _).le.trans hρ)
    · have : (s - l - Fintype.card α * h) / l = (s - Fintype.card α * h) / l - 1 := by field_simp; ring
      push_cast at hV
      simp only [this]; linarith
end LowerBounds.Copies
