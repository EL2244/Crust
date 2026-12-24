import Rime.Mldsa87.Proof.ToolPairCall
noncomputable section
namespace Quantum.Deep.Pairs
open Classical Finset Function Matrix Quantum.Deep.Count Quantum.Deep.Looks Quantum.Deep.Looks.Clashing
namespace Counting
variable {C Y T : Type} [Fintype C] [Fintype Y] [Nonempty Y] {mk : C → Y → T} {ok : C → C → Prop} {K : DB C Y → Prop}

theorem enter_block {γ : ℝ} (hγ : 0 ≤ γ) (hm : Spread mk γ)
    (hK : ∀ D, K D ↔ ∃ c c' u u', ok c c' ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ mk c u = mk c' u')
    (S : Finset C) {k s : ℕ} (hS : #S ≤ k) (w : DB C Y → ℂ) (out : ∀ D, K D → w D = 0)
    (few : ∀ D, w D ≠ 0 → #{c | D c ≠ none} ≤ s) :
    heft K (fun D => ∑ x ∈ S, part w D x) ≤ 2 * k * s * γ * heft (fun _ => True) w := by
  let G (x : C) (D : DB C Y) : ℝ := if K D then (Fintype.card Y : ℝ)⁻¹ * ‖w (update D x none)‖ ^ 2 else 0
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have one (D : DB C Y) : ‖cut K (fun D => ∑ x ∈ S, part w D x) D‖ ^ 2 ≤ 2 * ∑ x ∈ S, if D x = none then 0 else G x D := by
    rw [cut_sq]
    split_ifs with h
    · obtain ⟨c, c', u, u', p, ne, e, e', mm⟩ := (hK D).1 h
      have keep {x : C} (n : x ≠ c) (n' : x ≠ c') (o : Option Y) : w (update D x o) = 0 :=
        out _ ((hK _).2 ⟨c, c', u, u', p, ne, by rwa [update_of_ne n.symm], by rwa [update_of_ne n'.symm], mm⟩)
      refine (norm_sum_sq {c, c'} S _ (fun x _ g => by_contra fun n => g ?_) card_le_two).trans (le_of_eq ?_)
      · simp only [mem_insert, mem_singleton, not_or] at n
        simp [part, keep n.1 n.2]
      · refine congrArg _ (sum_congr rfl fun x _ => ?_)
        unfold part
        split_ifs with z
        · have n : x ≠ c := by rintro rfl; simp [z] at e
          have n' : x ≠ c' := by rintro rfl; simp [z] at e'
          simp [keep n n']
        · simp only [G, if_pos h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq]
    · exact mul_nonneg zero_le_two (sum_nonneg fun x _ => by simp [G, h])
  have two (x : C) : ∑ D, (if D x = none then 0 else G x D) ≤ s * γ * ∑ D, ‖w D‖ ^ 2 := by
    rw [sum_filled, mul_sum]
    refine sum_le_sum fun D _ => ?_
    split_ifs with h
    · have e0 : update D x none = D := by rw [← h, update_eq_self]
      simp only [G, update_idem, e0]
      by_cases g : w D = 0
      · simp [g]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have held : ({y | K (update D x (some y))} : Finset Y) ⊆
          ({y | ∃ c ∈ ({c | c ≠ x ∧ D c ≠ none} : Finset C), mk x y = mk c ((D c).getD (Classical.arbitrary Y))} : Finset Y) := by
        intro y hy
        obtain ⟨c, c', u, u', p, ne, e, e', mm⟩ := (hK _).1 (mem_filter.1 hy).2
        have side {a b : C} {v v' : Y} (ha : a = x) (hb : b ≠ x) (eb : update D x (some y) b = some v')
            (ea : update D x (some y) a = some v) (m' : mk a v = mk b v') :
            y ∈ ({y | ∃ c ∈ ({c | c ≠ x ∧ D c ≠ none} : Finset C), mk x y = mk c ((D c).getD (Classical.arbitrary Y))} :
              Finset Y) := by
          subst ha
          rw [update_self] at ea; cases ea
          rw [update_of_ne hb] at eb
          exact mem_filter.2 ⟨mem_univ _, b, mem_filter.2 ⟨mem_univ _, hb, by simp [eb]⟩, by simp [eb, m']⟩
        by_cases a : c = x
        · exact side a (fun b => ne (a.trans b.symm)) e' e mm
        by_cases a' : c' = x
        · exact side a' a e e' mm.symm
        rw [update_of_ne a] at e; rw [update_of_ne a'] at e'
        exact absurd (out D ((hK D).2 ⟨c, c', u, u', p, ne, e, e', mm⟩)) g
      have cnt := (Nat.cast_le.2 (card_le_card held)).trans (count_marks hm _ (fun c hc => (mem_filter.1 hc).2.1) _)
      have fw : (#({c | c ≠ x ∧ D c ≠ none} : Finset C) : ℝ) ≤ s :=
        Nat.cast_le.2 ((card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.2⟩).trans (few D g))
      have : (#({y | K (update D x (some y))} : Finset Y) : ℝ) * (Fintype.card Y : ℝ)⁻¹ ≤ s * γ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hM]
        exact cnt.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fw hγ) hM.le)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · positivity
  rw [heft_true]
  calc _ ≤ ∑ D, 2 * ∑ x ∈ S, if D x = none then 0 else G x D := sum_le_sum fun D _ => one D
    _ = 2 * ∑ x ∈ S, ∑ D, if D x = none then 0 else G x D := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * (k * (s * γ * ∑ D, ‖w D‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => two x).trans ?_) zero_le_two
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
    _ = _ := by ring
end Counting
open Quantum.Deep.Pairs.Counting in
theorem enters : Enters := by
  intro B C Y U A T _ _ _ _ _ _ mk γ S L k m s v hγ hm hS hs hv K hK
  obtain ⟨ok, hK⟩ : ∃ ok : C → C → Prop,
      ∀ D, K D ↔ ∃ c c' u u', ok c c' ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ mk c u = mk c' u' := by
    rcases hK with rfl | rfl | rfl
    · exact ⟨fun _ _ => True, fun D => by simp [Met]⟩
    · exact ⟨fun c _ => c ∉ L, fun _ => Iff.rfl⟩
    · exact ⟨fun c c' => c ∉ L ∧ c' ∉ L, fun _ => by simp only [Both, and_assoc]⟩
  refine (pow_le_pow_iff_left₀ (Rot.len_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Rot.len_nonneg _)) two_ne_zero).1 ?_
  refine (size_sq K _).trans_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), len_sq_eq, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun Γ _ => ?_
  simp only [genR_apply]
  refine (enter_block hγ hm hK (S b) (hS b) _ (fun D h => if_neg (not_not.2 h)) (s := s) fun D h => ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have f : #{c | c ∉ S b ∧ c ∉ L ∧ D c ≠ none} ≤ m := hv (b, D, Γ) fun e => h (by simp [e])
    have : ({c | D c ≠ none} : Finset C) ⊆ ({c | c ∉ S b ∧ c ∉ L ∧ D c ≠ none} : Finset C) ∪ S b ∪ L := fun c hc => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at hc ⊢; tauto
    have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := hS b
    omega
  · rw [heft_true, heft_true]
    exact sum_le_sum fun D _ => by split <;> simp
end Quantum.Deep.Pairs
