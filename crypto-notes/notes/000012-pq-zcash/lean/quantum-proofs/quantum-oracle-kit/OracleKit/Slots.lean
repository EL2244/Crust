import OracleKit.Blocks
/-! The proof of (W): one slot, then pinching. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Dg ι : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]
  {A : Finset X} (χ : X → AddChar Y ℂ) {p : ℝ}

/-- The entries of a block that change the value of cell i inside L. -/
theorem block_off {i : X} (hi : i ∈ A) {L : Y → Prop} (t : Thin L p) :
    Lk (fun Γ => In L (Γ i)) (sch (fun Γ Γ' => Γ i ≠ Γ' i) (block A χ)) (fun Γ => In L (Γ i)) (3 * p) := by
  have p0 := t.nonneg
  have := lk_tens (u := fun z => if z = i then sch (· ≠ ·) (cellU (χ i)) else if z ∈ A then cellU (χ z) else 1)
    (P := fun z => if z = i then In L else fun _ => True) (Q := fun z => if z = i then In L else fun _ => True)
    (c := fun z => if z = i then 3 * p else 1) (fun z => by split_ifs <;> positivity) fun z => by
      by_cases e : z = i
      · simpa [e] using cellU_off (χ i) t
      · simp only [if_neg e]; split_ifs with a
        exacts [(good_cellU _).con.lk, by convert (con_one (B := Option Y)).lk]
  rw [prod_ite_eq', if_pos (mem_univ _)] at this
  refine lk_congr (fun Γ Γ' _ _ => ?_) (this.mono (fun Γ _ _ _ a z => by by_cases e : z = i <;> simp [e, a]) fun Γ a z => by
    by_cases e : z = i <;> simp [e, a])
  by_cases k : Γ i = Γ' i
  · rw [sch, if_neg (not_not.2 k), tens, prod_eq_zero (mem_univ i) (by simp [sch, k])]
  · rw [sch, if_pos k, block, bat, tens, tens]
    refine prod_congr rfl fun z _ => ?_
    by_cases e : z = i
    · simp [e, hi, sch, k]
    · simp only [if_neg e]; convert rfl

namespace Slots
variable (s : Slots X Y Dg ι)
/-- The pattern of slot b. -/
def pat (b : ι) (Γ : DB X Y) (x : X) : Option Y := if s.Fills Γ b x then Γ x else none
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem pat_eq {b : ι} {Γ Γ' : DB X Y} : s.pat b Γ = s.pat b Γ' ↔
    (∀ x, s.Fills Γ b x ↔ s.Fills Γ' b x) ∧ ∀ x, s.Fills Γ b x → Γ x = Γ' x := by
  have ne : ∀ {Γ x}, s.Fills Γ b x → Γ x ≠ none := fun ⟨_, _, e, _⟩ => by simp [e]
  refine ⟨fun h => ?_, fun ⟨h, k⟩ => funext fun x => ?_⟩
  · have h' : ∀ x, (s.Fills Γ b x ↔ s.Fills Γ' b x) ∧ (s.Fills Γ b x → Γ x = Γ' x) := fun x => by
      have := congrFun h x
      unfold pat at this
      split_ifs at this with a a' a'
      exacts [⟨iff_of_true a a', fun _ => this⟩, absurd this (ne a), absurd this.symm (ne a'), ⟨iff_of_false a a', fun k => absurd k a⟩]
    exact ⟨fun x => (h' x).1, fun x => (h' x).2⟩
  · unfold pat
    by_cases a : s.Fills Γ b x
    · rw [if_pos a, if_pos ((h x).1 a), k x a]
    · rw [if_neg a, if_neg (mt (h x).2 a)]

theorem one_slot (flat : Flat s.dig p) (p0 : 0 ≤ p) (b : ι) (sub : s.El b ⊆ A) :
    Lk s.Q (sch (fun Γ Γ' => s.pat b Γ ≠ s.pat b Γ') (block A χ)) s.Q
      (√(12 * #(s.El b) * p) + if (s.El b).Nonempty then 3 * p else 0) := by
  let r : DB X Y → DB X Y → Prop := fun Γ Γ' => ∃ i, s.Fills Γ b i ∧ s.Fills Γ' b i ∧ Γ i ≠ Γ' i
  have t := flat (s.v b)
  have c : ∀ x ∈ A, Con (cellU (χ x)) := fun x _ => (good_cellU _).con
  refine lk_congr (U := sch (fun Γ Γ' => s.pat b Γ ≠ s.pat b Γ' ∧ ¬ r Γ Γ') (block A χ)
    + sch (fun Γ Γ' => s.Q Γ ∧ s.Q Γ' ∧ r Γ Γ') (block A χ)) (fun Γ Γ' q q' => ?_) (lk_add ?_ ?_)
  · by_cases k : r Γ Γ'
    · have : s.pat b Γ ≠ s.pat b Γ' := fun e => by
        obtain ⟨i, a, -, n⟩ := k
        exact n ((s.pat_eq.1 e).2 i a)
      simp [sch, k, this, q, q']
    · simp [sch, k]
  · have := lk_cols (P := s.Q) (T := sch (fun Γ Γ' => s.pat b Γ ≠ s.pat b Γ' ∧ ¬ r Γ Γ') (block A χ)) (Q := s.Q)
      (insertNone (s.El b)) (Qi := fun o Γ => o.elim (∀ x, ¬ s.Fills Γ b x) (s.Fills Γ b))
      (a := fun o => o.elim (∑ _x ∈ s.El b, 6 * p) fun _ => 6 * p) (by rintro (_ | _) <;> simp <;> positivity)
      (fun Γ _ => ?_) (fun Γ q => ?_) ?_
    · rw [sum_insertNone] at this
      simp only [Option.elim, sum_const, nsmul_eq_mul] at this
      exact this.le (le_of_eq (by congr 1; ring))
    · by_cases k : ∃ x, s.Fills Γ b x
      · obtain ⟨x, k⟩ := k
        exact ⟨some x, by simpa using k.1, k⟩
      · exact ⟨none, by simp, not_exists.1 k⟩
    · rintro (_ | i) - (_ | j) - a a'
      exacts [rfl, absurd a' (a j), absurd a (a' i), congrArg some (q b i j a a')]
    rintro (_ | i) hi
    · refine lk_sch (P' := fun Γ => ∃ x, s.Fills Γ b x) (fun Γ Γ' _ a _ => ⟨fun k => by_contra fun n => k.1 (s.pat_eq.2
        ⟨fun x => iff_of_false (fun f => n ⟨x, f⟩) (a.2 x), fun x f => absurd ⟨x, f⟩ n⟩),
        fun ⟨x, f⟩ => ⟨fun e => a.2 x (((s.pat_eq.1 e).1 x).1 f), fun ⟨i, _, f, _⟩ => a.2 i f⟩⟩) ?_
      exact Lk.union (s.El b) (Pi := fun x Γ => In (s.dig · = s.v b) (Γ x)) (fun _ _ => by positivity)
        (fun _ _ _ _ ⟨_, x, f⟩ => ⟨x, f.1, f.2⟩) fun x hx =>
          (one_cell χ (sub hx) t).mono (fun _ _ _ _ a => a) fun Γ a k => a.2 x ⟨hx, k⟩
    · have hi : i ∈ s.El b := by simpa using hi
      refine lk_sch (P' := fun Γ => ¬ s.Fills Γ b i) (fun Γ Γ' q a _ => ⟨fun k f => k.1 (s.pat_eq.2 ?_),
        fun n => ⟨fun e => n (((s.pat_eq.1 e).1 i).2 a.2), fun ⟨j, f, f', _⟩ => n (a.1 b j i f' a.2 ▸ f)⟩⟩) ?_
      · exact ⟨fun x => ⟨fun g => q b i x f g ▸ a.2, fun g => a.1 b i x a.2 g ▸ f⟩,
          fun x g => q b i x f g ▸ by_contra fun n => k.2 ⟨i, f, a.2, n⟩⟩
      · exact (lk_bat_one c (sub hi) (Real.sqrt_nonneg _) ((good_cellU _).leave _ p t)).mono
          (fun _ _ _ _ a k => a.2 ⟨hi, k⟩) fun _ a => a.2.2
  · split_ifs with ne
    swap
    · exact lk_zero fun _ _ z _ _ => by
        obtain ⟨i, f, -⟩ := (sch_ne z).1.2.2
        exact ne ⟨i, f.1⟩
    refine Lk.blocks (fun Γ x => s.Fills Γ b x) (fun Γ Γ' z => ?_) (by positivity) fun k => ?_
    · obtain ⟨q, q', i, f, f', -⟩ := (sch_ne z).1
      exact funext fun x => propext ⟨fun g => q b i x f g ▸ f', fun g => q' b i x f' g ▸ f⟩
    by_cases z : ∃ i ∈ s.El b, k i
    swap
    · refine (lk_zero fun _ _ n a _ => ?_).le (by positivity)
      obtain ⟨i, -, f, -⟩ := (sch_ne n).1.2.2
      exact z ⟨i, f.1, congrFun a.2 i ▸ f⟩
    obtain ⟨i, hi, z⟩ := z
    refine lk_congr (U := sch (fun Γ _ => s.Fills Γ b i) (sch (fun Γ Γ' => Γ i ≠ Γ' i) (block A χ))) (fun Γ Γ' q a => ?_)
      (lk_sch (P' := fun Γ => s.Fills Γ b i) (fun _ _ _ _ _ => Iff.rfl) ((block_off χ (sub hi) t).mono
        (fun _ _ _ _ a => a.2.2) fun Γ a => ((congrFun a.2 i).symm ▸ z : s.Fills Γ b i).2))
    have f' : s.Fills Γ' b i := (congrFun a.2 i).symm ▸ z
    have : (s.Q Γ ∧ s.Q Γ' ∧ r Γ Γ') ↔ s.Fills Γ b i ∧ Γ i ≠ Γ' i :=
      ⟨fun ⟨_, _, j, f, g, n⟩ => a.1 b j i g f' ▸ ⟨f, n⟩, fun ⟨f, n⟩ => ⟨q, a.1, i, f, f', n⟩⟩
    simp only [sch, this, ite_and]
    convert rfl

theorem slots_sum {T : Matrix (DB X Y) (DB X Y) ℂ} {c : ι → ℝ} (c0 : ∀ b, 0 ≤ c b)
    (h : ∀ b, Lk s.Q (sch (fun Γ Γ' => s.pat b Γ ≠ s.pat b Γ') T) s.Q (c b)) (I : Finset ι) :
    Lk s.Q (sch (fun Γ Γ' => ∃ b ∈ I, s.pat b Γ ≠ s.pat b Γ') T) s.Q (∑ b ∈ I, c b) := by
  induction I using Finset.induction_on with
  | empty => exact lk_zero fun _ _ z _ _ => by simpa using (sch_ne z).1
  | insert b I hb ih =>
    rw [sum_insert hb]
    refine lk_congr (fun Γ Γ' _ _ => ?_) (lk_add (h b) (lk_pinch (s.pat b) (sum_nonneg fun b _ => c0 b) ih))
    by_cases k : s.pat b Γ = s.pat b Γ' <;> simp [sch, k]
end Slots

theorem slot_const {k : ℕ} (p0 : 0 ≤ p) (small : p ≤ 1 / 2 ^ 11) (k1 : 1 ≤ k) : √(12 * k * p) + 3 * p ≤ √(13 * k * p) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have n : 0 ≤ 12 * k * p := by positivity
  have s0 := Real.sqrt_nonneg (12 * k * p)
  have s2 := Real.sq_sqrt n
  have s : 150 * p ≤ √(12 * k * p) := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left small p0])
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_le_mul_of_nonneg_left s s0, mul_le_mul_of_nonneg_left s p0]

end OracleKit
