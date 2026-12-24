import Adaptive.Tables.Proof.PhaseBlind
/-! # Theorem K2: the telescope, and both parts -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases Box Function
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells)

theorem later_insert (γ : C.Γ) : insert γ (C.later (C.rank γ + 1)) = C.later (C.rank γ) := by
  ext γ'
  refine ⟨fun u => u.elim (fun u => u ▸ le_refl (C.rank γ)) Nat.le_of_succ_le, fun u => ?_⟩
  exact (Nat.eq_or_lt_of_le u).imp (fun w => (Fintype.equivFin C.Γ).injective (Fin.ext w.symm)) id
theorem later_sum (f : Set C.Γ → ℝ) : ∑ γ, (f (C.later (C.rank γ)) - f (C.later (C.rank γ + 1))) = f Set.univ - f ∅ := by
  rw [← (Fintype.equivFin C.Γ).symm.sum_comp]
  simp only [Cells.rank, Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range fun j => f (C.later j) - f (C.later (j + 1)), Finset.sum_range_sub' fun j => f (C.later j)]
  congr 2
  · exact Set.eq_univ_of_forall fun _ => Nat.zero_le _
  · exact Set.eq_empty_of_forall_notMem fun γ u => (Fintype.equivFin C.Γ γ).2.not_ge u
theorem off_insert (γ : C.Γ) (P : ℕ) (V : Set C.Γ) (E : Env G RG) (A : M.Player RG α) :
    offReading C γ P (insert γ V) E A = offReading C γ P V E A := by
  have one (m) : C.onIn P (insert γ V) m \ {γ} = C.onIn P V m \ {γ} := by
    by_cases hm : m = P
    · simp [hm, on_eq]
    · rw [on_ne C _ V hm]
  have e (m) (b : Bool) : (if b then ∅ else C.onIn P (insert γ V) m) \ {γ} = (if b then ∅ else C.onIn P V m) \ {γ} := by
    cases b; exacts [one m, rfl]
  unfold offReading hosts0 halt0
  simp only [e, one]

variable [Fintype K] [Nonempty K] {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d h : ℕ}
  (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
omit [Fintype K] [Nonempty K] in
theorem reading_ne_top (P V qt) : reading C E A P V qt ≠ ⊤ := sum_ne_top _ fun _ => ite_le (term_le _ _ _ _ _ _ _)
variable {b : ℕ} (hb : M.Few b)
include hA hE hb
/-- The game that gives up at the cell lies within the advantage and the search term of the run with the cell off. -/
theorem lead_near (γ : C.Γ) (P : ℕ) (V : Set C.Γ) : |(reading C E A P V (quits C γ)).toReal - C.lead E A P V γ - (offReading C γ P V E A).toReal| ≤
    (min (Fintype.card (C.In γ)) b : ℕ) * (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2 := by
  have t := phaser_eq C hA hE P V γ true
  have f := phaser_eq C hA hE P V γ false
  obtain ⟨n₁, n₂⟩ := uniform_near C γ P V hA hE hb
  simp only [if_true, show ∀ z, withKeys C (start z) γ (fun i => (start z).key i) = start z from fun z => by
    simp only [withKeys, patch_self], psum_const] at t
  simp only [Bool.false_eq_true, if_false] at f
  rw [← f] at n₁ n₂
  have ot : offReading C γ P V E A ≠ ⊤ := sum_ne_top _ fun _ => ite_le (term_le _ _ _ _ _ _ _)
  have nn (b) : 0 ≤ M.many (C.In γ) E (fun i => (· = true) <$> aside (fun _ => unif M.Y) ((C.phaser A P V γ).shadow i)) b :=
    ENNReal.toReal_nonneg
  have r0 : (0 : ℝ) ≤ (min (Fintype.card (C.In γ)) b : ℕ) := by positivity
  rw [← ENNReal.ofReal_toReal ot, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at n₁
  rw [← ENNReal.ofReal_toReal ot, ← ENNReal.ofReal_add (nn _) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (nn _) (by positivity))] at n₂
  rw [mul_left_comm (h : ℝ), mul_left_comm (d * q : ℝ), Real.sqrt_mul r0, Real.sqrt_mul r0, mul_left_comm 2, ← mul_add, mul_pow,
    Real.sq_sqrt r0] at n₁ n₂
  rw [show reading C E A P V (quits C γ) = _ from t.symm, ENNReal.toReal_ofReal (nn _), Cells.lead, abs_le]
  constructor <;> linarith
/-- The telescope. -/
theorem reading_le {F : ℕ} {B : ℝ} (hB : C.Phased E A F B) : (reading C E A F Set.univ fun _ => False).toReal ≤ (2 * F + 1) *
    (B + C.targets b * (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2) := by
  set η := (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2
  let m (P V qt) := (reading C E A P V qt).toReal
  have step (P γ) : m P (C.later (C.rank γ)) (fun _ => False) - m P (C.later (C.rank γ + 1)) (fun _ => False) =
      m P (C.later (C.rank γ)) (quits C γ) - m P (C.later (C.rank γ + 1)) (quits C γ) := by
    have := congrArg ENNReal.toReal (reading_swap C hA hE γ (C.later (C.rank γ + 1)) P)
    rw [later_insert, ENNReal.toReal_add (reading_ne_top C _ _ _) (reading_ne_top C _ _ _),
      ENNReal.toReal_add (reading_ne_top C _ _ _) (reading_ne_top C _ _ _)] at this
    simp only [m]; linarith
  have up (P γ) := (abs_le.1 (lead_near C hA hE hb γ P (C.later (C.rank γ)))).2
  have off (P γ) := later_insert C γ ▸ off_insert C γ P (C.later (C.rank γ + 1)) E A
  let r (γ : C.Γ) : ℝ := (min (Fintype.card (C.In γ)) b : ℕ)
  have cells : ∑ γ, r γ * η = C.targets b * η := by rw [← Finset.sum_mul, Cells.targets, Nat.cast_sum]
  induction F with
  | zero =>
    have : m 0 Set.univ (fun _ => False) - m 0 ∅ (fun _ => False) ≤ ∑ γ, (C.lead E A 0 (C.later (C.rank γ)) γ + r γ * η) := by
      rw [← later_sum C fun V => m 0 V fun _ => False]
      refine Finset.sum_le_sum fun γ _ => ?_
      have ex := off_exact C γ 0 (C.later (C.rank γ + 1)) hA hE fun k u => by
        unfold Cells.onIn at u; split_ifs at u; exacts [by omega, Nat.not_succ_le_self _ u, u]
      have := up 0 γ
      rw [step, off] at *
      simp only [m, r, ex]; linarith
    rw [Finset.sum_add_distrib, cells] at this
    simp only [m, reading_zero C hA hE, ENNReal.toReal_zero] at this
    push_cast; linarith [(hB 0 le_rfl).1]
  | succ F ih =>
    have : m (F + 1) Set.univ (fun _ => False) - m (F + 1) ∅ (fun _ => False) ≤ ∑ γ, (C.lead E A (F + 1) (C.later (C.rank γ)) γ -
        C.lead E A (F + 1) (C.later (C.rank γ + 1)) γ + (r γ * η + r γ * η)) := by
      rw [← later_sum C fun V => m (F + 1) V fun _ => False]
      refine Finset.sum_le_sum fun γ _ => ?_
      have := up (F + 1) γ
      have lo := (abs_le.1 (lead_near C hA hE hb γ (F + 1) (C.later (C.rank γ + 1)))).1
      rw [step, off] at *
      simp only [m, r]; linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, cells] at this
    simp only [m, ← reading_next C hA hE] at this
    obtain ⟨b₁, b₂⟩ := hB (F + 1) le_rfl
    push_cast; linarith [ih fun P u => hB P (Nat.le_succ_of_le u), b₂ F.succ_pos]
/-- With no test, the two games lie within y in roots and in chances. -/
theorem points_near {F : ℕ} {B : ℝ} (hc : Cuts A F) (hB : C.Phased E A F B) {V : Verdict α → Prop} (hV : ¬ V (.found true)) :
    let y := 2 * √((2 * F + 1) * (B + C.targets b * (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2))
    let p := gout (fun s => symbols (C.whole s)) C.covered E A 1 V; let p' := gout (fun s => (C.whole s).entry) C.covered E A 1 V
    |√p - √p'| ≤ y ∧ |p - p'| ≤ y := by
  intro y p p'
  have all : ‖Weak.point (game (fun s => symbols (C.whole s)) α) E () A C.covered (fun _ _ => False) 1 V -
      Weak.point (game (fun s => (C.whole s).entry) α) E () A C.covered (fun _ _ => False) 1 V‖ ≤ y :=
    (bit _ _ _ _ _ _ _ _ (game (fun s => symbols (C.whole s)) α) E () A (queried a) strings a 1 q d h (fits_pt hA hE _)
      (plain (fun s => (C.whole s).entry) RG) C.covered V (plain_pointwise _) (fun s c u => (whole_agrees C s c u).symm) hV).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (((ENNReal.ofReal_le_iff_le_toReal (reading_ne_top C _ _ _)).1
        (dual_le C hA hE hc)).trans (reading_le C hA hE hb hB))) zero_le_two)
  refine ⟨(Complex.abs_re_le_norm _).trans all, le_trans (le_of_eq ?_) ((Weak.unit_gap
    (Weak.unit_point (fits_pt hA hE _) C.covered (fun _ _ => False) (fun _ _ h => h.elim) hV)
    (Weak.unit_point (fits_pt hA hE _) C.covered (fun _ _ => False) (fun _ _ h => h.elim) hV)).trans all)⟩
  exact congrArg _ (congrArg₂ _ (Real.sq_sqrt (pr_nonneg _ _)).symm (Real.sq_sqrt (pr_nonneg _ _)).symm)
omit hA hE hb
omit [Fintype K] [Nonempty K] in
theorem target_sum {f : C.Γ → ℝ} {κ η : ℝ} (hf : ∀ γ, f γ ≤ Fintype.card (C.In γ) * κ + (min (Fintype.card (C.In γ)) b : ℕ) * η) :
    ∑ γ, f γ ≤ Fintype.card M.E * κ + C.targets b * η := (Finset.sum_le_sum fun γ _ => hf γ).trans_eq (by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, card_cells, Cells.targets, Nat.cast_sum])

theorem psizes : PSizes := fun K M C => by
  refine ⟨fun _ _ _ _ => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le, ?_, fun b => ?_⟩
  · rw [Cells.targets, Finset.sum_congr rfl fun γ _ => min_eq_left (Fintype.card_subtype_le _)]; exact_mod_cast card_cells C
  · exact (Finset.sum_le_sum fun γ _ => min_le_right _ b).trans_eq (by simp [mul_comm])
theorem pcounts : PCounts := by
  intro K G α RG _ _ M E A a q d h hA _ C P V γ
  refine ⟨⟨mass_pair _ hA.1, fun i z _ => ?_⟩, fun N hN i z _ => ?_⟩ <;> dsimp only <;> split_ifs
  · exact caps_phased _ _ _ _ _ _ (hA.2 _) (fun f s m b u =>
      plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u s) _ _ _
  · trivial
  swap; · trivial
  refine calls_phased _ _ _ _ _ _ (fun m c s => ?_) _ _ _ _ (hN _)
  cases c with
  | hash p x => simp only [host]; by_cases al : s.Allows p x; exacts [if_pos al ▸ ⟨le_rfl, fun _ => trivial⟩, if_neg al ▸ trivial]
  | «open» b c =>
    simp only [host]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | some e => trivial
  | other y => exact ⟨le_rfl, fun _ => trivial⟩
  | _ => trivial
theorem pone : POne := by
  intro K G α RG _ _ M E A a q d h hA hE C b F B B' P hb hc hB hB' n m μ η
  have near := (abs_sub_le_iff.1 (points_near C hA hE hb hc hB (V := fun v => ∃ b, v = .done b ∧ P b) (by simp)).1).1
  have sq := le_sq_of_sqrt (a := gout (fun s => symbols (C.whole s)) C.covered E A 1 fun v => ∃ b, v = .done b ∧ P b)
    (b := chance (fun s => (C.whole s).entry) E A P) (pr_nonneg _ _) ((sub_le_iff_le_add'.1 near).trans
    (add_le_add (Real.sqrt_le_sqrt (gone_ends hA hE _ P).1) le_rfl))
  have en := (gone_ends (hit := C.covered) hA hE (fun s => symbols (C.whole s)) P).2.1
  have cl := ccalls C hA hE (by simp) hB' (target_sum C fun γ => calls_share C hA hE (share_few hb))
  have bad : badness M ≤ M.clashes + n * M.fails + M.twins := badness_le
  have e : n * ((n - 1) / Fintype.card K) = n * (n - 1) / Fintype.card K := by ring
  linarith [(point_whole C E A P).1]
theorem pboth : PBoth := by
  intro K G α RG _ _ M E A a q d h hA hE C b F B B' P hf hc hB hB' n m μ η y ε p p'
  have V₁ := points_near C hA hE hf hc hB (V := fun v => (∃ b, v = .done b ∧ P b) ∨ v = .found false) (by simp)
  have V₀ := points_near C hA hE hf hc hB (V := fun v => ∃ b, v = .done b ∧ P b) (by simp)
  obtain ⟨s1, s2, s3⟩ := gone_ends (hit := C.covered) hA hE (fun s => symbols (C.whole s)) P
  obtain ⟨e1, e2, e3⟩ := gone_ends (hit := C.covered) hA hE (fun s => (C.whole s).entry) P
  obtain ⟨ps, sp⟩ := point_whole C E A P
  have cl := ccalls C hA hE (by simp) hB' (target_sum C fun γ => guess_share C hA hE (share_few hf))
  have bad : badness M ≤ M.clashes + n * M.fails + M.twins := badness_le
  have b0 : 0 ≤ badness M := pr_nonneg _ _
  have c0 : 0 ≤ gcalls (fun s => (C.whole s).entry) C.covered E A 1 := pr_nonneg _ _
  have le : gcalls (fun s => (C.whole s).entry) C.covered E A 1 + badness M ≤ ε := by
    have : n * ((n - 1) / Fintype.card K) + m * (h * μ) = n * (n - 1) / Fintype.card K + m * h * μ := by ring
    simp only [ε]; linarith
  dsimp only at V₀ V₁
  rw [s3, e3] at V₁
  generalize gout (fun s => symbols (C.whole s)) C.covered E A 1 (fun v => ∃ b, v = .done b ∧ P b) = a₁ at *
  generalize hb : gout (fun s => (C.whole s).entry) C.covered E A 1 (fun v => ∃ b, v = .done b ∧ P b) = b₁ at *
  have b₁0 : 0 ≤ b₁ := hb ▸ pr_nonneg _ _
  have y0 : 0 ≤ y := by positivity
  obtain ⟨⟨r1, -⟩, k1, -⟩ := And.intro (abs_sub_le_iff.1 V₁.1) (abs_sub_le_iff.1 V₁.2)
  obtain ⟨⟨-, r0⟩, -, k0⟩ := And.intro (abs_sub_le_iff.1 V₀.1) (abs_sub_le_iff.1 V₀.2)
  refine ⟨?_, ?_, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
  · exact (Real.sqrt_le_sqrt ps).trans ((root_add (pr_nonneg _ _) (add_nonneg b₁0 c0) b0 y0 ((Real.sqrt_le_sqrt s2).trans
      (sub_le_iff_le_add'.1 r1))).trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
  · refine (Real.sqrt_le_sqrt e2).trans ((root_add b₁0 (add_nonneg (pr_nonneg _ _) b0) c0 y0 ((sub_le_iff_le_add'.1 r0).trans
      (add_le_add (Real.sqrt_le_sqrt (s1.trans sp)) le_rfl))).trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
    change p + _ + _ ≤ _; linarith
end Adaptive.Tables
