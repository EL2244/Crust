import Adaptive.Tables.Proof.WeakTie
/-! # The finds of the tested run lie under the reductions' chances with the true keys -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} {cl : Bool}

theorem val_mono {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {β : Type} (p : Prog (G ⊕ Z) (Two RG V) β) {φ φ' : β → ℝ≥0∞}
    (h : ∀ b, φ b ≤ φ' b) : Term.val E ν ⟨p, φ⟩ ≤ Term.val E ν ⟨p, φ'⟩ := by
  simp only [Term.val, avg]; exact ENNReal.tsum_le_tsum fun b => by gcongr; exact h b
theorem val_sum {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {β ι : Type} [Fintype ι] (p : Prog (G ⊕ Z) (Two RG V) β)
    (φ : ι → β → ℝ≥0∞) : Term.val E ν ⟨p, fun b => ∑ j, φ j b⟩ = ∑ j, Term.val E ν ⟨p, φ j⟩ := by
  simp only [Term.val, avg]; exact wsum_fin _ _

/-- A call of the reporter's output meets the set of e. -/
def meetsE (e : M.E) : Option (Set (M.Call G) × M.State) → Prop := fun r => ∃ y ∈ r, ∃ x ∈ y.1, y.2.Holds e x
theorem regular_of {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : pt ∈ [symbols, State.entry]) :
    Regular pt := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
  rcases hpt with rfl | rfl; exacts [regular_symbols, regular_entry]

variable [Fintype K] [Nonempty K]
omit [Fintype K] [Nonempty K] in
theorem coin_le (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (z : M.Coins) :
    Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (fun _ _ => False) w (A.tree (start z).pub) (start z)).shadow
      A.start, Textbook.ind fun r => ∃ y ∈ r, ∃ x ∈ y.1, hiddenCall y.2 x⟩ + Textbook.ind (fun z => Clash (start z)) z ≤
    ∑ e, if ∃ e' ≠ e, (start z).key e' = (start z).key e then 1 else if Distinct (start z).pub then
      Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (start z)).shadow A.start,
        Textbook.ind (wins e)⟩ else 0 := by
  have hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (plain pt RG) :=
    host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
  set T := (Weak.wreport (plain pt RG) cl hiddenCall (fun _ _ => False) w (A.tree (start z).pub) (start z)).shadow A.start
  by_cases tg : (start z).Tangled
  · have clash : Textbook.ind (fun z => Clash (start z)) z ≤ ∑ e, if ∃ e' ≠ e, (start z).key e' = (start z).key e then 1 else
        if Distinct (start z).pub then Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w
          (A.tree (start z).pub) (start z)).shadow A.start, Textbook.ind (wins e)⟩ else 0 := by
      by_cases c : Clash (start z)
      · obtain ⟨e, c⟩ := c
        exact (Textbook.ind_le _ _).trans ((if_pos c).ge.trans (Finset.single_le_sum (f := fun e =>
          if ∃ e' ≠ e, (start z).key e' = (start z).key e then (1 : ℝ≥0∞) else _) (fun _ _ => zero_le) (Finset.mem_univ e)))
      · exact (if_neg c).le.trans zero_le
    refine le_trans (le_of_eq ?_) clash
    refine (congrArg (· + _) ?_).trans (zero_add _)
    refine le_antisymm ((val_congr hE _ (t' := ⟨T, fun _ => 0⟩) fun E' hs g x => ?_).trans (by simp [Term.val, avg])) zero_le
    show Term.at E' ⟨T, _⟩ g x ≤ Term.at E' ⟨T, fun _ => 0⟩ g x
    rw [at_wreport hA hs hp _ _ h0 h1]
    refine le_of_eq_of_le (wreport_dead _ _ (Dead := State.Tangled) (by simp [Textbook.ind]) (fun X s u => ?_) (fun s c u => ?_) _ _ _ _ tg) zero_le
    · simp only [Textbook.ind, Option.mem_def, Option.some.injEq, exists_eq_left']
      rw [if_neg]; rintro ⟨x, -, v, -⟩; exact v u
    · exact leaves_mono (host_keeps _ _ _ c s) fun r v => by
        simp only [State.Tangled, Distinct, v.1, v.2.1] at u ⊢; exact u
  have nc : ¬ ∃ e, ∃ e' ≠ e, (start z).key e' = (start z).key e := fun u => tg (.inl u)
  have ds : Distinct (start z).pub := not_not.1 fun u => tg (.inr u)
  rw [Finset.sum_congr rfl fun e _ => if_neg fun u => nc ⟨e, u⟩, show Textbook.ind (fun z => Clash (start z)) z = 0 from if_neg nc,
    add_zero]
  simp only [if_pos ds]
  have indle {P P' : Option (Set (M.Call G) × M.State) → Prop} (h : ∀ r, P r → P' r) (r) : Textbook.ind P r ≤ Textbook.ind P' r := by
    by_cases u : P r
    · rw [show Textbook.ind P r = 1 from if_pos u, show Textbook.ind P' r = 1 from if_pos (h r u)]
    · rw [show Textbook.ind P r = 0 from if_neg u]; exact zero_le
  calc _ ≤ Term.val E (fun _ => unif M.Y) ⟨T, fun r => ∑ e, Textbook.ind (meetsE e) r⟩ := val_mono _ _ fun r => by
        by_cases u : ∃ y ∈ r, ∃ x ∈ y.1, hiddenCall y.2 x
        · obtain ⟨y, hy, x, hx, -, e, he⟩ := u
          refine (Textbook.ind_le _ _).trans ?_
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e => Textbook.ind (meetsE e) r) (fun _ _ => zero_le) (Finset.mem_univ e))
          exact (if_pos ⟨y, hy, x, hx, he⟩).symm
        · rw [show Textbook.ind (fun r => ∃ y ∈ r, ∃ x ∈ y.1, hiddenCall y.2 x) r = 0 from by simp only [Textbook.ind]; exact if_neg u]
          exact zero_le
    _ = ∑ e, Term.val E (fun _ => unif M.Y) ⟨T, Textbook.ind (meetsE e)⟩ := val_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun e _ => by
        refine (val_congr hE _ (t' := ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (start z)).shadow A.start,
          Textbook.ind (meetsE e)⟩) fun E' hs g x => ?_).trans (val_mono _ _ (indle (P := meetsE e) fun r u => ?_))
        · show Term.at E' ⟨T, _⟩ g x ≤ _
          rw [at_wreport hA hs hp _ _ h0 h1, at_wreport hA hs hp _ _ h0 h1]
          exact wreport_early _ _ (Dead := (e ∈ ·.seen)) (by simp [Textbook.ind, meetsE])
            (fun X s u => by
              simp only [Textbook.ind, meetsE, Option.mem_def, Option.some.injEq, exists_eq_left']
              rw [if_neg]; rintro ⟨x, -, v⟩
              cases x <;> simp only [State.Holds] at v
              exact v.1 u)
            (fun s c u => leaves_mono (host_keeps _ _ _ c s) fun r v => v.2.2.2 u) (fun _ _ h => h.elim)
            (fun s c u => .inr ⟨by rcases u with rfl | rfl <;> simp [queried], by
              rcases u with rfl | rfl
              · exact Set.mem_insert _ _
              · exact Or.inr rfl⟩) (hA.2 _) _ _ _
        · obtain ⟨y, hy, x, hx, hh⟩ := u
          cases r with
          | none => cases hy
          | some y' => cases hy; exact .inr ⟨x, hx, hh⟩

omit [Fintype K] [Nonempty K] in
theorem reporter_sum {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (stop : M.State → M.Call G → Prop) (w : ℝ)
    (P : Option (Set (M.Call G) × M.State) → Prop) :
    ENNReal.ofReal (Puncture.chance (game pt α) E () (Weak.reporter (game pt α) A cl hiddenCall stop w) P) = ∑' z, unif M.Coins z *
      Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall stop w (A.tree (start z).pub) (start z)).shadow A.start,
        Textbook.ind P⟩ := by
  unfold Puncture.chance
  exact (val_pr E _ _ P).symm.trans (val_draw E _ _ _ _)

theorem wfinds_of (ends : Weak.Ends) : WFinds := by
  intro K G α RG _ _ M E A a q d h hA hE pt hpt cl w h0 h1
  have fitsP : Puncture.Fits (game pt α) E A (queried a) strings a 1 q d h :=
    ⟨hA, host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩, hE⟩
  have en := (ends _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h fitsP hiddenCall (fun _ _ => False)
    (fun _ => True) (fun _ _ h => h.elim)).2.2.2.2.2 cl w h0 h1
  rw [← en]
  have nn : 0 ≤ ∑ e, waccepts pt E A e cl w true := Finset.sum_nonneg fun e _ => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff nn, ENNReal.ofReal_add (by exact pr_nonneg _ _) (by exact pr_nonneg _ _)]
  refine le_of_eq_of_le (congrArg₂ (· + ·) (reporter_sum (E := E) (A := A) (pt := pt) (fun _ _ => False) w _)
    (ofReal_pr (unif M.Coins) fun z => Clash (start z))) ?_
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_sum_of_nonneg fun e _ => ENNReal.toReal_nonneg).symm
  refine le_of_le_of_eq ?_ (Finset.sum_congr rfl fun e _ => (waccepts_true hA hE (regular_of hpt) h0 h1 e).symm)
  refine le_of_le_of_eq ?_ (wsum_fin _ _)
  refine le_of_eq_of_le (wsum_add _ _ _).symm ?_
  exact wsum_le fun z _ => coin_le hA hE h0 h1 z
theorem wtie : WTie := fun _ _ _ _ _ _ _ E A _ _ _ _ _ _ pt e cl w => (cca_eq _).trans (by
  refine congrArg₂ (· - ·) (congrArg E.Pr ?_) (congrArg E.Pr ?_) <;>
  exact congrArg (Prog.draw _) (funext fun sd => congrArg (Prog.draw _) (funext fun cn => congrArg (Prog.draw _) (funext fun u =>
    congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)))))
end Adaptive.Tables
