import Adaptive.Tables.Proof.CellTie
/-! # The finds of the tested run lie under the chances of the reductions for cells with the true keys -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} {cl : Bool}
  (C : M.Cells)

def meetsC (γ : C.Γ) : Option (Set (M.Call G) × M.State) → Prop :=
  fun r => ∃ y ∈ r, ∃ x ∈ y.1, ∃ e, C.cell e = γ ∧ (C.whole y.2).Holds e x
theorem coin_leC (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (z : M.Coins) :
    Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (fun _ _ => False) w
      (A.tree (start z).pub) (start z)).shadow A.start, Textbook.ind (Weak.Shows C.covered)⟩ + Textbook.ind (fun z => Clash (start z)) z ≤
    ∑ γ, if C.Clashes γ (start z) then 1 else if Distinct (start z).pub then cval C E A pt γ cl w (start z) else 0 := by
  have hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (plain (fun s => pt (C.whole s)) RG) :=
    host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
  set T := (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (fun _ _ => False) w (A.tree (start z).pub)
    (start z)).shadow A.start
  by_cases tg : (start z).Tangled
  · have clash : Textbook.ind (fun z => Clash (start z)) z ≤
        ∑ γ, if C.Clashes γ (start z) then 1 else if Distinct (start z).pub then cval C E A pt γ cl w (start z) else 0 := by
      by_cases c : Clash (start z)
      · obtain ⟨e, c⟩ := c
        exact (Textbook.ind_le _ _).trans ((if_pos ⟨e, rfl, c⟩).ge.trans (Finset.single_le_sum (f := fun γ =>
          if C.Clashes γ (start z) then (1 : ℝ≥0∞) else _) (fun _ _ => zero_le) (Finset.mem_univ (C.cell e))))
      · exact (if_neg c).le.trans zero_le
    refine le_trans (le_of_eq ?_) clash
    refine (congrArg (· + _) ?_).trans (zero_add _)
    refine le_antisymm ((val_congr hE _ (t' := ⟨T, fun _ => 0⟩) fun E' hs g x => ?_).trans (by simp [Term.val, avg])) zero_le
    show Term.at E' ⟨T, _⟩ g x ≤ Term.at E' ⟨T, fun _ => 0⟩ g x
    rw [at_wreport hA hs hp _ _ h0 h1]
    refine le_of_eq_of_le (wreport_dead _ _ (Dead := State.Tangled) (by simp [Textbook.ind, Weak.Shows]) (fun X s u => ?_)
      (fun s c u => ?_) _ _ _ _ tg) zero_le
    · simp only [Textbook.ind, Weak.Shows, Option.mem_def, Option.some.injEq, exists_eq_left']
      rw [if_neg]; rintro ⟨x, -, v, -⟩; exact v u
    · exact leaves_mono (host_keeps _ _ _ c s) fun r v => by
        simp only [State.Tangled, Distinct, v.1, v.2.1] at u ⊢; exact u
  have nc : ¬ ∃ e, ∃ e' ≠ e, (start z).key e' = (start z).key e := fun u => tg (.inl u)
  have ds : Distinct (start z).pub := not_not.1 fun u => tg (.inr u)
  rw [Finset.sum_congr rfl fun γ _ => if_neg fun ⟨e, _, u⟩ => nc ⟨e, u⟩,
    show Textbook.ind (fun z => Clash (start z)) z = 0 from if_neg nc, add_zero]
  simp only [if_pos ds]
  have indle {P P' : Option (Set (M.Call G) × M.State) → Prop} (h : ∀ r, P r → P' r) (r) : Textbook.ind P r ≤ Textbook.ind P' r := by
    by_cases u : P r
    · rw [show Textbook.ind P r = 1 from if_pos u, show Textbook.ind P' r = 1 from if_pos (h r u)]
    · rw [show Textbook.ind P r = 0 from if_neg u]; exact zero_le
  calc _ ≤ Term.val E (fun _ => unif M.Y) ⟨T, fun r => ∑ γ, Textbook.ind (meetsC C γ) r⟩ := val_mono _ _ fun r => by
        by_cases u : Weak.Shows C.covered r
        · obtain ⟨y, hy, x, hx, -, e, he⟩ := u
          refine (Textbook.ind_le _ _).trans ?_
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun γ => Textbook.ind (meetsC C γ) r) (fun _ _ => zero_le)
            (Finset.mem_univ (C.cell e)))
          exact (if_pos ⟨y, hy, x, hx, e, rfl, he⟩).symm
        · exact (if_neg u).le.trans zero_le
    _ = ∑ γ, Term.val E (fun _ => unif M.Y) ⟨T, Textbook.ind (meetsC C γ)⟩ := val_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun γ _ => by
        refine (val_congr hE _ (t' := ⟨(Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w
          (A.tree (start z).pub) (start z)).shadow A.start, Textbook.ind (meetsC C γ)⟩) fun E' hs g x => ?_).trans
          (val_mono _ _ (indle (P := meetsC C γ) fun r u => ?_))
        · show Term.at E' ⟨T, _⟩ g x ≤ _
          rw [at_wreport hA hs hp _ _ h0 h1, at_wreport hA hs hp _ _ h0 h1]
          exact wreport_early _ _ (Dead := fun s => ∀ e, C.cell e = γ → e ∈ (C.whole s).seen) (by simp [Textbook.ind, meetsC])
            (fun X s u => by
              simp only [Textbook.ind, meetsC, Option.mem_def, Option.some.injEq, exists_eq_left']
              rw [if_neg]; rintro ⟨x, -, e, he, v⟩
              cases x <;> simp only [State.Holds] at v
              exact v.1 (u e he))
            (fun s c u => leaves_mono (host_keeps _ _ _ c s) fun r v e he => by
              obtain ⟨e', m, w⟩ := u e he; exact ⟨e', v.2.2.2 m, w⟩) (fun _ _ h => h.elim)
            (fun s c u => .inr ⟨by rcases u with ⟨_, _, rfl⟩ | rfl <;> simp [queried], by
              rcases u with ⟨e, he, rfl⟩ | rfl
              · exact fun e' he' => ⟨e, Set.mem_insert _ _, he.trans he'.symm⟩
              · exact fun e' he' => ⟨e', Or.inr ((C.dest_cell e').trans (congrArg C.home he')), rfl⟩⟩) (hA.2 _) _ _ _
        · obtain ⟨y, hy, x, hx, hh⟩ := u
          cases r with
          | none => cases hy
          | some y' => cases hy; exact .inr ⟨x, hx, hh⟩

variable [Fintype K] [Nonempty K]
theorem cfinds (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Weak.found (game (fun s => pt (C.whole s)) α) E () A C.covered (fun _ _ => False) w +
      (if cl then Weak.calls (game (fun s => pt (C.whole s)) α) E () A C.covered (fun _ _ => False) w else 0) + M.clashes ≤
      ∑ γ, C.accepts pt E A γ cl w true := by
  have fitsP : Puncture.Fits (game (fun s => pt (C.whole s)) α) E A (queried a) strings a 1 q d n :=
    ⟨hA, host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩, hE⟩
  have en := (Weak.ends _ _ _ _ _ _ _ _ (game (fun s => pt (C.whole s)) α) E () A (queried a) strings a 1 q d n fitsP C.covered
    (fun _ _ => False) (fun _ => True) (fun _ _ h => h.elim)).2.2.2.2.2 cl w h0 h1
  rw [← en]
  have nn : 0 ≤ ∑ γ, C.accepts pt E A γ cl w true := Finset.sum_nonneg fun e _ => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff nn, ENNReal.ofReal_add (by exact pr_nonneg _ _) (by exact pr_nonneg _ _)]
  have rs : ENNReal.ofReal (Puncture.chance (game (fun s => pt (C.whole s)) α) E () (Weak.reporter (game (fun s => pt (C.whole s)) α) A cl
      C.covered (fun _ _ => False) w) (Weak.Shows C.covered)) = ∑' z, unif M.Coins z * Term.val E (fun _ => unif M.Y)
        ⟨(Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (fun _ _ => False) w (A.tree (start z).pub)
          (start z)).shadow A.start, Textbook.ind (Weak.Shows C.covered)⟩ := by
    unfold Puncture.chance
    exact (val_pr E _ _ _).symm.trans (val_draw E _ _ _ _)
  refine le_of_eq_of_le (congrArg₂ (· + ·) rs (ofReal_pr (unif M.Coins) fun z => Clash (start z))) ?_
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_sum_of_nonneg fun e _ => ENNReal.toReal_nonneg).symm
  have tr (γ) : ENNReal.ofReal (C.accepts pt E A γ cl w true) = ∑' z, unif M.Coins z *
      if C.Clashes γ (start z) then 1 else if Distinct (start z).pub then cval C E A pt γ cl w (start z) else 0 := by
    refine (caccepts_eq C hA hE hpt h0 h1 γ true).trans (tsum_congr fun z => congrArg _ ?_)
    have : withKeys C (start z) γ (fun i => (start z).key i) = start z := by unfold withKeys; rw [patch_self]
    simp only [if_true, this, psum_const]
  refine le_of_le_of_eq ?_ (Finset.sum_congr rfl fun γ _ => (tr γ).symm)
  refine le_of_le_of_eq ?_ (wsum_fin _ _)
  refine le_of_eq_of_le (wsum_add _ _ _).symm ?_
  exact wsum_le fun z _ => coin_leC C hA hE h0 h1 z
end Adaptive.Tables
