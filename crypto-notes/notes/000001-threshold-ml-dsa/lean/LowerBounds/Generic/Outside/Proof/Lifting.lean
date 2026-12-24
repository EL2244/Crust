import LowerBounds.Generic.Outside.Proof.Replies
/-! # The lifting: equal runs until untrue vectors pass -/
noncomputable section
namespace LowerBounds.Generic.Outside.Form
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G)
open scoped ENNReal
variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E) (A : Λ.Forger)

section Hosts
variable (k : Λ.W.Dealt) (d : Λ.Fixed) (sh : Fin ρ.N → Fin E.n → ZMod E.P)
/-- The replies in the game. -/
def real (x : Λ.Request) (n : Λ.Notes) : Game (x.Ans × Λ.Notes) :=
  Λ.replies A (fun c => pure (Λ.plain k c)) (fun i _ v => (partialOn ρ E v (sh i)).via (·.elim)) d x n
/-- The replies of the lifted forger, above the honest parties of the game in lean/LowerBounds/Generic/Statement.lean. -/
def lifted (x : Λ.Request) (u : Λ.Notes × List Bytes) : Game (x.Ans × Λ.Notes × List Bytes) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Λ.replies A (fun c => pure (Λ.plain k c))
    (fun i msg _ => call (R := fun _ => Fin ρ.m → ZMod E.P) (i, msg)) d x u.1).serve (answer ρ E A.corrupt d.pk d.pub d.ct sh) u.2
def Bad (n : Λ.Notes) : Prop := ∃ x ∈ n.took, x.2 ≠ Λ.truth d x.1

theorem real_stays (x n) (h : Λ.Bad d n) : ∀ r ∈ (law (Λ.real A k d sh x n)).support, Λ.Bad d r.2 := by
  obtain ⟨y, hy, hne⟩ := h
  intro r hr
  cases x with
  | sign i msg v words =>
    simp only [real, replies, passes_plain, prog_pure_bind] at hr
    split at hr
    · rw [law_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨y, hy, hne⟩
    split at hr
    · split at hr
      · rw [law_map, PMF.mem_support_map_iff] at hr; obtain ⟨p, -, rfl⟩ := hr; exact ⟨y, List.mem_cons_of_mem _ hy, hne⟩
      · rw [law_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨y, hy, hne⟩
    · rw [law_map, PMF.mem_support_map_iff] at hr; obtain ⟨p, -, rfl⟩ := hr; exact ⟨y, hy, hne⟩
  | evaluate e d' mu =>
    simp only [real, replies] at hr
    split at hr
    · rw [law_map, PMF.mem_support_map_iff] at hr; obtain ⟨p, -, rfl⟩ := hr; exact ⟨y, hy, hne⟩
    · rw [law_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨y, hy, hne⟩
  | accuse j e mu h w =>
    simp only [real, replies, prog_pure_bind] at hr
    split at hr
    · rw [law_pure, PMF.mem_support_pure_iff] at hr; subst hr
      dsimp only
      split <;> exact ⟨y, hy, hne⟩
    · rw [law_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨y, hy, hne⟩

theorem lift_step (x : Λ.Request) (n : Λ.Notes) (u : Λ.Notes × List Bytes) (hu : u = (n, n.signed))
    (F : x.Ans × Λ.Notes → ℝ≥0∞) (F' : x.Ans × Λ.Notes × List Bytes → ℝ≥0∞)
    (le : ∀ r s t, t = (s, s.signed) → F (r, s) ≤ F' (r, t)) (zero : ∀ r s, Λ.Bad d s → F (r, s) = 0) :
    mean (law (Λ.real A k d sh x n)) F ≤ mean (law (Λ.lifted A k d sh x u)) F' := by
  subst hu
  cases x with
  | sign i msg v words =>
    simp only [real, lifted, replies, passes_plain, prog_pure_bind]
    by_cases hi : i ∈ A.corrupt
    · simp only [if_pos hi]
      exact (mean_pure' _ _).trans_le ((le _ _ _ rfl).trans_eq (mean_pure' _ _).symm)
    simp only [if_neg hi]
    have ans : ∀ {β : Type} (f : (Fin ρ.m → ZMod E.P) → β), (f <$> call (R := fun _ => Fin ρ.m → ZMod E.P) (i, msg)).serve
        (answer ρ E A.corrupt d.pk d.pub d.ct sh) n.signed =
        (fun p => (f p, msg :: n.signed)) <$> partialOn ρ E (Λ.truth d (S.rep d.pk msg)) (sh i) := fun f => by
      rw [Common.serve_map, Common.serve_call, answer, if_neg hi, ← comp_map]; rfl
    by_cases hl : i ∈ Λ.light
    · simp only [if_pos hl]
      split
      · rw [ans, via_same, law_map, law_map, law_map, mean_map, mean_map, mean_map]
        by_cases hv : v = Λ.truth d (S.rep d.pk msg)
        · subst hv; exact mean_mono _ fun p _ => le _ _ _ rfl
        · exact (mean_le _ fun p _ => (zero _ _ ⟨_, List.mem_cons_self .., hv⟩).le).trans zero_le
      · exact (mean_pure' _ _).trans_le ((le _ _ _ rfl).trans_eq (mean_pure' _ _).symm)
    · simp only [if_neg hl]
      rw [ans, via_same, law_map, law_map, law_map, mean_map, mean_map, mean_map]
      exact mean_mono _ fun p _ => le _ _ _ rfl
  | evaluate e d' mu =>
    simp only [real, lifted, replies]
    split <;> exact (mean_pure' _ _).trans_le ((le _ _ _ rfl).trans_eq (mean_pure' _ _).symm)
  | accuse j e mu h w =>
    simp only [real, lifted, replies, prog_pure_bind]
    split
    · refine (mean_pure' _ _).trans_le ((le _ _ _ rfl).trans_eq (Eq.trans ?_ (mean_pure' _ _).symm))
      dsimp only
      split <;> rfl
    · exact (mean_pure' _ _).trans_le ((le _ _ _ rfl).trans_eq (mean_pure' _ _).symm)
end Hosts

variable [Fintype K] [Nonempty K]
theorem lifts : Λ.chance A (·.won) ≤ (law (game ρ E (Λ.lift A)) True).toReal + Λ.chance A Λ.Untrue := by
  have h1 := Env.pr_le_add_of_imp Env.closed (Λ.run A) (A := (·.won)) (B := fun r => r.won ∧ ¬ Λ.Untrue r) (C := Λ.Untrue)
    fun r _ h => by by_cases b : Λ.Untrue r; exacts [.inr b, .inl ⟨h, b⟩]
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [pr_closed, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ?_
  rw [law_map, mean_map, run_eq, game_eq, law_bind, law_bind, law_sample, mean_bind, mean_bind]
  simp only [law_bind (setUp ρ E), mean_bind]
  rw [mean_comm]
  refine mean_mono _ fun u _ => ?_
  simp only [lift, Common.serve_seq, Common.serve_sample, prog_bind_assoc, prog_bind_map, Common.serve_map,
    Common.serve_serve_pair]
  rw [law_bind, law_sample, mean_bind]
  refine mean_mono _ fun k _ => ?_
  rw [after, law_bind, law_bind, mean_bind, mean_bind, law_serve, law_serve]
  refine upto_bad (h := fun x n => law (Λ.real A k ⟨u.1.1, u.2.1, u.2.2.1, k.1, Λ.rest⟩ u.2.2.2 x n))
    (h' := fun x t => law (Λ.lifted A k ⟨u.1.1, u.2.1, u.2.2.1, k.1, Λ.rest⟩ u.2.2.2 x t))
    (Rel := fun n t => t = (n, n.signed)) (Bad := Λ.Bad ⟨u.1.1, u.2.1, u.2.2.1, k.1, Λ.rest⟩)
    (Λ.real_stays A k _ _) (Λ.lift_step A k _ _) ?_ ?_ _ rfl
  · intro a n hb
    rw [law_bind, mean_bind]
    exact le_antisymm (mean_le _ fun ok _ => by rw [law_pure, mean_pure]; exact (ind_neg fun h => h.2 hb).le) zero_le
  · rintro a n _ rfl
    rw [via_same, law_bind, law_bind, mean_bind, mean_bind]
    exact mean_mono _ fun ok _ => by rw [law_pure, law_pure, mean_pure, mean_pure]; exact ind_mono fun h => h.1

omit [Fintype K] [Nonempty K] in
theorem lift_asks (Q : ℕ) (h : ∀ v, (A.run v).Calls Λ.isSign Q) : Asks ρ E (Λ.lift A) Q := fun v => by
  refine Prog.Calls.sample_bind fun k => Prog.Calls.map ?_
  refine (Prog.Calls.serve (o := Λ.isSign) (k := 1) (fun x n => ?_) (h _) _).mono (by simp)
  cases x with
  | sign i msg v words =>
    simp only [replies, passes_plain, prog_pure_bind]
    split
    · trivial
    split
    · split
      · exact Prog.Calls.map (Prog.Calls.call_one _)
      · trivial
    · exact Prog.Calls.map (Prog.Calls.call_one _)
  | evaluate e d' mu => simp only [replies]; split <;> trivial
  | accuse j e mu h w => simp only [replies, prog_pure_bind]; split <;> trivial

end LowerBounds.Generic.Outside.Form
