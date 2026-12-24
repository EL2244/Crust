import Sylvanite.Proof.Math.Tokens.Memory
/-! Running a wrapped adversary, and the general form of a reduction to one-more unforgeability. -/
open ENNReal
namespace Sylvanite.Tok
open Final Final.Model Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' σ τ α : Type} {RG : G → Type} {RG' : G' → Type}

/-- The handler that results from answering with `k` and running against `g`. -/
noncomputable def wrapH (k : ∀ q, σ → M.Adv G' RG' (RG q × σ))
    (g : ∀ q : (M.E ⊕ Q) ⊕ G', τ → PMF (SumR (SumR M.RE R) RG' q × τ)) :
    ∀ q : (M.E ⊕ Q) ⊕ G, σ × τ → PMF (SumR (SumR M.RE R) RG q × σ × τ)
  | .inl q, s => (g (.inl q) s.2).map fun o => (o.1, s.1, o.2)
  | .inr q, s => ((k q s.1).run g s.2).map fun o => (o.1.1, o.1.2, o.2)

theorem run_wrap (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (g) (A : M.Adv G RG α) (s : σ) (t : τ) :
    (wrap k A s).run g t = (A.run (wrapH k g) (s, t)).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction A generalizing s t with
  | pure a => simp [wrap, PMF.pure_map]
  | query q f ih =>
    simp only [wrap, sim_query, run_query, PMF.map_bind] at ih ⊢
    rw [run_bind]
    rcases q with q | q
    · simp only [← ih]; simp [wrapH, alone, PMF.bind_map, Function.comp_def]
    · simp [wrapH, PMF.bind_map, Function.comp_def, ih]
  | sample p f ih => simp only [wrap, sim_sample, run_sample, PMF.map_bind] at ih ⊢; simp only [ih]

theorem cost_wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {u : M.E ⊕ Q → ℕ} {w : G → ℕ} {w' : G' → ℕ}
    (hk : ∀ q s, (k q s).Cost (Sum.elim u w') (w q)) {A : M.Adv G RG α} {n} (h : A.Cost (Sum.elim u w) n) (s : σ) :
    (wrap k A s).Cost (Sum.elim u w') n := by
  refine Cost.sim ?_ h s
  rintro (q | q) s
  · exact Cost.map (by simpa [alone] using Cost.ask (w := Sum.elim u w') (.inl q)) _
  · exact hk q s

variable {Leak : Type} (S : Scheme Q R Leak) (K : Memory M)

/-- The servers with the book of the unforgeability game. -/
noncomputable abbrev bookH (M : Model Q R) := wrapH (M := M) S.noted (srvH S M)

theorem bookH_inr (q : Srv) (b : Book) (t) :
    bookH S M (.inr q) (b, t) = (srvH S M (.inr q) t).map fun o => (o.1, S.note b q o.1, o.2) := by
  simp [wrapH, Scheme.noted, call, PMF.map_comp, Function.comp_def]

theorem run_bookH (B : M.Adv Srv (Srv.Ans Leak) α) (b : Book) (t) :
    (B.run (bookH S M) (b, t)).map (fun o => o.1) = (B.run (srvH S M) t).map Prod.fst := by
  induction B generalizing b t with
  | pure a => simp [PMF.pure_map]
  | query q f ih =>
    simp only [run_query, PMF.map_bind]
    rcases q with q | q
    · simp [wrapH, PMF.bind_map, Function.comp_def, ih]
    · simp [bookH_inr, PMF.bind_map, Function.comp_def, ih]
  | sample p f ih => simp only [run_sample, PMF.map_bind, ih]

theorem real_map {β} (f : α → β) (B : M.Adv Srv (Srv.Ans Leak) α) : S.real (f <$> B) = (S.real B).map f := by
  simp [real_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem pr_map {β} (p : PMF α) (f : α → β) (E : β → Prop) : Pr (p.map f) E = Pr p fun a => E (f a) := by
  simp only [Pr, PMF.toOuterMeasure_map_apply]; rfl

theorem real_mono (B : M.Adv Srv (Srv.Ans Leak) α) {E E' : α → Prop}
    (h : ∀ m, ∀ o ∈ (B.run (bookH S M) ({}, {}, m)).support, E o.1 → E' o.1) : Pr (S.real B) E ≤ Pr (S.real B) E' := by
  simp only [real_eq, pr_bind_ex]
  refine ex_mono _ fun m _ => ?_
  rw [← run_bookH S B {}, pr_eq_ex, pr_eq_ex, ex_map, ex_map]
  refine ex_mono _ fun o ho => ?_
  split
  · rw [if_pos (h m o ho ‹_›)]
  · exact zero_le

open Classical in
/-- If every win of `B` yields a forgery of accepted pairs or the event `bad`, the win is bounded by the two. -/
theorem le_omu (B : M.Adv Srv (Srv.Ans Leak) α) (win bad : α → Prop) (f : α → Scheme.Forgery)
    (h : ∀ m, ∀ o ∈ (B.run (bookH S M) ({}, {}, m)).support, win o.1 → bad o.1 ∨
      S.OneMore o.2.1 (f o.1) ∧ ∀ io ∈ (f o.1).2.2, K.Good S o.2.2 (f o.1).1 (f o.1).2.1 io.1 io.2) :
    Pr (S.real B) win ≤ S.omuAdv (f <$> B) + Pr (S.real B) bad := by
  rw [Scheme.omuAdv, ← pr_true_eq]
  simp only [real_eq, pr_bind_ex, ← ex_add]
  refine ex_mono _ fun m _ => ?_
  rw [← run_bookH S B {}, Scheme.omu, run_bind, run_wrap, run_map]
  simp only [PMF.map_bind, PMF.bind_map, pr_bind_ex, pr_eq_ex (PMF.map _ (B.run _ _)), ex_map, ← ex_add,
    Function.comp_def]
  refine ex_mono _ fun o ho => ?_
  split
  · rcases h m o ho ‹_› with hb | ⟨h1, h2⟩
    · simp [hb]
    · refine le_add_right (le_of_eq (Eq.symm ?_))
      simp only [if_pos h1]
      rw [pr_eq_ex, ex_map, ex_congr _ (g := fun _ => 1), ex_const]
      intro x hx
      rw [if_pos (K.every_check S _ _ _ _ h2 x hx)]
  · exact zero_le

end Sylvanite.Tok
