import LowerBounds.Generic.Dispersed.Proof.DispersalTools
/-! # What the opener asks: values of `μ`, outputs and tokens -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Dispersal
open Classical Finset Function Common LowerBounds.Exact
set_option linter.unusedSectionVars false

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {v : Q → Option Bytes} {v' : Q' → Option Bytes} {n : ℕ}
/-- A host whose answer to a call reads the value of this call keeps the count of values. -/
theorem spans_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s seen (k : R x × σ → Prog Q' R' β), (∀ r, Spans v' n (k r) (seen ∪ (v x).toFinset)) → Spans v' n (h x s >>= k) seen)
    (f : α × σ → β) (p : Prog Q R α) (s : σ) (seen : Finset Bytes) (hp : Spans v n p seen) :
    Spans v' n (f <$> p.serve h s) seen := by
  induction p using Prog.induction_do generalizing s seen with
  | hp a => exact hp
  | hs β l k ih => exact fun b => ih b s seen (hp b)
  | hc x k ih =>
    rw [serve_seq, serve_call, map_bind]
    exact hh x s seen _ fun r => ih r.1 r.2 _ (hp r.1)
theorem spans_look {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (k : V z × Tab V → Prog Q' R' β)
    (seen : Finset Bytes) (hk : ∀ r, Spans v' n (k r) seen) : Spans v' n (look ν z T >>= k) seen := by
  unfold look; split
  · exact hk _
  · exact fun b => hk _
end

variable {S : Signer} {F : Type} [Field F] [Fintype F] {ρ : Params S F} {E : ρ.Enc} [Fact E.P.Prime]

theorem values (B : ρ.Forger E) (D : Finset (Fin ρ.N)) {Qs Qm : ℕ} (hB : ρ.Asks E B Qs Qm) :
    ρ.Values (ρ.toOpener E B D) Qm := by
  intro v pd ct sh
  show Spans _ _ (aside _ _) _
  rw [aside, serve_via]
  refine spans_serve ?_ _ _ _ _ (hB _).2
  rintro (⟨⟨i, msg, A⟩, φ⟩ | x) T seen k hk
  · by_cases ha : ρ.Answers B.corrupt ((i, msg, A), φ)
    · have hm : ρ.formed msg ∧ ρ.Names A := ⟨ha.2.1, ha.2.2.2⟩
      simp only [if_pos ha, serve_seq, serve_call, serve_pure, keeps_inl, keeps_inr, bind_assoc, bind_map_left, pure_bind] at hk ⊢
      intro o
      show Spans _ _ (look _ _ _ >>= _) (seen ∪ (ρ.valueOf v.1 (.inl (msg, A))).toFinset)
      simp only [Wrap.valueOf, if_pos hm]
      exact spans_look _ _ _ _ _ fun r => hk _
    · simp only [if_neg ha, serve_pure, pure_bind, Option.toFinset_none, union_empty] at hk ⊢
      exact hk _
  · simp only [serve_call, keeps_inl, bind_map_left] at hk ⊢
    exact fun o => hk _

/-- The opener asks for one output at each answer, and for one token at each token. -/
theorem opener_calls (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (o : ρ.Request → Bool) (o' : ρ.Call → Bool) {n : ℕ}
    (hB : ∀ v, (B.run v).Calls o n)
    (h₁ : ∀ i msg A φ, ρ.Answers B.corrupt ((i, msg, A), φ) → o' (.inl (msg, A)) → o (.inl ((i, msg, A), φ)))
    (h₂ : ∀ x, o' (.inr x) → o (.inr x)) (v) : ((ρ.toOpener E B D).run v).Calls o' n := by
  intro pd ct sh
  show (aside _ _ : Prog _ _ _).Calls _ _
  rw [aside, serve_via]
  have le : ∀ {a b : Bool}, (a → b) → a.toNat ≤ 1 * b.toNat := fun {a b} h => by cases a <;> cases b <;> simp_all
  refine Prog.Calls.map ((Prog.Calls.serve (o := o) (k := 1) ?_ (hB _) _).mono (by simp))
  rintro (⟨⟨i, msg, A⟩, φ⟩ | x) T
  · by_cases ha : ρ.Answers B.corrupt ((i, msg, A), φ)
    · simp only [if_pos ha, serve_seq, serve_call, serve_pure, keeps_inl, keeps_inr, bind_map_left]
      exact Prog.Calls.bind_le (b := 0) (Prog.Calls.call _) (fun _ => Prog.Calls.bind_le (a := 0) (b := 0)
        (look_calls _ _ _ _ _) (fun _ => trivial) le_rfl) (le (h₁ i msg A φ ha))
    · simp only [if_neg ha, serve_pure]; trivial
  · simp only [serve_call, keeps_inl]
    exact ((Prog.Calls.call _).mono (le (h₂ x))).map

end LowerBounds.Generic.Dispersed.Dispersal
