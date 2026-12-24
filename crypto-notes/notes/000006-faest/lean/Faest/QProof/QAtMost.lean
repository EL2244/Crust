import Faest.Spec.QReductions
import Faest.Proof.SimCount
/-! Query bounds for quantum programs. -/
namespace Faest
namespace QProg
variable {S S' : Sig} {m d : Nat} {α β σ : Type} {p : S.Q → Bool} {p' : Query → Bool}

theorem atMost_query {q : S.Q} {k : S.R q → QProg S m d α} {n : Nat} :
    AtMost p p' (query q k) n ↔ (p q → 1 ≤ n) ∧ ∀ r, AtMost p p' (k r) (if p q then n - 1 else n) := by
  by_cases h : p q <;> simp [AtMost, h]

/-- The superposition touches a counted input. -/
def touches (p' : Query → Bool) (x : Fin d → Query) : Bool := (List.finRange d).any fun w => p' (x w)

theorem atMost_qquery {x put hk} {k : QProg S m d α} {n : Nat} :
    AtMost p p' (qquery x put hk k) n ↔
      (touches p' x → 1 ≤ n) ∧ AtMost p p' k (if touches p' x then n - 1 else n) := by
  unfold touches
  by_cases h : ((List.finRange d).any fun w => p' (x w)) = true
  · simp only [AtMost, h, ite_true, true_implies]
  · simp only [AtMost, h, ite_false, false_implies, true_and, Bool.false_eq_true]

theorem touches_false (x : Fin d → Query) : touches (fun _ => false) x = false := by simp [touches]

theorem AtMost.mono {a : QProg S m d α} {n n' : Nat} (h : AtMost p p' a n) (hn : n ≤ n') :
    AtMost p p' a n' := by
  induction a generalizing n n' with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i) hn
  | query q k ih =>
    rw [atMost_query] at h ⊢
    refine ⟨fun hq => Nat.le_trans (h.1 hq) hn, fun r => ih r (h.2 r) ?_⟩
    split <;> omega
  | gate U hU k ih => exact ih h hn
  | measure b k ih => exact fun r => ih r (h r) hn
  | qquery x put hk k ih =>
    rw [atMost_qquery] at h ⊢
    refine ⟨fun hq => Nat.le_trans (h.1 hq) hn, ih h.2 ?_⟩
    split <;> omega

theorem AtMost.bind {a : QProg S m d α} {f : α → QProg S m d β} {n n' : Nat} (h : AtMost p p' a n)
    (hf : ∀ x, AtMost p p' (f x) n') : AtMost p p' (a.bind f) (n + n') := by
  induction a generalizing n with
  | pure a => exact (hf a).mono (by omega)
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    show AtMost p p' (query q fun r => (k r).bind f) _
    rw [atMost_query] at h ⊢
    refine ⟨fun hq => by have := h.1 hq; omega, fun r => (ih r (h.2 r)).mono ?_⟩
    by_cases hq : p q
    · have := h.1 hq; simp [hq]; omega
    · simp [hq]
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih =>
    show AtMost p p' (qquery x put hk (k.bind f)) _
    rw [atMost_qquery] at h ⊢
    refine ⟨fun hq => by have := h.1 hq; omega, (ih h.2).mono ?_⟩
    by_cases hq : touches p' x
    · have := h.1 hq; simp [hq]; omega
    · simp [hq]

theorem AtMost.bind0 {a : QProg S m d α} {f : α → QProg S m d β} {n : Nat} (h : AtMost p p' a 0)
    (hf : ∀ x, AtMost p p' (f x) n) : AtMost p p' (a.bind f) n := by simpa using h.bind hf

theorem AtMost.map {a : QProg S m d α} {n : Nat} (h : AtMost p p' a n) (f : α → β) :
    AtMost p p' (a.bind fun x => pure (f x)) n := h.bind (n' := 0) fun _ => trivial

theorem atMost_ofProg {a : Prog S α} {n : Nat} (h : a.AtMost p n) :
    AtMost p p' (ofProg a : QProg S m d α) n := by
  induction a generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    show AtMost p p' (query q fun r => ofProg (k r)) _
    rw [Prog.atMost_query] at h
    rw [atMost_query]
    exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem atMost_false (a : QProg S m d α) (n : Nat) : AtMost (fun _ => false) (fun _ => false) a n := by
  induction a with
  | pure a => trivial
  | unif j k ih => exact ih
  | query q k ih => rw [atMost_query]; simpa using ih
  | gate U hU k ih => exact ih
  | measure b k ih => exact ih
  | qquery x put hk k ih => rw [atMost_qquery]; simpa [touches_false] using ih

/-- Queries of class 1 (classical or in superposition) cost 1, classical queries of class 2 cost `c`. -/
theorem atMost_simulate {P : S'.Q → Bool} {h : (q : S.Q) → σ → Prog S' (S.R q × σ)} {ov}
    {p₁ p₂ : S.Q → Bool} {c n₁ n₂ : Nat}
    (hh : ∀ q s, (h q s).AtMost P ((if p₁ q then 1 else 0) + (if p₂ q then c else 0)))
    {a : QProg S m d α} (h₁ : AtMost p₁ p' a n₁) (h₂ : AtMost p₂ (fun _ => false) a n₂) (s : σ) :
    AtMost P p' (a.simulate h ov s) (n₁ + c * n₂) := by
  induction a generalizing s n₁ n₂ with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i) s
  | query q k ih =>
    rw [atMost_query] at h₁ h₂
    refine ((atMost_ofProg (hh q s)).bind fun rs => ih rs.1 (h₁.2 _) (h₂.2 _) rs.2).mono ?_
    have a1 := h₁.1
    have a2 := h₂.1
    by_cases e2 : p₂ q
    · obtain ⟨t, rfl⟩ : ∃ t, n₂ = t + 1 := ⟨n₂ - 1, by have := a2 e2; omega⟩
      by_cases e1 : p₁ q
      · have := a1 e1; simp [e1, e2, Nat.mul_succ]; omega
      · simp [e1, e2, Nat.mul_succ]; omega
    · by_cases e1 : p₁ q
      · have := a1 e1; simp [e1, e2]; omega
      · simp [e1, e2]
  | gate U hU k ih => exact ih h₁ h₂ s
  | measure b k ih => exact fun r => ih r (h₁ r) (h₂ r) s
  | qquery x put hk k ih =>
    rw [atMost_qquery] at h₁ h₂
    unfold simulate
    rw [atMost_qquery]
    have h2 := h₂.2
    simp only [touches_false, Bool.false_eq_true, ite_false] at h2
    refine ⟨fun hq => by have := h₁.1 hq; omega, (ih h₁.2 h2 s).mono ?_⟩
    by_cases hq : touches p' x
    · have := h₁.1 hq; simp [hq]; omega
    · simp [hq]

theorem AtMost.lift {P : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)}
    (hg : ∀ q, (g q).AtMost P (if p q then 1 else 0)) {a : QProg S m d α} {n : Nat}
    (h : AtMost p p' a n) : AtMost P p' (a.lift g) n := by
  induction a generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [atMost_query] at h
    refine ((atMost_ofProg (hg q)).bind fun r => ih r (h.2 r)).mono ?_
    by_cases hq : p q
    · have := h.1 hq; simp [hq]; omega
    · simp [hq]
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih =>
    unfold QProg.lift
    rw [atMost_qquery] at h ⊢
    exact ⟨h.1, ih h.2⟩

end QProg
end Faest
