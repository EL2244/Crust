import Sylvanite.Proof.Math.Protocol.Omu.IdealDefs
import Sylvanite.Proof.Math.Protocol.Omu.IdealLift
/-! What holds of the revealed part of the table while no bet has come true. -/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable {S : Suite} {ε₁ εT : ℝ≥0∞}

/-- The bets of the ideal game are valid. -/
structure ValidBets (S : Suite) (ε₁ εT : ℝ≥0∞) : Prop where
  t : ∀ (ρ : Part S.JM) (n : ℕ) kid tag, {t | ρ (.ht kid t) ≠ none}.ncard ≤ n →
    Valid ρ (fun ω => ρ (.ht kid tag) = none ∧ ∃ t h, ρ (.ht kid t) ≠ none ∧
      S.H.toH (ω (.ht kid tag)) = some h ∧ S.H.toH (ω (.ht kid t)) = some h) (n * εT)
  x : ∀ (ρ : Part S.JM) (n : ℕ) kid tag input, {i | ρ (.h1 kid tag i) ≠ none}.ncard ≤ n →
    Valid ρ (fun ω => ρ (.h1 kid tag input) = none ∧ ∃ i, ρ (.h1 kid tag i) ≠ none ∧
      S.H.toX (ω (.h1 kid tag input)) = S.H.toX (ω (.h1 kid tag i))) (n * ε₁)
  h2 : ∀ (ρ : Part S.JM) r x F, Valid ρ (fun ω => ∃ h, S.H.toH r = some h ∧
      ρ (.sym (h, x)) = none ∧ ((ω (.sym (h, x)) : S.P.Mu) : S.P.F) = F) (S.P.l : ℝ≥0∞)⁻¹
  check : ∀ (ρ : Part S.JM) kid tag input out h x, ρ (.sym (h, x)) = none →
    Valid ρ (fun ω => ρ (.h2 kid tag input (ω (.sym (h, x)) : S.P.Mu)) = none ∧
      ω (.h2 kid tag input (ω (.sym (h, x)) : S.P.Mu)) = out) (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
  hc : ∀ (ρ : Part S.JM) h m v,
    Valid ρ (fun ω => ¬ Fixed ρ (keyAt h m) ∧ keyAt h m ω = v) (S.P.l : ℝ≥0∞)⁻¹
  hon : ∀ (ρ : Part S.JM) h m (L : Log S.HQ S.HR) kid tag ct, ¬ Fixed ρ (keyAt h m) →
    Valid ρ (fun ω => L.get (.hc kid tag ct (keyAt h m ω).1 (keyAt h m ω).2) ≠ none)
      (pend L kid tag ct * (S.P.l : ℝ≥0∞)⁻¹)

structure RI (ω : S.Ω) (ρ : Part S.JM) (nT nX : ℕ) : Prop where
  cons : Cons ρ ω
  cardT : ∀ kid, {t | ρ (.ht kid t) ≠ none}.ncard ≤ nT
  cardX : ∀ kid tag, {i | ρ (.h1 kid tag i) ≠ none}.ncard ≤ nX
  collT : ∀ kid t t' h, ρ (.ht kid t) ≠ none → ρ (.ht kid t') ≠ none →
    S.H.toH (ω (.ht kid t)) = some h → S.H.toH (ω (.ht kid t')) = some h → t = t'
  collX : ∀ kid tag i i', ρ (.h1 kid tag i) ≠ none → ρ (.h1 kid tag i') ≠ none →
    S.H.toX (ω (.h1 kid tag i)) = S.H.toX (ω (.h1 kid tag i')) → i = i'
  j2 : ∀ kid tag input F h, ρ (.h2 kid tag input F) ≠ none → S.H.toH (ω (.ht kid tag)) = some h →
    ρ (.sym (h, S.H.toX (ω (.h1 kid tag input)))) = none →
    ((ω (.sym (h, S.H.toX (ω (.h1 kid tag input)))) : S.P.Mu) : S.P.F) ≠ F

/-- More is revealed, but no symbol. -/
def Ext' (ρ ρ' : Part S.JM) : Prop :=
  (∀ j, ρ j ≠ none → ρ' j ≠ none) ∧ ∀ q, ρ' (.sym q) ≠ none → ρ (.sym q) ≠ none

theorem Ext'.refl (ρ : Part S.JM) : Ext' ρ ρ := ⟨fun _ h => h, fun _ h => h⟩
theorem Ext'.trans {ρ ρ' ρ'' : Part S.JM} (h : Ext' ρ ρ') (h' : Ext' ρ' ρ'') : Ext' ρ ρ'' :=
  ⟨fun j e => h'.1 j (h.1 j e), fun q e => h.2 q (h'.2 q e)⟩

variable {ω : S.Ω} {ρ : Part S.JM} {nT nX : ℕ}

theorem RI.mono (h : RI ω ρ nT nX) {a b : ℕ} (ha : nT ≤ a) (hb : nX ≤ b) : RI ω ρ a b :=
  { h with cardT := fun k => (h.cardT k).trans ha, cardX := fun k t => (h.cardX k t).trans hb }

theorem ext_show {j : S.J} (hj : ∀ q, j ≠ .sym q) : Ext' ρ (show_ ρ ω {j}) :=
  ⟨fun _ e => show_ne_none.2 (Or.inr e), fun q e => (show_ne_none.1 e).resolve_left
    fun h => hj q (Set.mem_singleton_iff.1 h).symm⟩

theorem show_sym_none {A : Set S.J} {j : S.J} (h : show_ ρ ω A j = none) : ρ j = none := by
  by_contra e; exact show_ne_none.2 (Or.inr e) h

theorem ncard_le_succ {α} [Finite α] {A B : Set α} {a : α} {n : ℕ} (h : A ⊆ insert a B)
    (hB : B.ncard ≤ n) : A.ncard ≤ n + 1 :=
  (Set.ncard_le_ncard h).trans ((Set.ncard_insert_le _ _).trans (by omega))

theorem read_show (h : Cons ρ ω) {A : Set S.J} {j : S.J} (hj : j ∈ A) :
    read (show_ ρ ω A) j = ω j := (h.show_ A).fill_of _ (show_ne_none.2 (Or.inl hj))

theorem tri_revT (V : ValidBets S ε₁ εT) {s : BS S.JM} (h : RI ω s.ρ nT nX) (kid tag) :
    Tri ω (revT εT nT kid tag) s fun r ρ => r = ω (.ht kid tag) ∧ RI ω ρ (nT + 1) nX ∧
      Ext' s.ρ ρ ∧ ρ (.ht kid tag) ≠ none := by
  refine (Tri.peek s).bind ?_
  rintro _ s₁ ⟨rfl, e₁⟩
  refine (Tri.bet (e₁ ▸ V.t s.ρ nT kid tag (h.cardT kid))).bind ?_
  rintro _ s₂ ⟨e₂, hφ⟩
  refine (Tri.reveal _ s₂).bind ?_
  rintro _ s₃ ⟨rfl, e₃⟩
  rw [e₂, e₁] at e₃ ⊢
  refine Tri.pure ?_
  rw [e₃]
  refine ⟨read_show h.cons rfl, ⟨h.cons.show_ _, fun k => ?_, fun k t => ?_, ?_, ?_, ?_⟩,
    ext_show (by simp), show_ne_none.2 (Or.inl rfl)⟩
  · refine ncard_le_succ (a := tag) (fun t ht => ?_) (h.cardT k)
    rcases show_ne_none.1 ht with e | e
    · simp at e; exact Or.inl e.2
    · exact Or.inr e
  · simpa [show_ne_none] using h.cardX k t
  · intro k t t' x a b ha hb
    by_cases hn : s.ρ (.ht kid tag) = none
    · replace a := show_ne_none.1 a; replace b := show_ne_none.1 b
      rcases a with a | a <;> rcases b with b | b
      · simp at a b; rw [a.2, b.2]
      · simp at a; obtain ⟨rfl, rfl⟩ := a; exact absurd ⟨hn, t', x, b, ha, hb⟩ hφ
      · simp at b; obtain ⟨rfl, rfl⟩ := b; exact absurd ⟨hn, t, x, a, hb, ha⟩ hφ
      · exact h.collT k t t' x a b ha hb
    · have key : ∀ t, show_ s.ρ ω {.ht kid tag} (.ht k t) ≠ none → s.ρ (.ht k t) ≠ none :=
        fun t a => (show_ne_none.1 a).elim (fun a => Set.mem_singleton_iff.1 a ▸ hn) id
      exact h.collT k t t' x (key _ a) (key _ b) ha hb
  · simpa [show_ne_none] using h.collX
  · intro k t i F x a b c
    exact h.j2 k t i F x (by simpa [show_ne_none] using a) b (show_sym_none c)

theorem tri_revX (V : ValidBets S ε₁ εT) {s : BS S.JM} (h : RI ω s.ρ nT nX) (kid tag input) :
    Tri ω (revX ε₁ nX kid tag input) s fun r ρ => r = ω (.h1 kid tag input) ∧
      RI ω ρ nT (nX + 1) ∧ Ext' s.ρ ρ ∧ ρ (.h1 kid tag input) ≠ none := by
  refine (Tri.peek s).bind ?_
  rintro _ s₁ ⟨rfl, e₁⟩
  refine (Tri.bet (e₁ ▸ V.x s.ρ nX kid tag input (h.cardX kid tag))).bind ?_
  rintro _ s₂ ⟨e₂, hφ⟩
  refine (Tri.reveal _ s₂).bind ?_
  rintro _ s₃ ⟨rfl, e₃⟩
  rw [e₂, e₁] at e₃ ⊢
  refine Tri.pure ?_
  rw [e₃]
  refine ⟨read_show h.cons rfl, ⟨h.cons.show_ _, fun k => ?_, fun k t => ?_, ?_, ?_, ?_⟩,
    ext_show (by simp), show_ne_none.2 (Or.inl rfl)⟩
  · simpa [show_ne_none] using h.cardT k
  · refine ncard_le_succ (a := input) (fun i hi => ?_) (h.cardX k t)
    rcases show_ne_none.1 hi with e | e
    · simp at e; exact Or.inl e.2.2
    · exact Or.inr e
  · simpa [show_ne_none] using h.collT
  · intro k t i i' a b hx
    by_cases hn : s.ρ (.h1 kid tag input) = none
    · replace a := show_ne_none.1 a; replace b := show_ne_none.1 b
      rcases a with a | a <;> rcases b with b | b
      · simp at a b; rw [a.2.2, b.2.2]
      · simp at a; obtain ⟨rfl, rfl, rfl⟩ := a; exact absurd ⟨hn, i', b, hx⟩ hφ
      · simp at b; obtain ⟨rfl, rfl, rfl⟩ := b; exact absurd ⟨hn, i, a, hx.symm⟩ hφ
      · exact h.collX k t i i' a b hx
    · have key : ∀ i, show_ s.ρ ω {.h1 kid tag input} (.h1 k t i) ≠ none →
          s.ρ (.h1 k t i) ≠ none :=
        fun t a => (show_ne_none.1 a).elim (fun a => Set.mem_singleton_iff.1 a ▸ hn) id
      exact h.collX k t i i' (key _ a) (key _ b) hx
  · intro k t i F x a b c
    exact h.j2 k t i F x (by simpa [show_ne_none] using a) b (show_sym_none c)

/-- Revealing an `h2` entry that is not the correct one for a hidden symbol. -/
theorem RI.show_h2 (h : RI ω ρ nT nX) {kid tag input F}
    (hF : ∀ x, S.H.toH (ω (.ht kid tag)) = some x →
      ρ (.sym (x, S.H.toX (ω (.h1 kid tag input)))) = none →
      ((ω (.sym (x, S.H.toX (ω (.h1 kid tag input)))) : S.P.Mu) : S.P.F) ≠ F) :
    RI ω (show_ ρ ω {.h2 kid tag input F}) nT nX := by
  refine ⟨h.cons.show_ _, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show_ne_none] using h.cardT
  · simpa [show_ne_none] using h.cardX
  · simpa [show_ne_none] using h.collT
  · simpa [show_ne_none] using h.collX
  · intro k t i F' x a b c
    rcases show_ne_none.1 a with a | a
    · simp at a; obtain ⟨rfl, rfl, rfl, rfl⟩ := a; exact hF x b (show_sym_none c)
    · exact h.j2 k t i F' x a b (show_sym_none c)

theorem RI.show_sym (h : RI ω ρ nT nX) {A : Set S.J} (hA : ∀ j ∈ A, ∃ q, j = .sym q) :
    RI ω (show_ ρ ω A) nT nX := by
  have key : ∀ j, (∀ q, j ≠ .sym q) → show_ ρ ω A j = ρ j := fun j hj => by
    unfold show_; rw [if_neg]; intro e; obtain ⟨q, e⟩ := hA j e; exact hj q e
  refine ⟨h.cons.show_ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp only [key (.ht _ _) (by simp)]; exact h.cardT k
  · intro k t; simp only [key (.h1 _ _ _) (by simp)]; exact h.cardX k t
  · intro k t t'; simp only [key (.ht _ _) (by simp)]; exact h.collT k t t'
  · intro k t i i'; simp only [key (.h1 _ _ _) (by simp)]; exact h.collX k t i i'
  · intro k t i F x a b c
    rw [key _ (by simp)] at a
    exact h.j2 k t i F x a b (show_sym_none c)

theorem tri_h2I (V : ValidBets S ε₁ εT) {s : BS S.JM} {n : ℕ} (h : RI ω s.ρ n n)
    (kid tag input F) :
    Tri ω (h2I ε₁ εT n kid tag input F) s fun r ρ => r = ω (.h2 kid tag input F) ∧
      RI ω ρ (n + 1) (n + 1) ∧ Ext' s.ρ ρ := by
  refine (tri_revT V h kid tag).bind ?_
  rintro _ s₁ ⟨rfl, h₁, x₁, -⟩
  refine (tri_revX V h₁ kid tag input).bind ?_
  rintro _ s₂ ⟨rfl, h₂, x₂, -⟩
  refine (Tri.peek s₂).bind ?_
  rintro _ s₃ ⟨rfl, e₃⟩
  refine (Tri.bet (e₃ ▸ V.h2 s₂.ρ _ _ F)).bind ?_
  rintro _ s₄ ⟨e₄, hφ⟩
  refine (Tri.reveal _ s₄).bind ?_
  rintro _ s₅ ⟨rfl, e₅⟩
  rw [e₄, e₃] at e₅ ⊢
  refine Tri.pure ?_
  rw [e₅]
  exact ⟨read_show h₂.cons rfl, h₂.show_h2 fun x a b c => hφ ⟨x, a, b, c⟩,
    (x₁.trans x₂).trans (ext_show (by simp))⟩

/-- The tag hash, the hash of `input` and the symbol at the point that they determine are revealed. -/
def Known (ω : S.Ω) (ρ : Part S.JM) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) : Prop :=
  ρ (.ht kid tag) ≠ none ∧ ρ (.h1 kid tag input) ≠ none ∧ ∃ h, S.H.toH (ω (.ht kid tag)) = some h ∧
    ρ (.sym (h, S.H.toX (ω (.h1 kid tag input)))) ≠ none

theorem Known.ext {ρ' kid tag input} (h : Known ω ρ kid tag input) (e : Ext' ρ ρ') :
    Known ω ρ' kid tag input :=
  ⟨e.1 _ h.1, e.1 _ h.2.1, h.2.2.imp fun _ a => ⟨a.1, e.1 _ a.2⟩⟩

theorem tri_checkI (V : ValidBets S ε₁ εT) {s : BS S.JM} {n : ℕ} (h : RI ω s.ρ n n)
    (kid tag input out) :
    Tri ω (checkI ε₁ εT n kid tag input out) s fun r ρ => r = checkR ω kid tag input out ∧
      RI ω ρ (n + 1) (n + 1) ∧ Ext' s.ρ ρ ∧ (r = true → Known ω ρ kid tag input) := by
  refine (tri_revT V h kid tag).bind ?_
  rintro _ s₁ ⟨rfl, h₁, x₁, k₁⟩
  unfold checkR
  cases hh : S.H.toH (ω (.ht kid tag)) with
  | none => exact Tri.pure ⟨rfl, h₁.mono le_rfl (Nat.le_succ _), x₁, by simp⟩
  | some x =>
    refine (tri_revX V h₁ kid tag input).bind ?_
    rintro _ s₂ ⟨rfl, h₂, x₂, k₂⟩
    refine (Tri.peek s₂).bind ?_
    rintro _ s₃ ⟨rfl, e₃⟩
    cases hs : s₂.ρ (.sym (x, S.H.toX (ω (.h1 kid tag input)))) with
    | some F =>
      obtain rfl := h₂.cons _ _ hs
      refine (Tri.reveal _ s₃).bind ?_
      rintro _ s₄ ⟨rfl, e₄⟩
      rw [e₃] at e₄ ⊢
      refine Tri.pure ?_
      rw [e₄, read_show h₂.cons (Set.mem_singleton _)]
      have xe := ext_show (ρ := s₂.ρ) (ω := ω) (j := .h2 kid tag input
        (ω (.sym (x, S.H.toX (ω (.h1 kid tag input)))) : S.P.Mu)) (by simp)
      refine ⟨rfl, h₂.show_h2 fun y a b => ?_, (x₁.trans x₂).trans xe, fun _ => ?_⟩
      · rw [hh] at a; cases a; simp [hs] at b
      · exact Known.ext ⟨x₂.1 _ k₁, k₂, x, hh, by simp [hs]⟩ xe
    | none =>
      refine (Tri.bet (e₃ ▸ V.check s₂.ρ kid tag input out _ _ hs)).bind ?_
      rintro _ s₄ ⟨e₄, hφ⟩
      refine Tri.pure ?_
      rw [e₄, e₃]
      refine ⟨?_, h₂, x₁.trans x₂, by simp⟩
      symm; rw [decide_eq_false_iff_not]
      rintro ⟨-, e⟩
      refine hφ ⟨?_, e⟩
      by_contra c
      exact h₂.j2 kid tag input _ x c hh hs rfl

end Sylvanite.Suite
