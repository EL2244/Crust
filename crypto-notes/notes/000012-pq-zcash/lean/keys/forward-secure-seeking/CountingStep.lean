import Mathlib
/-! The counting step of the oracle bound. K is any map from root lists to called sets. -/
open Classical
namespace RootCount
variable {X : Type*}

inductive Roots (T : ℕ) (P : ℕ → Set X) (K : List (ℕ × X) → Set X) (fst : ℕ → Set X → X → Prop) (e : ℕ) :
    List (ℕ × X) → Prop
  | nil : Roots T P K fst e []
  | cons {l : List (ℕ × X)} {t : ℕ} {x : X} : Roots T P K fst e l → e ≤ t → t < T →
      fst t (P e \ K l) x → Roots T P K fst e ((t, x) :: l)

def J (T : ℕ) (P : ℕ → Set X) (a : ℕ) : Set X := {x | ∃ e, a ≤ e ∧ e < T ∧ x ∈ P e}

theorem J_mono (T : ℕ) (P : ℕ → Set X) {a b : ℕ} (h : a ≤ b) {x : X} (hx : x ∈ J T P b) : x ∈ J T P a := by
  obtain ⟨e, h1, h2, h3⟩ := hx
  exact ⟨e, le_trans h h1, h2, h3⟩

theorem step (T p h : ℕ) (W : ℕ → Finset X) (Y P : ℕ → Set X) (K : List (ℕ × X) → Set X)
    (fst : ℕ → Set X → X → Prop)
    (f1 : ∀ t S y, y ∈ W t → y ∈ S → ∃ x, fst t S x) (f2 : ∀ t S x, fst t S x → x ∈ W t ∧ x ∈ S)
    (hW : ∀ t, t < T → (W t).card ≤ h)
    (hm : ∀ e t, e ≤ t → t < T → ∃ y, y ∈ Y t ∧ y ∈ W t ∧ y ∈ P e)
    (notV : ∀ e l t, Roots T P K fst e l → l.length ≤ p → t < T → (∀ r ∈ l, r.2 ∈ J T P (t + 1)) →
      ∀ y, y ∈ Y t → y ∉ K l)
    (hT : (p + h).choose h ≤ T) :
    ∃ e l, e < T ∧ Roots T P K fst e l ∧ l.length = p + 1 := by
  have ex : ∀ e l t b, Roots T P K fst e l → l.length ≤ p → e ≤ t → t < b → b ≤ T →
      (∀ r ∈ l, r.2 ∈ J T P b) → ∃ x, fst t (P e \ K l) x := by
    intro e l t b hr hl het htb hb hJ
    obtain ⟨y, y1, y2, y3⟩ := hm e t het (by omega)
    exact f1 t _ y y2 ⟨y3, notV e l t hr hl (by omega) (fun r hr' => J_mono T P (by omega) (hJ r hr')) y y1⟩
  have key : ∀ i g a b j, j + i = p → b ≤ T → a + (i + g).choose g ≤ b →
      (∀ e, a ≤ e → e < b → ∃ l, Roots T P K fst e l ∧ l.length = j ∧ ∀ r ∈ l, r.2 ∈ J T P b) →
      (∀ t, a ≤ t → t < b → ((W t).filter (fun x => x ∈ J T P a)).card ≤ g) →
      ∃ e l, e < T ∧ Roots T P K fst e l ∧ l.length = p + 1 := by
    intro i
    induction i with
    | zero =>
      intro g a b j hj hb hab hr _
      simp at hab
      obtain ⟨l, l1, l2, l3⟩ := hr a le_rfl (by omega)
      obtain ⟨x, hx⟩ := ex a l a b l1 (by omega) le_rfl (by omega) hb l3
      exact ⟨a, (a, x) :: l, by omega, Roots.cons l1 le_rfl (by omega) hx, by simp; omega⟩
    | succ i ihi =>
      intro g
      induction g with
      | zero =>
        intro a b j hj hb hab hr hg
        simp at hab
        obtain ⟨l, l1, l2, l3⟩ := hr a le_rfl (by omega)
        obtain ⟨x, hx⟩ := ex a l a b l1 (by omega) le_rfl (by omega) hb l3
        obtain ⟨x1, x2⟩ := f2 _ _ _ hx
        have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp (hg a le_rfl (by omega)))
        have : x ∈ (W a).filter (fun x => x ∈ J T P a) :=
          Finset.mem_filter.mpr ⟨x1, a, le_rfl, by omega, x2.1⟩
        rw [h0] at this
        simp at this
      | succ g ihg =>
        intro a b j hj hb hab hr hg
        have hsum : (i + 1 + (g + 1)).choose (g + 1) = (i + 1 + g).choose g + (i + (g + 1)).choose (g + 1) := by
          have e1 : i + 1 + (g + 1) = (i + 1 + g) + 1 := by ring
          have e2 : i + (g + 1) = i + 1 + g := by ring
          rw [e1, e2, Nat.choose_succ_succ]
        rw [hsum] at hab
        generalize hL : (i + (g + 1)).choose (g + 1) = L at hab
        by_cases hc : ∀ e, a ≤ e → e < a + L →
            ∃ l, Roots T P K fst e l ∧ l.length = j + 1 ∧ ∀ r ∈ l, r.2 ∈ J T P (a + L)
        · exact ihi (g + 1) a (a + L) (j + 1) (by omega) (by omega) (by omega) hc
            (fun t h1 h2 => hg t h1 (by omega))
        · have hc' : ∃ e, a ≤ e ∧ e < a + L ∧
              ¬ ∃ l, Roots T P K fst e l ∧ l.length = j + 1 ∧ ∀ r ∈ l, r.2 ∈ J T P (a + L) := by
            by_contra hne
            apply hc
            intro e h1 h2
            by_contra hx
            exact hne ⟨e, h1, h2, hx⟩
          obtain ⟨e0, h1, h2, hno⟩ := hc'
          obtain ⟨l, l1, l2, l3⟩ := hr e0 h1 (by omega)
          refine ihg (a + L) b j hj hb (by omega) (fun e h3 h4 => hr e (by omega) h4) ?_
          intro t h3 h4
          obtain ⟨x, hx⟩ := ex e0 l t b l1 (by omega) (by omega) h4 hb l3
          obtain ⟨x1, x2⟩ := f2 _ _ _ hx
          have hxn : x ∉ J T P (a + L) := by
            intro hxJ
            apply hno
            refine ⟨(t, x) :: l, Roots.cons l1 (by omega) (by omega) hx, by simp [l2], ?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact hxJ
            · exact J_mono T P (by omega) (l3 r hr')
          have hlt : ((W t).filter (fun x => x ∈ J T P (a + L))).card <
              ((W t).filter (fun x => x ∈ J T P a)).card := by
            apply Finset.card_lt_card
            refine ⟨?_, ?_⟩
            · intro y hy
              obtain ⟨y1, y2⟩ := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨y1, J_mono T P (by omega) y2⟩
            · intro hsub
              have : x ∈ (W t).filter (fun x => x ∈ J T P a) :=
                Finset.mem_filter.mpr ⟨x1, e0, h1, by omega, x2.1⟩
              exact hxn (Finset.mem_filter.mp (hsub this)).2
          have := hg t (by omega) h4
          omega
  exact key p h 0 T 0 (by omega) le_rfl (by omega)
    (fun e _ _ => ⟨[], Roots.nil, rfl, by simp⟩)
    (fun t _ h2 => (Finset.card_filter_le _ _).trans (hW t h2))

end RootCount
#print axioms RootCount.step
