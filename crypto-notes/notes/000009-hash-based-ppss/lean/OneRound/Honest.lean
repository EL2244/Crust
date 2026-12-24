import OneRound.Split

/-! An honest recovery, compared with the common experiment. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {D K Pub C C₁ C₂ : Type} [Fintype C]
variable {P : Split Y D K Pub C C₁ C₂} {q e : ℕ}

namespace Split

section
variable (P q e) (pw pw₀ : D) (u v : C × Oracle Y)

local notation "τ⋆" => P.Wstar q e pw pw₀ true u v
local notation "read₂⋆" => P.read₂ q e pw pw₀ true v (P.phase₁ q e pw u)

/-- The oracle `E ∪ U ∪ V ∪ R'`. -/
noncomputable def glue (R' : Oracle Y) : Oracle Y :=
  (P.read₁ q e pw u).piecewise u.2 ((read₂⋆).piecewise (τ⋆.E₀.fill v.2) R')

theorem glue_eq (R' : Oracle Y) : P.glue q e pw pw₀ u v R' =
    (P.read₁ q e pw u).piecewise u.2 ((read₂⋆).piecewise v.2 R') :=
  piecewise_congr _ (fun _ _ => rfl) fun x hx => by
    simp only [piecewise, Part.fill_of_notMem (E := τ⋆.E₀) (notMem_union.1 hx).2]

theorem fibre_Wstar : fibre (P.Wstar q e pw pw₀ true u) τ⋆ = P.views pw pw₀ τ⋆ := by
  ext v'
  simp only [views, mem_filter, mem_univ, true_and]
  refine Iff.trans ?_ (Finset.ext_iff.1 (Scene.fibre_history _ _ _ (fun _ => Part.agrees_fill _ _) (true, v)) _)
  simp [fibre, Wstar, Prod.ext_iff]

variable {P q e pw pw₀ u v} (R' : Oracle Y)

theorem glue_of_mem_read₂ (h : Disjoint read₂⋆ ((P.scene₁ pw).asked u \ τ⋆.E₀.dom))
    {x : X} (hx : x ∈ read₂⋆) : P.glue q e pw pw₀ u v R' x = τ⋆.E₀.fill v.2 x := by
  rw [glue_eq, P.piecewise_read₁ q e pw u _ (disjoint_left.1 h hx)]
  simp only [Part.fill, piecewise_eq_of_mem _ _ _ hx]
  rfl

/-- The two oracles of the common experiment differ only on `Q(V) \ E`. -/
theorem glue_eq_glue₁ {x : X} (hx : x ∉ (P.scene₂ pw pw₀ τ⋆.pub τ⋆.E₀).asked (true, v) \ τ⋆.E.dom) :
    P.glue q e pw pw₀ u v R' x = P.glue₁ pw u τ⋆ R' x := by
  have : (read₂⋆).piecewise (τ⋆.E₀.fill v.2) R' x = τ⋆.E.fill R' x := by
    by_cases hE : x ∈ τ⋆.E.dom
    · rw [piecewise_eq_of_mem read₂⋆ _ _ (mem_union_right _ hE)]
      exact (P.phase₂_agrees q e pw pw₀ true v _).eq_on (Part.agrees_fill _ R') hE
    · rw [piecewise_eq_of_notMem read₂⋆ _ _ (notMem_union.2 ⟨fun h => hx (mem_sdiff.2 ⟨h, hE⟩), hE⟩),
        Part.fill_of_notMem hE]
  exact congrArg (ite _ _) this

/-- An honest recovery agrees with the common experiment unless one of three events occurs. -/
theorem succeeds_of_recovers {c₁ : C₁} {c₂ : C₂} (h : P.Recovers pw (P.glue q e pw pw₀ u v R', u.1, v.1, c₁, c₂))
    (done : P.Done q e pw pw₀ τ⋆)
    (h₁ : Disjoint read₂⋆ ((P.scene₁ pw).asked u \ τ⋆.E₀.dom))
    (h₂ : Disjoint (P.asked₁ pw u τ⋆ R' c₁) ((P.scene₂ pw pw₀ τ⋆.pub τ⋆.E₀).asked (true, v) \ τ⋆.E.dom)) :
    P.Succeeds q e pw pw₀ τ⋆ u v (R', c₁, c₂) := by
  have setup := (P.setup pw u.1).run_congr (O := u.2) (O' := P.glue q e pw pw₀ u v R') fun x hx =>
    piecewise_eq_of_mem _ _ _ (mem_union_left _ hx)
  have first := (P.first pw (P.pub ((P.setup pw u.1).run u.2)) v.1).run_congr fun x hx =>
    glue_of_mem_read₂ R' h₁ (mem_union_left _ hx)
  have part₁ := Alg.run_congr _ fun x hx => glue_eq_glue₁ R' (disjoint_left.1 h₂ hx)
  simp only [Recovers, setup, first] at h
  refine ⟨done, ?_, by rwa [union_sdiff_right], ?_⟩
  · rw [← fibre_Wstar]; simp [fibre]
  · exact part₁ ▸ h

variable (P q e pw pw₀) [Fintype C₁] [Fintype C₂]

/-- The oracle of an honest recovery can be drawn in three parts. -/
theorem Pr_recovers_eq [∀ x, Nonempty (Y x)] : Pr (P.Recovers pw) = 𝔼 u : C × Oracle Y, 𝔼 v : C × Oracle Y,
    Pr fun w : Oracle Y × C₁ × C₂ => P.Recovers pw (P.glue q e pw pw₀ u v w.1, u.1, v.1, w.2) := by
  have := P.expect_redraw₁ q e pw fun w => Pr fun c => P.Recovers pw (w.1, w.2.1, w.2.2, c)
  simp only [expect_prod, Pr_prod (A := Oracle Y), Pr_prod (A := C), glue_eq] at this ⊢
  rw [this]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun c _ =>
    expect_redraw (P.stopping_read₂ q e pw pw₀ true c _) _

/-- In `W*` the common experiment, run on the views of `W*`, succeeds with probability `E* g`. -/
theorem expect_succeeds : 𝔼 u, 𝔼 v, Pr (P.Succeeds q e pw pw₀ (P.Wstar q e pw pw₀ true u v) u v) =
    𝔼 u, 𝔼 v, P.g q e pw pw₀ (P.Wstar q e pw pw₀ true u v) := by
  rw [expect_g_star]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_resample (P.Wstar q e pw pw₀ true u) fun v τ => Pr (P.Succeeds q e pw pw₀ τ u v)]
  simp only [fibre_Wstar]

end

variable [∀ x, Nonempty (Y x)] [Fintype C₁] [Fintype C₂] [Nonempty C] [Nonempty C₁] [Nonempty C₂]

theorem honest (hq : P.Queries q) (q1 : 1 ≤ q) (e1 : 1 ≤ e) (pw pw₀ : D) :
    Pr (P.Recovers pw) ≤ (𝔼 w, P.g q e pw pw₀ (P.W q e pw pw₀ pw pw w)) + 5 / e := by
  have h₁ := not_done pw pw₀ hq q1 e1 true
  have h₂ := meets_setup pw pw₀ hq q1 e1 true
  have h₃ := expect_le univ_nonempty fun u _ => meets_asked₁ pw pw₀ hq q1 e1 true u
  have h₄ := P.expect_succeeds q e pw pw₀
  have h₅ := (abs_le.1 (star pw pw₀ hq q1 e1 true)).1
  have := add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄.le)
  simp only [← expect_add_distrib] at this
  rw [P.Pr_recovers_eq q e pw pw₀]
  refine ((expect_le_expect fun u _ => expect_le_expect fun v _ => Pr_le_add ?_).trans this).trans ?_
  · intro done meets w h
    rw [not_not] at done
    refine or_iff_not_imp_left.2 fun meets₁ => succeeds_of_recovers w.1 h done ?_ ?_
    · exact not_not.1 fun hd => meets ⟨done.1, hd⟩
    · exact not_not.1 fun hd => meets₁ ⟨done, hd⟩
  · simp only [ite_true] at h₅
    ring_nf at h₅ ⊢
    linarith

end Split
end OneRound
