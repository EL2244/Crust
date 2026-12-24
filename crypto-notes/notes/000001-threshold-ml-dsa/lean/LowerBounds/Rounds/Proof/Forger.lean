import LowerBounds.Rounds.Proof.Omitted
/-! The birthday forger: what it computes, and the events on which it wins. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {Ω V M W Y C Z Cl : Type} {S : Scheme Ω V M W Y C Z} {K L m m' : ℕ}
  (Λ : Lister S K L) (T : Convert V W C Z Cl) (μ : Fin m → M) (μ' : Fin m' → M)

theorem Convert.Moves.cls_ne {T : Convert V W C Z Cl} {F : Format W Y C Z} {v : V} {o : Option (Y × Z)} {w : W}
    (h : T.Moves F v o w) : T.cls v w ≠ none := by
  obtain ⟨_, _, _, -, h, -⟩ := h
  simp [h]

/-- The list of request `i`. -/
def listOf (ω : Ω) (H : M → W → Y) (i : Fin m) : List (W × Y) := (Λ.prog (S.view ω) (μ i)).run (H (μ i))
variable (S) in
/-- A target with class `π₀` and row `R` meets the list `l`. -/
def Hit (ω : Ω) (l : List (W × Y)) (π₀ : Cl) (R : W → Y) : Prop :=
  T.Meets (S.fmt (S.view ω)) (S.view ω) l π₀ (R (T.target (S.view ω) π₀))
/-- The session of request `i` ends on its list, at the point `w` of class `π₀`, and its signature moves. -/
def Good (ω : Ω) (H : M → W → Y) (i : Fin m) (w : W) (π₀ : Cl) : Prop :=
  (S.fmt (S.view ω)).Lands (H (μ i)) (S.session ω (μ i) (H (μ i))) w ∧ T.cls (S.view ω) w = some π₀ ∧
    (w, H (μ i) w) ∈ listOf Λ μ ω H i ∧
    T.Moves (S.fmt (S.view ω)) (S.view ω) (S.session ω (μ i) (H (μ i))) w
variable (S) in
/-- The challenge that a target needs for a signature of request `i` at `w`. -/
def need (ω : Ω) (H : M → W → Y) (i : Fin m) (w : W) : C :=
  T.φ (S.view ω) w ((S.fmt (S.view ω)).chal (H (μ i) w))
/-- The forger wins through target `u` and request `i`. -/
def Through (π : Fin m' → Cl) (ω : Ω) (H : M → W → Y) (u : Fin m') (i : Fin m) : Prop :=
  (∃ w, Good Λ T μ ω H i w (π u) ∧
    need S T μ ω H i w = (S.fmt (S.view ω)).chal (H (μ' u) (T.target (S.view ω) (π u)))) ∧
  (∀ u' < u, ∀ i', ¬Hit S T ω (listOf Λ μ ω H i') (π u') (H (μ' u'))) ∧
  ∀ i' < i, ¬Hit S T ω (listOf Λ μ ω H i') (π u) (H (μ' u))

theorem Through.hit {π : Fin m' → Cl} {ω : Ω} {H : M → W → Y} {u : Fin m'} {i : Fin m}
    (h : Through Λ T μ μ' π ω H u i) : Hit S T ω (listOf Λ μ ω H i) (π u) (H (μ' u)) := by
  obtain ⟨⟨w, hg, hn⟩, -, -⟩ := h
  exact ⟨(w, H (μ i) w), hg.2.2.1, hg.2.1, hn⟩

theorem Through.unique {π : Fin m' → Cl} {ω : Ω} {H : M → W → Y} {u u' : Fin m'} {i i' : Fin m}
    (h : Through Λ T μ μ' π ω H u i) (h' : Through Λ T μ μ' π ω H u' i') : (u, i) = (u', i') := by
  have hu : u = u' := by
    rcases lt_trichotomy u u' with hlt | heq | hlt
    · exact absurd h.hit (h'.2.1 u hlt i)
    · exact heq
    · exact absurd h'.hit (h.2.1 u' hlt i')
  subst hu
  rcases lt_trichotomy i i' with hlt | heq | hlt
  · exact absurd h.hit (h'.2.2 i hlt)
  · rw [heq]
  · exact absurd h'.hit (h.2.2 i' hlt)

theorem pick_run {π : Fin m' → Cl} {ω : Ω} {H : M → W → Y} {u : Fin m'} {i : Fin m}
    (h : Through Λ T μ μ' π ω H u i) : ((birthday Λ T μ μ' π).pick (S.view ω)).run (uncurry H) =
      some (μ i, μ' u, H (μ' u) (T.target (S.view ω) (π u))) := by
  have hmin : (univ.filter fun p : Fin m' ×ₗ Fin m => Hit S T ω (listOf Λ μ ω H (ofLex p).2)
      (π (ofLex p).1) (H (μ' (ofLex p).1))).min = (toLex (u, i) : Fin m' ×ₗ Fin m) := by
    refine le_antisymm (Finset.min_le (mem_filter.2 ⟨mem_univ _, h.hit⟩)) (Finset.le_min fun b hb => ?_)
    have hb := (mem_filter.1 hb).2
    rw [WithTop.coe_le_coe, Prod.Lex.le_iff]
    rcases lt_trichotomy u (ofLex b).1 with hlt | heq | hlt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, not_lt.1 fun hlt => h.2.2 _ hlt ?_⟩
      rw [heq]; exact hb
    · exact absurd hb (h.2.1 _ hlt _)
  simp only [birthday, Tree.run_bind, Tree.run_map, Tree.run_all, Tree.run_relabel, Tree.run]
  have e : (univ.filter fun p : Fin m' ×ₗ Fin m => T.Meets (S.fmt (S.view ω)) (S.view ω)
      ((Λ.prog (S.view ω) (μ (ofLex p).2)).run (uncurry H ∘ fun x => (μ (ofLex p).2, x)))
      (π (ofLex p).1) (uncurry H (μ' (ofLex p).1, T.target (S.view ω) (π (ofLex p).1)))).min =
      (toLex (u, i) : Fin m' ×ₗ Fin m) := hmin
  rw [e]
  rfl

theorem Through.wins (hinj : Injective (Sum.elim μ μ')) {π : Fin m' → Cl} {ω : Ω} {H : M → W → Y} {u : Fin m'}
    {i : Fin m} (h : Through Λ T μ μ' π ω H u i) : S.Wins (birthday Λ T μ μ' π) ω H := by
  have hp := pick_run Λ T μ μ' h
  obtain ⟨⟨w, ⟨⟨z, ho, -⟩, hcls, -, π₁, y, z₁, hs, hc₁, hm⟩, hn⟩, -, -⟩ := h
  rw [ho] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  obtain rfl : π₁ = π u := Option.some.inj (hc₁.symm.trans hcls)
  refine ⟨μ i, _, _, hp, ho, fun e => ?_, T.target (S.view ω) (π u), _, rfl, ?_⟩
  · exact absurd (hinj (a₁ := .inr u) (a₂ := .inl i) e) (by simp)
  · rw [need] at hn
    rw [hn] at hm
    exact hm

theorem pick_calls (π : Fin m' → Cl) (ω : Ω) (H : M × W → Y) :
    (((birthday Λ T μ μ' π).pick (S.view ω)).tr H).length ≤ m * L + m' := by
  simp only [birthday, Tree.tr_bind, Tree.tr_map, Tree.tr_all, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, comp_apply, Tree.tr_relabel, List.length_map, Tree.tr, List.length_cons,
    List.length_nil]
  refine add_le_add ?_ (by simp)
  calc _ ≤ ∑ _i : Fin m, L := sum_le_sum fun i _ => Λ.calls ω _ _
    _ = m * L := by simp

end LowerBounds.Rounds
