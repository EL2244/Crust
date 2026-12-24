import MoulinCores.Proof.Wire.FirstBoard.Screens.Blind

/-! # Blinds, screens and factors in cells of their own -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Screen
open Common Common.KeyOnly SeedEngine Finset Function Classical MoulinCores.Wire.Locks
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

def both (n : ℕ) : Run R (Twin R) := do let b₁ ← cell (.blind₁ n); let b₂ ← cell (.blind₂ n); pure (b₁, b₂)
def split : (z : Z R) → Run R (V R z)
  | .inr (.screens κ) => do let s ← cell (.screen κ); let f ← cell (.factor κ); pure (s, f)
  | .inr (.blinds n) => both n
  | z => call z
theorem split_plain (z : Z R) (h : Plain z) : split z = call z := by
  rcases z with _ | z
  · rfl
  · cases z <;> first | rfl | exact h.elim
/-- The cells that form 0 reads. -/
def Coarse (z : Z R) : Prop := Plain z ∨ (∃ κ, z = .inr (.screens κ)) ∨ ∃ n, z = .inr (.blinds n)
structure Whole (T T' : Tab (V R)) : Prop where
  plain : ∀ z, Plain z → T z = T' z
  screen : ∀ κ, T' (.inl (.inr (.screen κ))) = (T (.inr (.screens κ))).map (·.1)
  factor : ∀ κ, T' (.inl (.inr (.factor κ))) = (T (.inr (.screens κ))).map (·.2)
  blind₁ : ∀ n, T' (.inl (.inr (.blind₁ n))) = (T (.inr (.blinds n))).map (·.1)
  blind₂ : ∀ n, T' (.inl (.inr (.blind₂ n))) = (T (.inr (.blinds n))).map (·.2)
theorem unif_eq {A : Type} [i : Fintype A] [Nonempty A] (j : Fintype A) : @unif A j _ = unif A := by cases Subsingleton.elim i j; rfl
theorem whole_step (z : Z R) (T T' : Tab (V R)) (hz : Coarse z) (h : Whole T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Whole r.2 r'.2) 1 0 (ro (ν R) z T) (lawWith (ro (ν R)) (split z) T') := by
  rcases hz with hz | ⟨κ, rfl⟩ | ⟨n, rfl⟩
  · rw [split_plain z hz, lawWith_call, Pads.ro_eq, Pads.ro_eq, h.plain z hz]
    have ne {y : Z R} (hy : ¬ Plain y) : y ≠ z := by rintro rfl; exact hy hz
    refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun κ => ?_, fun κ => ?_, fun κ => ?_, fun κ => ?_⟩
    · by_cases e : y = z
      · subst e; simp
      · dsimp only [Function.comp]; rw [update_of_ne e, update_of_ne e, h.plain y hy]
    all_goals dsimp only [Function.comp]; rw [update_of_ne (ne id), update_of_ne (ne id)]
    exacts [h.screen κ, h.factor κ, h.blind₁ κ, h.blind₂ κ]
  · have a := h.screen κ; have b := h.factor κ
    simp only [split, cell, lawWith_seq, lawWith_call, lawWith_pure]
    rcases k : T (.inr (.screens κ)) with _ | w
    · rw [k] at a b
      rw [ro_none _ k, ro_none _ a, PMF.bind_map, show ν R (.inr (.screens κ)) = unif (Twin R × (p.Party → Twin R)) from unif_eq _, unif_prod,
        PMF.map_bind]
      refine coupled_binds _ fun s _ => ?_
      rw [Function.comp, ro_none _ ((update_of_ne (by simp) _ _).trans b), PMF.bind_map, PMF.map_comp]
      refine coupled_binds (unif (p.Party → Twin R)) fun f _ => Coupled.pure ⟨rfl, fun y hy => ?_, fun κ' => ?_, fun κ' => ?_, fun n => ?_, fun n => ?_⟩
      · dsimp only [Function.comp]
        rw [update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), h.plain y hy]
      · by_cases e : κ' = κ
        · subst e; dsimp only [Function.comp]; rw [update_of_ne (by simp), update_self, update_self]; rfl
        · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.screen]
      · by_cases e : κ' = κ
        · subst e; dsimp only [Function.comp]; rw [update_self, update_self]; rfl
        · dsimp only [Function.comp]; rw [update_of_ne (by simpa using e), update_of_ne (by simp), update_of_ne (by simpa using e), h.factor]
      · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), h.blind₁]
      · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), h.blind₂]
    · rw [k] at a b
      rw [ro_some _ k, ro_some _ a, PMF.pure_bind, ro_some _ b, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, h⟩
  · have a := h.blind₁ n; have b := h.blind₂ n
    simp only [split, both, cell, lawWith_seq, lawWith_call, lawWith_pure]
    rcases k : T (.inr (.blinds n)) with _ | w
    · rw [k] at a b
      rw [ro_none _ k, ro_none _ a, PMF.bind_map, show ν R (.inr (.blinds n)) = unif (R.Λ .mask × R.Λ .pass) from unif_eq _, unif_prod,
        PMF.map_bind]
      refine coupled_binds _ fun s _ => ?_
      rw [Function.comp, ro_none _ ((update_of_ne (by simp) _ _).trans b), PMF.bind_map, PMF.map_comp]
      refine coupled_binds (unif (R.Λ .pass)) fun f _ => Coupled.pure ⟨rfl, fun y hy => ?_, fun n => ?_, fun n => ?_, fun κ' => ?_, fun κ' => ?_⟩
      · dsimp only [Function.comp]
        rw [update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), h.plain y hy]
      · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), h.screen]
      · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), h.factor]
      · by_cases e : κ' = n
        · subst e; dsimp only [Function.comp]; rw [update_of_ne (by simp), update_self, update_self]; rfl
        · dsimp only [Function.comp]; rw [update_of_ne (by simp), update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.blind₁]
      · by_cases e : κ' = n
        · subst e; dsimp only [Function.comp]; rw [update_self, update_self]; rfl
        · dsimp only [Function.comp]; rw [update_of_ne (by simpa using e), update_of_ne (by simp), update_of_ne (by simpa using e), h.blind₂]
    · rw [k] at a b
      rw [ro_some _ k, ro_some _ a, PMF.pure_bind, ro_some _ b, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, h⟩
theorem exact_split {k : Side R} (hk : ∀ x B, Reads Coarse (k x B)) : Exact R k fun x B => (k x B).via split := fun D => by
  refine Sim.under (Rel := fun u u' => u.1 = u'.1 ∧ Whole u.2 u'.2) ?_ ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    Prop D ind ind_le_one
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨rfl, h⟩
  refine Coupled.map ?_
  rw [lawWith_via]
  exact (run_on whole_step (hk x B) h).mono (fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩) le_rfl le_rfl

/-- The deposits and the blinds, which the last Open reads. -/
def before (J : Job R) : Run R (Products R × Twin R) := do let x ← sums panel C C' J; let b ← both J.kit.1; pure (x, b)
/-- The last Open reads the screen. -/
def openScreen : Op R := fun M j a v J => if Done C M J j (.open a v) then do
    let xb ← before panel C C' J; let s : Twin R ← cell (.screen J.kit)
    pure (xb.2 * gaps J v - s - xb.1.weigh v - rest panel C C' M J (.open a v) (p.signers J.crew) {j})
  else sample (unif (Twin R))
/-- The values of the last Answer, from the screens `s` and the factors `f`. -/
def factored (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R) (x : Products R) (s : Twin R)
    (f : p.Party → Twin R) : Ans R :=
  let r : (Label.answer a v e).Msg := rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}
  pack J (fun i => (f i * (e + s) + bare C x ξ i).1 - r.1 i) (fun i => (f i * (e + s) + bare C x ξ i).2 - r.2.1 i, response C J v - r.2.2)
/-- The last Answer reads screens and factors. -/
def innerFactor : Inn R := fun M j a v e J ξ => if Done C M J j (.answer a v e) then do
    let x ← sums panel C C' J; let s : Twin R ← cell (.screen J.kit); let f : p.Party → Twin R ← cell (.factor J.kit)
    pure (factored panel C C' M j a v e J ξ x s f)
  else (fun u => pack J u.1 u.2) <$> sample (unif (Label.answer a v e).Msg)
/-- The last Open is uniform, after reads that it ignores. -/
def openTouched : Op R := fun M j a v J =>
  if Done C M J j (.open a v) then do let _ ← before panel C C' J; sample (unif (Twin R)) else sample (unif (Twin R))

theorem to_cells : Exact R (mid panel C C' 3 0) (gen panel C C' (openScreen panel C C') (innerFactor panel C C')) := fun D => by
  rw [mid_eq _ _ _ (by omega)]
  have s (J : Job R) : Reads Coarse (sums panel C C' J) := reads_mono (reads_sums J) fun _ => .inl
  refine (exact_split (reads_gen (fun _ => .inl) (fun M j a v J => ?_) fun M j a v e J ξ => ?_) D).trans (win_blur (fun x B => ?_) D)
  · exact (reads_sample _).bind fun u => reads_ite ((s J).bind fun x => ⟨.inr (.inr ⟨_, rfl⟩), fun _ => ⟨.inr (.inl ⟨_, rfl⟩), fun _ => trivial⟩⟩)
      (reads_pure _)
  · refine (reads_sample _).bind fun u => reads_ite ((s J).bind fun x => ?_) (reads_pure _)
    rw [if_pos rfl]
    exact ⟨.inr (.inl ⟨_, rfl⟩), fun _ => trivial⟩
  · rw [via_gen split_plain]
    refine blur_gen (fun M j a v J => ?_) (fun M j a v e J ξ => ?_) x B
    · simp only [«open», openScreen, true_and]
      split_ifs
      · simp only [via_bind, via_sample, via_eq (reads_sums J) split_plain, look, via_call, via_pure, split, before, bind_assoc, pure_bind]
        exact (Blur.drop _ _).trans (Blur.right _ fun x => Blur.right _ fun b => Blur.right _ fun s => Blur.drop _ _)
      · simp only [bind_pure, via_sample]; exact .refl _
    · simp only [drawn, innerFactor, via_bind, via_sample]
      unfold inner
      by_cases d : Done C M J j (.answer a v e)
      · simp only [if_pos d, if_true, via_bind, via_eq (reads_sums J) split_plain, look, via_call, via_pure, split, bind_assoc, pure_bind]
        exact Blur.drop _ _
      · simp only [if_neg d, via_pure, bind_pure_comp]; exact .refl _
theorem from_touched : Exact R (gen panel C C' (openTouched panel C C') (drawn panel C C' 1)) (mid panel C C' 3 1) := by
  rw [mid_eq _ _ _ (by omega)]
  refine win_blur (blur_gen (fun M j a v J => ?_) fun _ _ _ _ _ _ _ => .refl _)
  rw [open_eq _ _ _ _ _ one_ne_zero, openTouched]
  split_ifs
  exacts [Blur.drop _ _, .refl _]

end MoulinCores.Wire.First.Mid.Screen
