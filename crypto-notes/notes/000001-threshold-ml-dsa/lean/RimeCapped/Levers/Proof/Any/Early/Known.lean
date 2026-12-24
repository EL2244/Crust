import RimeCapped.Levers.Proof.Any.Early.Hosts
/-! # What the observations so far say of the cell of an armed attempt -/
noncomputable section
namespace RimeCapped.Levers.Any.Early
open Classical Finset Function Common Levers.Row Any.Box
open RimeCapped.Early (pmf_map pmf_pure Beneath after)
open RimeCapped.Any (Outcomes Planned after_read after_apart map_given)
open scoped ENNReal
variable {G : Sharing} (e : ℝ) (N : ℕ → Place → ℝ) (A : Mat) (k : ℝ≥0∞) (m : Name G) (x : Arm G) (u : Centre) (K : Fin (x.h + 1) → G.ρ.Index)

abbrev Status (G : Sharing) := Option (Option (G.ρ.Places × Vec 6 ℤ))
/-- The vector and the planned outcomes of all members. -/
def view (b : Hid G) : Pair × Outcomes (x.h + 1) := (b.1, fun l => b.2.bind fun p => p.2 (x.members m l))
/-- The plan lies on the set I, and each entry that was read and kept on I has its value. -/
def OnSet (F : Fin (x.h + 1) → Status G) (P : PMF (Hid G)) (I : G.ρ.Places) : Prop := (∀ b ∈ P.support, ∃ p, b.2 = some (I, p)) ∧
  ∃ Q, Planned k (P.map (view m x)) Q (summedLaw e A x.h x.t u K I) ∧
    ∀ l, (F l = none → Q l = idealFiner (K l) I) ∧ ∀ r, F l = some (some (I, r)) → Q l = pure (some r)
/-- P is the law of the cell of the attempt m, armed with x, at the centre u and the indices K. F gives the refinements of the members so far, and R says
that m has responded. Either no member has refined, or a first member has fixed the set of the plan, or no later step reads the cell. -/
def Known (F : Fin (x.h + 1) → Status G) (R : Prop) (P : PMF (Hid G)) : Prop :=
  ((∀ l, F l = none) ∧ P = (drawn e N A x.h (x.t + ∑ l : Fin x.h, point (K l.succ)) u (K 0)).map (·, none)) ∨
  (∃ I, OnSet e A k m x u K F P I ∧ ∃ l, ∃ a : Option (Vec 6 ℤ), F l = some (a.map (I, ·))) ∨ ((∀ l, F l ≠ none) ∧ R)
/-- The outcome of the member l on the set I and the new cell, from the law P of the cell. -/
def reading (l : Fin (x.h + 1)) (I : G.ρ.Places) (P : PMF (Hid G)) : PMF (Option (Vec 6 ℤ) × Hid G) := P.bind fun b =>
  (if b.2 = none then (fun o => (b.1, some (planOf m x I o))) <$> joint (x.h + 1) e u K b.1 I else pure b).bind fun b =>
    (·, b) <$> (b.2.filter (·.1 = I)).elim (idealFiner (K l) I) fun plan => pure (plan.2 (x.members m l))
variable {e N A k m x u K} {F : Fin (x.h + 1) → Status G} {R R' : Prop} {P : PMF (Hid G)} {I : G.ρ.Places} {l : Fin (x.h + 1)}

theorem Known.mono (h : Known e N A k m x u K F R P) (r : R → R') : Known e N A k m x u K F R' P := h.imp_right (.imp_right (.imp_right r))
theorem view_planOf (inj : Injective (x.members m)) (z : Pair) (o : Outcomes (x.h + 1)) : view m x (z, some (planOf m x I o)) = (z, o) := by
  refine Prod.ext rfl (funext fun l => ?_)
  have : (List.finRange _).find? (x.members m · = x.members m l) = some l := by
    rcases h : (List.finRange _).find? (x.members m · = x.members m l) with _ | l'
    · simpa using List.find?_eq_none.1 h l (List.mem_finRange l)
    · exact congrArg some (inj (by simpa using List.find?_some h))
  simp [view, planOf, this]
/-- A member reads its entry of the plan. -/
theorem OnSet.read (h : OnSet e A k m x u K F P I) (hl : F l = none) :
    Beneath k 0 (P.map fun b => (view m x b).2 l) (idealFiner (K l) I) ∧ ∀ a ∈ (P.map fun b => (view m x b).2 l).support,
      OnSet e A k m x u K (update F l (some (a.map (I, ·)))) (given P fun b => (view m x b).2 l = a) I := by
  obtain ⟨h1, Q, h2, h3⟩ := h
  refine ⟨by simpa only [PMF.map_comp, comp_def, (h3 l).1 hl] using h2.reply l, fun a ha => ⟨fun b hb => h1 b (support_given_subset hb), update Q l (pure a),
    map_given P (view m x) (·.2 l) ha ▸ h2.read l (by rwa [PMF.map_comp]), fun l' => ?_⟩⟩
  by_cases c : l' = l
  · subst c
    simp only [update_self]
    refine ⟨fun h => (nomatch h), fun r h => ?_⟩
    obtain ⟨_, rfl, h'⟩ := Option.map_eq_some_iff.1 (Option.some.inj h)
    rw [(Prod.mk.inj h').2]
  · simpa only [update_of_ne c] using h3 l'
theorem reading_on (h : ∀ b ∈ P.support, ∃ p, b.2 = some (I, p)) : (P.bind fun b =>
    (·, b) <$> (b.2.filter (·.1 = I)).elim (idealFiner (K l) I) fun plan => pure (plan.2 (x.members m l))) = P.map fun b => ((view m x b).2 l, b) := by
  refine bind_congr_support _ fun b hb => ?_
  obtain ⟨p, hp⟩ := h b hb
  simp [hp, view, pmf_map, pmf_pure, PMF.pure_map, Option.filter_some]
theorem Known.refine {e₁ : ℝ} (r : Reads e N A G e₁ k) (one : 1 ≤ k) (hx : x.h < most G) (inj : Injective (x.members m))
    (h : Known e N A k m x u K F R P) (hl : F l = none) (I : G.ρ.Places) :
    Beneath k 0 ((reading e m x u K l I P).map Prod.fst) (idealFiner (K l) I) ∧ ∀ a ∈ ((reading e m x u K l I P).map Prod.fst).support,
      Known e N A k m x u K (update F l (some (a.map (I, ·)))) R (after (reading e m x u K l I P) a) := by
  have key {P' : PMF (Hid G)} (h : OnSet e A k m x u K F P' I) (e' : reading e m x u K l I P = P'.map fun b => ((view m x b).2 l, b)) :
      Beneath k 0 ((reading e m x u K l I P).map Prod.fst) (idealFiner (K l) I) ∧ ∀ a ∈ ((reading e m x u K l I P).map Prod.fst).support,
        Known e N A k m x u K (update F l (some (a.map (I, ·)))) R (after (reading e m x u K l I P) a) := by
    rw [e', PMF.map_comp]
    exact ⟨(h.read hl).1, fun a ha => .inr (.inl ⟨I, after_read P' _ ha ▸ (h.read hl).2 a ha, l, a, update_self ..⟩)⟩
  rcases h with ⟨h1, rfl⟩ | ⟨I', h1, l', a', h2⟩ | h
  · set Y := drawn e N A x.h (x.t + ∑ l : Fin x.h, point (K l.succ)) u (K 0)
    have s : ∀ b ∈ (Y.bind fun z => (fun o => ((z, some (planOf m x I o)) : Hid G)) <$> joint (x.h + 1) e u K z I).support, ∃ p, b.2 = some (I, p) := by
      intro b hb
      obtain ⟨z, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact ⟨_, rfl⟩
    refine key ⟨s, _, ?_, fun l => ⟨fun _ => rfl, fun r h => nomatch (h1 l).symm.trans h⟩⟩ ?_
    · convert r.planned x.h hx x.t u K I using 1
      simp only [PMF.map_bind, pmf_map, PMF.map_comp, comp_def, view_planOf inj, Y]
    · rw [← reading_on (K := K) s, reading, PMF.bind_map, PMF.bind_bind]
      simp only [comp_def, if_true]
  · have plain : reading e m x u K l I P = P.bind fun b =>
        (·, b) <$> (b.2.filter (·.1 = I)).elim (idealFiner (K l) I) fun plan => pure (plan.2 (x.members m l)) := bind_congr_support _ fun b hb => by
      obtain ⟨p, hp⟩ := h1.1 b hb
      rw [if_neg (by simp [hp]), pmf_pure, PMF.pure_bind]
    have ne : l' ≠ l := fun c => nomatch (c ▸ h2).symm.trans hl
    by_cases c : I' = I
    · subst c; exact key h1 (plain.trans (reading_on h1.1))
    have apart : reading e m x u K l I P = P.bind fun b => (·, b) <$> idealFiner (K l) I := plain.trans (bind_congr_support _ fun b hb => by
      obtain ⟨p, hp⟩ := h1.1 b hb
      simp [hp, c, Option.filter_some])
    have fst : (reading e m x u K l I P).map Prod.fst = idealFiner (K l) I := apart ▸ ext_mean fun φ => by simp
    rw [fst]
    refine ⟨(Beneath.of_eq rfl).mono one le_rfl, fun a ha => .inr (.inl ⟨I', ?_, l', a', by rwa [update_of_ne ne]⟩)⟩
    rw [apart, after_apart _ _ ha]
    obtain ⟨h3, Q, h4, h5⟩ := h1
    refine ⟨h3, Q, h4, fun j => ?_⟩
    by_cases d : j = l
    · subst d
      simp only [update_self]
      refine ⟨fun h => (nomatch h), fun r h => ?_⟩
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 (Option.some.inj h)
      exact absurd (Prod.mk.inj h).1.symm c
    · simpa only [update_of_ne d] using h5 j
  · exact absurd hl (h.1 l)
/-- If all members kept on one set, the refined vector has the law of the late box. -/
theorem Known.respond (h : Known e N A k m x u K F R P) (hR : ¬ R) {r : Fin (x.h + 1) → Vec 6 ℤ} (hF : ∀ l, F l = some (some (I, r l))) :
    P.map (fun b => (b.1.1, b.1.2 + ∑ l, r l)) = summedLaw e A x.h x.t u K I (∑ l, r l) := by
  rcases h with ⟨h1, -⟩ | ⟨I', ⟨-, Q, h1, h2⟩, l, a, h3⟩ | h
  · exact nomatch (h1 0).symm.trans (hF 0)
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 (Option.some.inj (h3.symm.trans (hF l)))
    obtain rfl := (Prod.mk.inj h).1
    rw [← h1.done fun l => (h2 l).2 _ (hF l), PMF.map_comp]; rfl
  · exact absurd h.2 hR
end RimeCapped.Levers.Any.Early
