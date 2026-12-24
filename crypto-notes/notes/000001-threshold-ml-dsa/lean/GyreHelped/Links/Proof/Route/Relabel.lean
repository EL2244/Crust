import GyreHelped.Links.Proof.Route.Place
/-! # Cells may be read at their places until the record is bad -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal

section General
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two hosts that agree until the second is bad. -/
theorem coupled_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (hh : ∀ x s t, Rel s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Bad t ∨ Rel s t) :
    Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have bad (c : Prog Q R α) {β : Type} (l : PMF β) (P : β → α × τ → Prop) (t) (hb : Bad t) :
      Coupled (fun r r' => Bad r'.2 ∨ P r r') 1 0 l (lawWith h' c t) :=
    Coupled.of_forall l fun b hb' _ => .inl (lawWith_inv (Inv := Bad) stays c hb b hb')
  induction c generalizing s t with
  | ret a => exact Coupled.pure (hs.imp id fun i => ⟨rfl, i⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    rcases hs with hb | hs
    · exact bad _ _ _ t hb
    simpa [lawWith] using (hh x s t hs).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact bad _ _ _ _ e
        · have := ih r.1 (.inr e2); rwa [e1] at this ⊢
/-- A served program, as a run under the joint host. -/
theorem lawWith_under (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (c.serve k s) t = (lawWith (under g k) c (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_lawWith_serve, mean_map]
theorem mean_lazy_serve {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (k : (x : Q) → σ → Prog Z V (R x × σ)) (c : Prog Q R α)
    (s : σ) (φ : α × σ → ℝ≥0∞) : mean (lazy ν (c.serve k s) fun _ => none) φ =
      mean (lawWith (under (ro ν) k) c (s, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  rw [lazy_eq_lawWith, mean_map]; exact mean_lawWith_serve (ro ν) k c s _ _
end General

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {cap : Cap p}
/-- A read at a place, as a host on the record and the table of game A. -/
abbrev watching (cap : Cap p) := under (ro (Far.law (p := p) (L := L) (κ := κ))) (watch cap)
theorem watching_eq (x : Own p L κ) (u : Ghost p L κ) (T : Tab Far.Out) : watching cap x (u, T) =
    (ro Far.law (u.core.place x).1 T).map fun r =>
      (cast (u.core.place x).2 r.1, u.step cap x (cast (u.core.place x).2 r.1), r.2) := by
  simp only [watching, under, watch, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem watching_bad (x : Own p L κ) (t : Ghost p L κ × Tab Far.Out) (hb : t.1.bad) : ∀ r ∈ (watching cap x t).support, r.2.1.bad := by
  intro r hr
  obtain ⟨u, T⟩ := t
  rw [watching_eq] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Ghost.bad_step hb
/-- The table of game 2 is that of game A, read at the places of the cells seen. -/
structure Routed (cap : Cap p) (T : Tab (Own.Out (p := p) (L := L) (κ := κ))) (t : Ghost p L κ × Tab Far.Out) : Prop where
  good : t.1.Good cap
  seen : ∀ x ∈ t.1.seen, T x = (t.2 (t.1.core.place x).1).map (cast (t.1.core.place x).2)
  unseen : ∀ x ∉ t.1.seen, T x = none
  onto : ∀ w, t.2 w ≠ none → ∃ x ∈ t.1.seen, (t.1.core.place x).1 = w
theorem Routed.step {T} {u : Ghost p L κ} {U} (h : Routed cap T (u, U)) (x : Own p L κ) (v : Far.Out (u.core.place x).1)
    (hb : ¬ (u.step cap x (cast (u.core.place x).2 v)).bad) {T' : Tab Own.Out} {U' : Tab Far.Out}
    (hT : T' x = some (cast (u.core.place x).2 v)) (hT' : ∀ y ≠ x, T' y = T y)
    (hU : U' (u.core.place x).1 = some v) (hU' : ∀ w ≠ (u.core.place x).1, U' w = U w) :
    Routed cap T' (u.step cap x (cast (u.core.place x).2 v), U') := by
  have same (y) (hy : y ∈ (u.step cap x (cast (u.core.place x).2 v)).seen) :
      (u.step cap x (cast (u.core.place x).2 v)).core.place y = u.core.place y :=
    Core.place_congr fun e he => Ghost.get_step hb (.inl ⟨y, List.mem_cons.2 (Ghost.mem_step.1 hy), he⟩)
  refine ⟨h.good.step hb, fun y hy => ?_, fun y hy => ?_, fun w hw => ?_⟩
  · dsimp only at hy ⊢
    rw [same y hy]
    by_cases e : y = x
    · subst e; rw [hT, hU]; rfl
    · rw [hT' y e, hU' _ fun e' => e (Core.place_inj h.good.inj e')]
      exact h.seen y ((Ghost.mem_step.1 hy).resolve_left e)
  · have hy := mt Ghost.mem_step.2 hy
    rw [hT' y fun e => hy (.inl e)]
    exact h.unseen y fun e => hy (.inr e)
  · dsimp only at hw ⊢
    by_cases e : w = (u.core.place x).1
    · have hx := (Ghost.mem_step (cap := cap) (u := u) (v := cast (u.core.place x).2 v)).2 (.inl rfl)
      exact ⟨x, hx, by rw [same x hx, e]⟩
    · rw [hU' w e] at hw
      obtain ⟨y, h1, h2⟩ := h.onto w hw
      have hy := (Ghost.mem_step (cap := cap) (x := x) (v := cast (u.core.place x).2 v)).2 (.inr h1)
      exact ⟨y, hy, by rw [same y hy, h2]⟩
theorem tied_watch (x : Own p L κ) (T) (t : Ghost p L κ × Tab Far.Out) (h : Routed cap T t) :
    Coupled (fun r r' => r'.2.1.bad ∨ r.1 = r'.1 ∧ Routed cap r.2 r'.2) 1 0 (ro Own.law x T) (watching cap x t) := by
  obtain ⟨u, U⟩ := t
  rw [watching_eq]
  cases e : U (u.core.place x).1 with
  | some v =>
    obtain ⟨y, h1, h2⟩ := h.onto (u.core.place x).1 (by dsimp only; rw [e]; simp)
    have h1 : x ∈ u.seen := Core.place_inj h.good.inj h2 ▸ h1
    have e' : T x = some (cast (u.core.place x).2 v) := by rw [h.seen x h1]; dsimp only; rw [e]; rfl
    rw [ro_some _ e, ro_some _ e', PMF.pure_map]
    exact Coupled.pure (or_iff_not_imp_left.2 fun hb => ⟨rfl, h.step x v hb e' (fun _ _ => rfl) e fun _ _ => rfl⟩)
  | none =>
    have e' : T x = none := by
      by_cases hx : x ∈ u.seen
      · rw [h.seen x hx]; dsimp only; rw [e]; rfl
      · exact h.unseen x hx
    rw [ro_none _ e, ro_none _ e', ← u.core.place_law x, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    exact or_iff_not_imp_left.2 fun hb => ⟨rfl, h.step x v hb (by simp) (fun _ e => by simp [e]) (by simp) fun _ e => by simp [e]⟩

/-- The calls of the parties' code in game A, as a host on the links' state, the record and the table. -/
abbrev servingA (cap : Cap p) {S : ℕ} (z : Seeds p L κ S) := under (ro (Far.law (p := p) (L := L) (κ := κ))) (hostA cap z)
theorem servingA_cells {S : ℕ} (z : Seeds p L κ S) {x : Call p L κ} (hx : ∀ y, x ≠ .inr (.inr y)) (b) (u : Ghost p L κ) (U) :
    servingA cap z x ((b, u), U) =
      (lawWith (watching cap) (host₂ z x b) (u, U)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  have : hostA cap z x (b, u) = (fun y => (y.1.1, y.1.2, y.2)) <$> (host₂ z x b).serve (watch cap) u := by
    rcases x with x | x | x
    · rfl
    · rfl
    · exact (hx x rfl).elim
  simp only [servingA, under, this, lawWith_map, lawWith_under, PMF.map_comp]; rfl
theorem servingA_signal {S : ℕ} (z : Seeds p L κ S) (y : Signal p L) (b) (u : Ghost p L κ) (U) :
    servingA cap z (.inr (.inr y)) ((b, u), U) = .pure (y.own, (b, { u with core := u.core.after y }), U) := PMF.pure_map ..
theorem servingA_bad {S : ℕ} (z : Seeds p L κ S) (x : Call p L κ) (t) (hb : t.1.2.bad) : ∀ r ∈ (servingA cap z x t).support, r.2.1.2.bad := by
  obtain ⟨⟨b, u⟩, U⟩ := t
  intro r hr
  by_cases hx : ∃ y, x = .inr (.inr y)
  · obtain ⟨y, rfl⟩ := hx
    rw [servingA_signal, PMF.mem_support_pure_iff] at hr; subst hr; exact hb
  · rw [servingA_cells z (not_exists.1 hx)] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_inv (Inv := fun t : Ghost p L κ × Tab Far.Out => t.1.bad) watching_bad _ hb y hy

theorem relabels : Relabels := fun p L sl κ cap H E 𝒜 _ _ _ _ _ _ _ _ _ _ z φ => by
  have key := coupled_until (h := under (ro Own.law) (host₂ z)) (h' := servingA cap z)
    (Rel := fun s t => s.1 = t.1.1 ∧ Routed cap s.2 (t.1.2, t.2)) (Bad := fun t => t.1.2.bad) (servingA_bad z) ?_
    (served cap.n H E sl 𝒜 z.keys₀) (s := (.empty, fun _ => none)) (t := ((.empty, .empty), fun _ => none))
    (.inr ⟨rfl, Ghost.good_empty, fun _ h => (by cases h), fun _ _ => rfl, fun _ h => (h rfl).elim⟩)
  · rw [run₂, runA, mean_lazy_serve, mean_lazy_serve]
    refine (key _ _ (fun _ => ind_le_one _) fun r r' e => ind_mono fun h => ?_).trans (by rw [one_mul, add_zero])
    rcases e with e | ⟨e1, e2, -⟩
    · exact .inr e
    · exact .inl (by dsimp only at h ⊢; rwa [← e1, ← e2])
  · rintro x ⟨b, T⟩ ⟨⟨b', u⟩, U⟩ ⟨rfl, h⟩
    dsimp only at h
    by_cases hx : ∃ y, x = .inr (.inr y)
    · obtain ⟨y, rfl⟩ := hx
      rw [servingA_signal, show under (ro Own.law) (host₂ z) (.inr (.inr y)) (b, T) = .pure (y.own, b, T) from PMF.pure_map ..]
      have same (x : Own p L κ) : (u.core.after y).place x = u.core.place x := Core.place_congr fun e _ => by rw [Core.get_after]
      exact Coupled.pure (.inr ⟨rfl, rfl, h.good.after y, fun x hx => by dsimp only; rw [same]; exact h.seen x hx, h.unseen,
        fun w hw => by dsimp only; simp only [same]; exact h.onto w hw⟩)
    · rw [servingA_cells z (not_exists.1 hx), under]
      refine Coupled.map ((coupled_until (Bad := fun t => t.1.bad) watching_bad tied_watch _ (.inr h)).mono ?_ le_rfl le_rfl)
      rintro r r' (e | ⟨e1, e2⟩)
      · exact .inl e
      · exact .inr ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, e2⟩
end GyreHelped.Links
