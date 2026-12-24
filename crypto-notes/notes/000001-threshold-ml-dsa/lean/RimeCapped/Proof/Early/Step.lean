import RimeCapped.Proof.Early.Known
/-! # One step of the middle box against one step of the late box -/
noncomputable section
namespace RimeCapped.Early
open Classical Finset Function Common Row Box
open scoped ENNReal
variable {ρ : Row} (S : Source ρ) (A : Mat) (e e' : ℝ)

/-- The factor and the error that are left, for n draws and the refinements of the attempts in U. -/
def factor (i : ℕ × Finset ℕ) : ℝ≥0∞ := .ofReal e ^ i.1 * .ofReal e' ^ #i.2
def error (i : ℕ × Finset ℕ) : ℝ≥0∞ := i.1 * .ofReal (1 / 2 ^ 300)
/-- The replies to x are near, within the budget, and the next state is fine. -/
def Step (x : Call ρ) (u : Box.State S × (Option (Fin ρ.Qa) → PMF Pair)) (i : ℕ × Finset ℕ) : Prop :=
  ∃ k ε i', k * factor e e' i' ≤ factor e e' i ∧ ε + error i' ≤ error i ∧
    Beneath k ε ((joint (touch S) (obs S A) x u).map Prod.fst) (late S A x u.1) ∧ ∀ a ∈ ((joint (touch S) (obs S A) x u).map Prod.fst).support,
      Fine S A i'.1 i'.2 (updated (touch S) (obs S A) (next S) x u a).1 (updated (touch S) (obs S A) (next S) x u a).2
variable {S A e e'} {n : ℕ} {U : Finset ℕ} {s : Box.State S} {P : Option (Fin ρ.Qa) → PMF Pair}

theorem update_ne {ι β : Type} {P : ι → β} {i j : ι} {v : β} (h : i ≠ j) : update P j v i = P i := update_of_ne h _ _
theorem elim_some {α β : Type} (a : α) (b : β) (f : α → β) : (some a).elim b f = f a := Eq.trans rfl rfl
theorem elim_none {α β : Type} (b : β) (f : α → β) : none.elim b f = b := Eq.trans rfl rfl
/-- A reply that reads no vector. -/
theorem step_pure {x : Call ρ} (a : x.Reply) (ho : ∀ b, obs S A x s b = pure (a, b)) (hl : late S A x s = pure a)
    (hf : Fine S A n U (next S x s a) P) : Step S A e e' x (s, P) (n, U) := by
  have j : joint (touch S) (obs S A) x (s, P) = (P (touch S x s)).bind fun b => pure (a, b) := congrArg _ (funext ho)
  have l : (joint (touch S) (obs S A) x (s, P)).map Prod.fst = pure a := by simp [j, PMF.map_bind, pmf_pure, PMF.pure_map]
  refine ⟨1, 0, (n, U), (one_mul _).le, (zero_add _).le, .of_eq (l.trans hl.symm), fun b hb => ?_⟩
  obtain rfl : b = a := by simpa [l, pmf_pure] using hb
  simpa only [updated, j, after_pure, update_eq_self] using hf

theorem step_draw (he : 1 ≤ e) (r : Reads S A e e') (h : Fine S A n U s P) (ℓ : ℕ) (arm : Option (Challenge × Vec 6 Fq)) :
    Step S A e e' (.draw ℓ arm) (s, P) (n, U) := by
  by_cases c : s.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1
  swap
  · exact step_pure none (fun _ => if_neg c) (if_neg c) h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.draws; have := c.1.1; omega⟩
  have l : late S A (.draw ℓ arm) s = (fun k => some (some k)) <$> unif ρ.Index := if_pos c
  refine ⟨.ofReal e, .ofReal (1 / 2 ^ 300), (n, U), by simp only [factor, pow_succ', mul_assoc, le_refl],
    by simp only [error, Nat.cast_succ, add_mul, one_mul, add_comm, le_refl], ?_⟩
  rcases arm with _ | ⟨c', t⟩
  · have j : joint (touch S) (obs S A) (.draw ℓ none) (s, P) = (fun k => (some (some k), 0)) <$> unif ρ.Index :=
      (congrArg _ (funext fun _ => if_pos c)).trans (PMF.bind_const _ _)
    have j' : (joint (touch S) (obs S A) (.draw ℓ none) (s, P)).map Prod.fst = (fun k => some (some k)) <$> unif ρ.Index := by
      rw [j, pmf_map, PMF.map_comp]; rfl
    refine ⟨(Beneath.of_eq (j'.trans l.symm)).mono (ENNReal.one_le_ofReal.2 he) zero_le, fun a ha => ?_⟩
    rw [j'] at ha
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact h.draw c.1 none _ (fun i hi => update_ne hi) fun _ _ _ _ e => nomatch e
  · have j : joint (touch S) (obs S A) (.draw ℓ (some (c', t))) (s, P) =
        shown (ρ.coarse S.e S.N A t (S.centre s.src ℓ s.books.att c')) (fun z => index (Common.image A z - t)) 4096 0 :=
      (congrArg _ (funext fun _ => (if_pos c).trans (Option.elim_some ..))).trans (PMF.bind_const _ _)
    refine ⟨by rw [j, l]; exact beneath_shown _ _ _ _ (r.coarse _ _) (r.stop _ _), fun a ha => ?_⟩
    obtain ⟨o, rfl⟩ : ∃ o, a = some o := by
      rw [j, shown, pmf_map, PMF.map_comp] at ha
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      exact ⟨_, rfl⟩
    refine h.draw c.1 _ o (fun i hi => update_ne hi) fun k c'' t' hk e => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    subst hk
    rw [j] at ha
    simp only [updated, touch, update_self, j, after_shown _ _ _ _ ha, drawn]

theorem step_refine (he : 1 ≤ e') (r : Reads S A e e') (h : Fine S A n U s P) (j : ℕ) (I : Places ρ.m) :
    Step S A e e' (.refine j I) (s, P) (n, U) := by
  rcases hu : s.entries j with _ | ⟨ℓ, arm, k, z, _ | o⟩
  · exact step_pure none (fun _ => by simp only [obs, hu]) (by simp only [late, hu]) (by simpa only [next, hu] using h)
  swap
  · exact step_pure none (fun _ => by simp only [obs, hu]) (by simp only [late, hu]) (by simpa only [next, hu] using h)
  obtain ⟨h1, -, h3⟩ := h.entry j _ hu
  have hU : j ∈ U := by_contra fun c => (h.left j (h1.trans_le h.att) c).2 _ hu rfl
  have l : late S A (.refine j I) s = idealFiner k I := by simp only [late, hu]
  refine ⟨.ofReal e', 0, (n, U.erase j), ?_, (zero_add _).le, ?_⟩
  · simp only [factor]
    rw [← card_erase_add_one hU, pow_succ', mul_left_comm]
  rcases arm with _ | ⟨c, t⟩
  · refine ⟨(Beneath.of_eq ?_).mono (ENNReal.one_le_ofReal.2 he) le_rfl, fun a _ => ?_⟩
    · simp only [joint, obs, hu, l, PMF.map_bind, pmf_map, PMF.map_comp, comp_def, elim_none, PMF.bind_const]
      exact PMF.map_id _
    · simp only [updated, next, hu]
      exact h.refine hu I a (fun i hi => update_ne hi) fun _ _ _ _ e => nomatch e
  · have j' : joint (touch S) (obs S A) (.refine j I) (s, P) = refined S A t (S.centre s.src ℓ j c) k I := by
      simp only [joint, touch, (h3 c t rfl).1 rfl, refined]
      exact congrArg _ (funext fun b => by simp only [obs, hu, elim_some])
    refine ⟨by rw [j', l]; exact .of_ratio (r.fine ..).1 (r.fine ..).2, fun a ha => ?_⟩
    simp only [updated, next, hu]
    refine h.refine hu I a (fun i hi => update_ne hi) fun v c' t' hv e => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    subst hv
    rw [j'] at ha
    simp only [touch, update_self, j', r.coset _ _ _ _ _ ha]

theorem step_release (st : S.Stable) (h : Fine S A n U s P) (j : ℕ) : Step S A e e' (.release j) (s, P) (n, U) := by
  rcases hu : s.entries j with _ | ⟨ℓ, _ | ⟨c, t⟩, k, z, _ | _ | ⟨I, v⟩⟩
  iterate 6 exact step_pure none (fun _ => by simp only [obs, hu]) (by simp only [late, hu]) (by simpa only [next, hu] using h)
  by_cases a : s.books.MayAnswer ℓ
  swap
  · exact step_pure none (fun _ => by simp only [obs, hu, if_neg a]) (by simp only [late, hu, if_neg a]) (by simpa only [next, hu] using h)
  obtain ⟨h1, -, h3⟩ := h.entry j _ hu
  have l : (joint (touch S) (obs S A) (.release j) (s, P)).map Prod.fst = ((P (cell ρ j)).map fun y => (y.1, y.2 + v)).map some := by
    simp only [joint, obs, hu, if_pos a, touch, PMF.map_bind, pmf_pure, PMF.pure_map, PMF.map_comp]; rfl
  refine ⟨1, 0, (n, U), (one_mul _).le, (zero_add _).le, .of_eq ?_, fun b hb => ?_⟩
  · simp only [l, late, hu, if_pos a, (h3 c t rfl).2 I v rfl a.2, pmf_map]
  rw [l] at hb
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  simp only [updated, next, hu]
  refine h.quiet rfl rfl le_rfl (fun ℓ' m => ⟨h.slots _ (mem_of_mem_erase m), fun _ => mem_of_mem_erase m⟩)
    (fun ℓ' _ j' c' => (st _ _ _ _).2.1 ..) fun j' u hj => ?_
  by_cases e1 : j' = j
  · subst e1
    obtain rfl := Option.some.inj (hu.symm.trans hj)
    exact .inr ⟨by simp, notMem_erase _ _⟩
  · exact .inl (update_ne (cell_ne (h1.trans_le h.att) e1))

theorem step (he : 1 ≤ e) (he' : 1 ≤ e') (st : S.Stable) (r : Reads S A e e') (h : Fine S A n U s P) (x : Call ρ) :
    Step S A e e' x (s, P) (n, U) := by
  cases x with
  | books => exact step_pure s.books (fun _ => rfl) rfl h
  | slot =>
    refine step_pure () (fun _ => rfl) rfl ?_
    rw [next]
    split_ifs
    · refine h.quiet rfl rfl (Nat.le_add_right _ _) (fun ℓ m => ?_) (fun ℓ hℓ j c => (st _ _ _ _).1 _ hℓ) fun _ _ _ => .inl rfl
      rcases mem_union.1 m with m | m
      · exact ⟨(h.slots ℓ m).trans (Nat.lt_succ_self _), fun _ => m⟩
      · exact ⟨(mem_Ico.1 m).2, fun c => absurd (mem_Ico.1 m).1 c.not_ge⟩
    · exact h
  | close ℓ =>
    refine step_pure () (fun _ => rfl) rfl ?_
    rw [next]
    split_ifs
    · exact h.quiet rfl rfl le_rfl (fun ℓ' m => ⟨h.slots _ (mem_sdiff.1 m).1, fun _ => (mem_sdiff.1 m).1⟩)
        (fun ℓ' _ j c => (st _ _ _ _).2.2 _) fun _ _ _ => .inl rfl
    · exact h
  | draw ℓ arm => exact step_draw he r h ℓ arm
  | refine j I => exact step_refine he' r h j I
  | release j => exact step_release st h j
end RimeCapped.Early
