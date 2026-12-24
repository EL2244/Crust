import Gyre.Circuit.Proof.ReduceStep
/-! # Each answer commutes with a permutation of alike tapes, or forgets the tape -/
noncomputable section
namespace Gyre.Circuit.Reduce
open Common Classical
open scoped ENNReal
variable {σ α ρ : Type} {len : ℕ} {G : Runs len ρ} {sign : ρ → Bytes → σ → PMF (List (List Fq) × σ)}

theorem step_moves {π : Tp len → Tp len} (hπ : ∀ τ, Alike G (π τ) τ) {j : ℕ} {s : St len σ} {x : Call} (h : ¬ Ends G j s x) :
    step G sign x (act j π s) = (step G sign x s).map (Prod.map id (act j π)) := by
  cases x with
  | start =>
    simp only [step, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun τ => ?_)
    simp only [act, Function.comp, Prod.map, id, modify_append, if_neg (show ¬ j = s.1.length from h)]
  | step i =>
    simp only [step, PMF.pure_map, act_get]
    refine congrArg PMF.pure ?_
    by_cases e : j = i
    · subst e
      rw [if_pos rfl]
      rcases s.1[j]? with _ | ⟨τ, n⟩ | (_ | ⟨o, rest⟩) | _
      · rfl
      · simp only [Option.map_some, turn, (hπ τ).1, act, Prod.map, id, modify_set, if_true]
      · rfl
      · simp only [Option.map_some, turn, act, Prod.map, id, modify_set, if_true]
      · rfl
    · rw [if_neg e]
      rcases s.1[i]? with _ | ⟨τ, n⟩ | (_ | ⟨o, rest⟩) | _
      · rfl
      · simp only [act, Prod.map, id, modify_set, if_neg e]
      · rfl
      · simp only [act, Prod.map, id, modify_set, if_neg e]
      · rfl
  | message i m =>
    by_cases e : j = i
    · have h1 : readyAt G s.1 i = none := by simpa [Ends, e] using h
      have h2 : readyAt G (act j π s).1 i = none := by
        have := readyAt_act hπ j i s
        rw [h1] at this
        simpa using this
      simp only [step, h1, h2, Option.elim, PMF.pure_map, Prod.map, id]
    · simp only [step, readyAt_ne e]
      cases readyAt G s.1 i with
      | none => simp only [Option.elim, PMF.pure_map, Prod.map, id]
      | some r =>
        simp only [Option.elim, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun y => ?_)
        simp only [act, Function.comp, Prod.map, id, modify_set, if_neg e]
  | disclose i =>
    have e : ¬ j = i := h
    simp only [step, PMF.pure_map, act_get, if_neg e]
    refine congrArg PMF.pure ?_
    rcases s.1[i]? with _ | ⟨τ, n⟩ | _ | _
    · rfl
    · simp only [act, Prod.map, id, modify_set, if_neg e]
    · rfl
    · rfl

theorem act_set {π : Tp len → Tp len} {j : ℕ} (as : List (Attempt len)) (t : σ) {a : Attempt len} (h : turn π a = a) :
    act j π (as.set j a, t) = (as.set j a, t) := by
  refine Prod.ext (modify_fixed fun b hb => ?_) rfl
  rw [List.getElem?_set] at hb
  simp only [if_true] at hb
  split_ifs at hb
  rw [← Option.some.inj hb, h]
theorem step_ends (π : Equiv.Perm (Tp len)) {j : ℕ} {s : St len σ} {x : Call} (h : Ends G j s x) :
    (step G sign x s).map (Prod.map id (act j π)) = step G sign x s := by
  cases x with
  | start =>
    have e : j = s.1.length := h
    simp only [step, PMF.map_comp]
    conv_rhs => rw [← Ladder.unif_map_equiv π, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun τ => ?_)
    simp only [act, Function.comp, Prod.map, id, modify_append, if_pos e, turn]
    rw [modify_fixed fun a ha => by rw [e, List.getElem?_eq_none le_rfl] at ha; cases ha]
  | step i => exact h.elim
  | message i m =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
    simp only [step, hr, Option.elim, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    exact congrArg (Prod.mk []) (act_set _ _ rfl)
  | disclose i =>
    obtain rfl : j = i := h
    simp only [step, PMF.pure_map]
    refine congrArg PMF.pure ?_
    have hs (h : ∀ a, s.1[j]? = some a → turn π a = a) : Prod.map id (act j π) (([] : List Fq), s) = ([], s) :=
      congrArg (Prod.mk []) (Prod.ext (modify_fixed h) rfl)
    rcases h' : s.1[j]? with _ | ⟨τ, n⟩ | _ | _
    · exact hs fun a ha => by rw [h'] at ha; cases ha
    · simp only [Prod.map, id]
      rw [act_set _ _ rfl]
    · exact hs fun a ha => by rw [h'] at ha; cases ha; rfl
    · exact hs fun a ha => by rw [h'] at ha; cases ha; rfl

/-- A weight on states that cannot tell alike tapes apart. -/
def Blind (G : Runs len ρ) (w : St len σ → ℝ≥0∞) : Prop :=
  ∀ (j : ℕ) (π : Equiv.Perm (Tp len)), (∀ τ, Alike G (π τ) τ) → ∀ s, w (act j π s) = w s
def actEquiv (j : ℕ) (π : Equiv.Perm (Tp len)) : St len σ ≃ St len σ :=
  ⟨act j π, act j π.symm, act_act π.symm_apply_apply, act_act π.apply_symm_apply⟩
theorem map_apply_inj {β γ : Type} (p : PMF β) {f : β → γ} (hf : Function.Injective f) (b : β) : p.map f (f b) = p b := by
  rw [PMF.map_apply, tsum_eq_single b fun a ha => if_neg fun h => ha (hf h).symm, if_pos rfl]
/-- After a call with a given answer, the weight is still blind. -/
theorem Blind.step {w : St len σ → ℝ≥0∞} (hw : Blind G w) (x : Call) (o : List Fq) :
    Blind G fun s' => ∑' s, w s * step G sign x s (o, s') := by
  intro j π hπ s'
  have hπ' (τ) : Alike G (π.symm τ) τ := by
    have := hπ (π.symm τ); rw [π.apply_symm_apply] at this; exact ⟨this.1.symm, this.2.symm⟩
  let e : St len σ ≃ St len σ :=
    { toFun := fun s => if Ends G j s x then s else act j π s
      invFun := fun s => if Ends G j s x then s else act j π.symm s
      left_inv := fun s => by
        by_cases h : Ends G j s x
        · simp only [if_pos h]
        · simp only [if_neg h, if_neg ((ends_act hπ j s x).not.2 h), act_act π.symm_apply_apply]
      right_inv := fun s => by
        by_cases h : Ends G j s x
        · simp only [if_pos h]
        · simp only [if_neg h, if_neg ((ends_act hπ' j s x).not.2 h), act_act π.apply_symm_apply] }
  have hi : Function.Injective (Prod.map id (act j π) : List Fq × St len σ → _) :=
    Function.injective_id.prodMap (actEquiv j π).injective
  show ∑' s, w s * Reduce.step G sign x s (o, act j π s') = ∑' s, w s * Reduce.step G sign x s (o, s')
  rw [← e.tsum_eq]
  refine tsum_congr fun s => ?_
  show w (if _ then _ else _) * Reduce.step G sign x (if _ then _ else _) _ = _
  by_cases h : Ends G j s x
  · rw [if_pos h]
    conv_lhs => rw [← step_ends π h]
    exact congrArg _ (map_apply_inj _ hi (o, s'))
  · rw [if_neg h, hw j π hπ, step_moves hπ h]
    exact congrArg _ (map_apply_inj _ hi (o, s'))
end Gyre.Circuit.Reduce
