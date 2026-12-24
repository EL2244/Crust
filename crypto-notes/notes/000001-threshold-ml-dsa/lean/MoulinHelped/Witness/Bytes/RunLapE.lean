import MoulinHelped.Witness.OnBytes.RunRound
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs)

variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (L : Low σ o h) (R : Lap)
def Lap.AfterE (n : ℕ) (D : Finset Sit) (j : Sit) (A : Sit → ℕ ⊕ ℕ) (z : GameState Tri) (y : Response Tri) (z' : GameState Tri) : Prop :=
  R.After n D j A z y z' ∧ (if R.st n then ∃ v, z'.2.stored = (j, R.key, v) :: z.2.stored else z'.2.stored = z.2.stored) ∧
    (z.2.reports = [] → z'.2.reports = []) ∧ ((∀ a ∈ z.2.runs, a.transcript.task = R.t) → ∀ a ∈ z'.2.runs, a.transcript.task = R.t)
structure Lap.FitE : Prop where
  fit : R.Fit L
  step : ∀ n < R.N, ∀ D, ∀ j ∉ D, ∀ A l s, R.P n D A (L.core s) → Waits R.t R.ν R.B h R.parts j (n + 1) l → l.runBelow = A j →
    (R.t.attempts = 0 → l.seeds = []) → ∃ y s', L.act (.step l (R.got h n) (R.own n j)) s y s' ∧ L.Keeps 0 s s' ∧
      R.AfterE n D j A (L.core s) y (L.core s')
variable {L R}
theorem Lap.Mid.stepE' (W : Replies) (F : R.FitE L) {n D j w s} (u : n < R.N) (hj : j ∉ D) (m : R.Mid L n D w s) :
    ∃ y w' s' l l', L.Makes (R.move n j) (w, s) (some y) (w', s') ∧ R.Mid L n (insert j D) w' s' ∧ L.Keeps 0 s s' ∧ w'.pk = w.pk ∧
      w'.committees = w.committees ∧ w.links[R.c j]? = some l ∧ w'.links = w.links.set (R.c j) l' ∧ l'.seeds = l.seeds ∧
      (if n = 0 then ∀ i ∈ R.t.partners j, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
      w'.stored = (if R.st n then [(j, dgOf R.t R.ν R.B h R.parts (n + 1), R.key, l'.keys)] else []) ++ w.stored ∧
      (if R.st n then ∃ v, (L.core s').2.stored = (j, R.key, v) :: (L.core s).2.stored else (L.core s').2.stored = (L.core s).2.stored) ∧
      ((L.core s).2.reports = [] → (L.core s').2.reports = []) ∧
      ((∀ a ∈ (L.core s).2.runs, a.transcript.task = R.t) → ∀ a ∈ (L.core s').2.runs, a.transcript.task = R.t) := by
  obtain ⟨⟨A, p, q⟩, v⟩ := m
  obtain ⟨l, hl, w₁, a₁, f₁, o₁, s₁⟩ := q j
  rw [lvl_out hj] at w₁ o₁
  have lt := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨y, w', s', said, l', mk, kp, ⟨⟨e₁, p', rc⟩, x₁, x₂, x₃⟩, e₂, e₃, e₄, w₂, f₂, s₂, d₂, a₂, o₂, r₂, e₅⟩ :=
    W σ o h L w s R.t R.B R.ν R.ct R.parts R.f (R.c j) j n l
    (R.AfterE n D j A (L.core s)) F.fit.task (by have := F.fit.long; omega) F.fit.nonce hl w₁ (o₁ (by omega)).1 (o₁ (by omega)).2
    (fun n0 i => by
      obtain ⟨l', hl', w', -, f', -, s'⟩ := q i
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Link Tri => decide (x.party = i ∧ R.ν i = x.nonce))).2
        ⟨l', List.mem_of_getElem? hl', decide_eq_true ⟨w'.1, w'.2.2.2.2.2.2.1.symm⟩⟩)
      have hx' := List.find?_some hx
      obtain ⟨x1, x2⟩ := of_decide_eq_true hx'
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hx)
      have := v c x hc (x1 ▸ x2.symm)
      rw [this, x1, hl'] at hc; cases hc
      exact ⟨_, hx, f', fun t0 => ⟨w'.2.2.1, fun ne => (s' t0).2 j ne.symm⟩⟩)
    (fun l' s₂ w' a' d' c' => c' ▸ F.step n u D j hj A l' s₂ (c' ▸ p) w' (a'.trans a₁) fun t0 => d'.trans (s₁ t0).1)
  refine ⟨y, w', s', l, l', mk, ⟨⟨_, p', fun i => ?_⟩, fun c x hc e => ?_⟩, kp, e₂, e₃, hl, e₄, d₂, r₂, ?_, x₁, x₂, x₃⟩
  · by_cases e : i = j
    · subst e
      refine ⟨l', by rw [e₄]; exact List.getElem?_set_self lt, lvl_self i ▸ ⟨w₂, by rw [update_self, a₂, a₁], f₂.trans f₁, fun nq => ?_,
        fun t0 => ⟨d₂.trans (s₁ t0).1, s₂ ▸ (s₁ t0).2⟩⟩⟩
      suffices hc : R.t.attempts = 0 ∨ n + 1 ≠ 19 from ⟨(o₂ _ (e₁.trans (if_neg nq))).2 hc, (o₂ _ (e₁.trans (if_neg nq))).1 hc⟩
      by_cases t0 : R.t.attempts = 0
      · exact .inl t0
      · exact .inr fun e => nq ⟨by rw [(F.fit.ends t0).1]; omega, (F.fit.ends t0).2⟩
    · obtain ⟨x, hx, r⟩ := q i
      exact ⟨x, by rw [e₄, List.getElem?_set_ne (F.fit.apart.ne (Ne.symm e))]; exact hx, by rwa [lvl_other e, update_of_ne e]⟩
  · rw [e₄] at hc
    by_cases e' : c = R.c j
    · subst e'; rw [List.getElem?_set_self lt] at hc; cases hc; rw [w₂.1]
    · rw [List.getElem?_set_ne (Ne.symm e')] at hc; exact v c x hc e
  · rw [e₅]; congr 1
    by_cases a : R.st n
    · rw [if_pos a] at rc ⊢; rw [if_pos rc.1, rc.2, (w₂.2.2.2.2.2.2.2.1 (by omega)).2.1]; rfl
    · rw [if_neg a] at rc ⊢; rw [if_neg (by omega)]
end MoulinHelped.ByteMove.Run
