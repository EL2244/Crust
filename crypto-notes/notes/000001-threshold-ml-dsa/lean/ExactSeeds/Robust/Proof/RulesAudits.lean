import ExactSeeds.Robust.Proof.RulesPass
import ExactSeeds.Robust.Proof.RulesRefuse
/-! # Refused attempts and audits -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

variable (E) in
/-- The attempt closed for an audit at party `j`: the party took the last reply of the view in its run on the request. -/
def Refused (st : State Γ τ) (j : Fin Γ.N) (y : Refusal Γ) : Prop := HasSent st j y.req y.view ∧ y.a < y.req.attempts.length ∧
  ∃ v x, y.view = v ++ [x] ∧ y.req.Refuses (E y.req y.view.head?) v x y.a
theorem Refused.mono {y} (h : Refused E st j y) (g : Keeps st st') : Refused E st' j y := ⟨h.1.mono g, h.2⟩
/-- Where an entry in the list of refused attempts comes from. -/
theorem Move.refused_back {p y} (h : Move C E T st st' j p) (hy : y ∈ p.refused) : y ∈ (st.party j).refused ∨
    ∃ n v x, (st.party j).runs[n]? = some ⟨y.req, v, true⟩ ∧ p = replyAt (st.party j) n y.req (E y.req y.view.head?) v x ∧
      y.view = v ++ [x] ∧ y.a < y.req.attempts.length ∧ y.req.Refuses (E y.req y.view.head?) v x y.a := by
  cases h with
  | act n r v x h =>
    rw [replyAt_refused, List.mem_append, mem_refusals] at hy
    rcases hy with ⟨rfl, e, l, k⟩ | hy
    exacts [.inr ⟨n, v, x, h, by rw [e], e, l, e ▸ k⟩, .inl hy]
  | restart => simp [restartAt] at hy
  | _ => exact .inl hy
/-- A step keeps the audits of a party, or adds a list that the party may audit. -/
theorem Move.audits {p} (h : Move C E T st st' j p) :
    p.audits = (st.party j).audits ∨ ∃ l, (st.party j).MayAudit l ∧ p.audits = l :: (st.party j).audits := by
  cases h with
  | act => exact .inl (replyAt_audits ..)
  | audit l m => exact .inr ⟨l, m, rfl⟩
  | _ => exact .inl rfl
variable (E) in
/-- The refused attempts and the audits of party `j`. -/
structure Audits (st : State Γ τ) (j : Fin Γ.N) : Prop where
  refused : ∀ y ∈ (st.party j).refused, Refused E st j y
  audits : ∀ l ∈ (st.party j).audits, ∀ y ∈ l, Refused E st j y
  lists : ∀ l ∈ (st.party j).audits, l ≠ [] ∧ l.length ≤ 5 ∧ ∀ y ∈ l, ∀ y' ∈ l, y'.req.O = y.req.O
  once : (((st.party j).audits.flatten).map (·.name)).Nodup
theorem Audits.step (A : Audits E st j) (h : Next C cap E T st st') : Audits E st' j := by
  have g := h.keeps
  have mv := h.move j
  refine ⟨fun y hy => ?_, fun l hl y hy => ?_, fun l hl => ?_, ?_⟩
  · rcases mv.refused_back hy with k | ⟨n, v, x, hn, e, ev, l, k⟩
    · exact (A.refused y k).mono g
    · obtain ⟨b, e'⟩ := replyAt_runs (st.party j) n y.req (E y.req y.view.head?) v x
      refine ⟨⟨⟨y.req, v ++ [x], b⟩, ?_, rfl, ev ▸ List.prefix_rfl⟩, l, v, x, ev, k⟩
      rw [e, e']
      exact List.mem_set (List.getElem?_eq_some_iff.1 hn).1 _
  · rcases mv.audits with e | ⟨l', m, e⟩ <;> rw [e] at hl
    · exact (A.audits l hl y hy).mono g
    · rcases List.mem_cons.1 hl with rfl | hl
      exacts [(A.refused y (m.2.2.2 y hy).1).mono g, (A.audits l hl y hy).mono g]
  · rcases mv.audits with e | ⟨l', m, e⟩ <;> rw [e] at hl
    · exact A.lists l hl
    · rcases List.mem_cons.1 hl with rfl | hl
      exacts [⟨m.1, m.2.1, fun y hy => (m.2.2.2 y hy).2.1⟩, A.lists l hl]
  · rcases mv.audits with e | ⟨l, m, e⟩ <;> rw [e]
    · exact A.once
    · rw [List.flatten_cons, List.map_append, List.nodup_append]
      refine ⟨m.2.2.1, A.once, fun a ha b hb e => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hb
      obtain ⟨l', hl', hy'⟩ := List.mem_flatten.1 hy'
      exact (m.2.2.2 y hy).2.2 l' hl' (List.mem_map.2 ⟨y', hy', e.symm⟩)
theorem Reach.audits (h : Reach C cap E T st) (j : Fin Γ.N) : Audits E st j := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step _ n _ ih => exact ih.step n
/-- The view of a refused attempt is a prefix of the view of the party's run on its request. -/
theorem Refused.prefix {y x} (h : Refused E st j y) (R : Runs st j) (hx : x ∈ (st.party j).runs) (e : x.req = y.req) :
    y.view <+: x.view :=
  let ⟨_, hz, a, b⟩ := h.1; R.same_req hz hx (a.trans e.symm) ▸ b
theorem Refused.name {y} (h : Refused E st j y) : y.name ∈ y.req.attempts := List.mem_of_getElem? (name_of_lt h.2.1)
/-- The reply that closed the attempt, under the challenges of any longer view. -/
theorem Refused.refuses {y w} (h : Refused E st j y) (p : y.view <+: w) :
    ∃ v x, y.view = v ++ [x] ∧ y.req.Refuses (E y.req w.head?) v x y.a := by
  obtain ⟨-, -, v, x, e, k⟩ := h
  obtain ⟨t, rfl⟩ := p
  refine ⟨v, x, e, ?_⟩
  rwa [show (y.view ++ t).head? = y.view.head? by rw [e]; cases v <;> rfl]
/-- On one chain of views of a request, an attempt closes for an audit on one view at most. -/
theorem Refused.chain {i y y' w} (h : Refused E st j y) (h' : Refused E st i y') (e : y.req = y'.req) (a : y.a = y'.a)
    (p : y.view <+: w) (p' : y'.view <+: w) : y = y' := by
  obtain ⟨v, x, ev, k⟩ := h.refuses p
  obtain ⟨v', x', ev', k'⟩ := h'.refuses p'
  obtain ⟨r, u, b⟩ := y
  obtain ⟨r', u', b'⟩ := y'
  cases e; cases a; cases ev; cases ev'
  obtain ⟨rfl, rfl⟩ := refuses_unique k k' p p'
  rfl
/-- A party closes an attempt for an audit on one view at most. -/
theorem Refused.unique {y y'} (h : Refused E st j y) (h' : Refused E st j y') (R : Runs st j) (e : y.name = y'.name) : y = y' := by
  have q := R.one h.1.has h'.1.has h.name (e ▸ h'.name)
  obtain ⟨x, hx, ex, p⟩ := h.1
  refine h.chain h' q ?_ p (h'.prefix R hx (ex.trans q))
  refine (List.getElem?_inj h.2.1 (R.has ⟨x, hx, ex⟩).nodup).1 ?_
  rw [name_of_lt h.2.1, q, name_of_lt h'.2.1]
  exact congrArg some (by simpa only [Refusal.name, q] using e)
/-- A party does not release an attempt that it closed for an audit. -/
theorem Refused.not_released {y v} (h : Refused E st j y) (R : Runs st j) (s : HasSent st j y.req v) :
    stepAt E y.req v ≠ .release y.a := by
  obtain ⟨x, hx, ex, p⟩ := s
  have q := h.prefix R hx ex
  obtain ⟨u, z, ev, k⟩ := h.refuses q
  rw [stepAt_eq p]
  exact refuses_not_released k (ev ▸ q) p
end ExactSeeds.Robust.Proof
