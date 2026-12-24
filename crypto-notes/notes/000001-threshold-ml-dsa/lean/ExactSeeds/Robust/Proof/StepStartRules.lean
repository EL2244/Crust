import ExactSeeds.Robust.Proof.FactsTied
import LowerBounds.Exact.Proof.Law
/-! The rules at the start of a run and of an audit, as functions of the state. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Start
open Classical Finset Function Common Engine Setup

/-- The signed messages after the attempts of a list have settled. -/
def signs (msg : Bytes) : List Name → (Name → Option Bytes) → List Bytes → List Bytes
  | [], _, l => l
  | a :: as, s, l => if s a = none then signs msg as (update s a (some msg)) (msg :: l) else signs msg as s l
section Pure
variable {Γ : Profile} {ρ : Rule} {Q : Type} {R : Q → Type} {C : Finset (Fin Γ.N)} {τ : Type}
theorem settle_eq (A : Mat) (s : Pair) (r : Request Γ) (st : State Γ (Held ρ)) :
    settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r st =
      pure (settleAll r.attempts r.msg st (signs r.msg r.attempts st.settled st.signed) st.values) := by
  unfold settle
  generalize r.attempts = as
  induction as generalizing st with
  | nil => simp [settleAll, signs]
  | cons a as ih =>
    rw [List.foldlM_cons, signs]
    split_ifs with h
    · refine (ih _).trans (congrArg pure ?_)
      simp only [settleAll, State.mk.injEq, and_true, true_and]
      funext b
      by_cases e : b = a
      · subst e; simp [h]
      · simp [e]
    · refine (ih _).trans (congrArg pure ?_)
      simp only [settleAll, State.mk.injEq, and_true, true_and]
      funext b
      by_cases e : b = a
      · subst e; simp [h]
      · simp [e]
theorem signs_after (msg : Bytes) (as : List Name) (s : Name → Option Bytes) (l : List Bytes) (x : Bytes) :
    x ∈ signs msg as s l ↔ x ∈ l ∨ (x = msg ∧ ∃ a ∈ as, s a = none) := by
  induction as generalizing s l with
  | nil => simp [signs]
  | cons a as ih =>
    rw [signs]
    split_ifs with h
    · rw [ih]; simp only [List.mem_cons, exists_eq_or_imp, h, true_or, and_true]; tauto
    · rw [ih]; simp [h]
/-- The state after party `i` has started on `r`, in which the attempts of `r` have settled if `f` holds. -/
def began (st : State Γ τ) (i : Fin Γ.N) (r : Request Γ) (f : Prop) : State Γ τ :=
  { st with
    party := update st.party i (startAt (st.party i) r)
    settled := if f then fun a => if a ∈ r.attempts ∧ st.settled a = none then some r.msg else st.settled a else st.settled
    signed := if f then signs r.msg r.attempts st.settled st.signed else st.signed }
variable (C) in
/-- The start fills the quorum. -/
def Fires (st : State Γ τ) (i : Fin Γ.N) (r : Request Γ) : Prop := Quorum C (put st i (startAt (st.party i) r)) r
variable {st : State Γ τ} {i j : Fin Γ.N} {r r' : Request Γ} {f : Prop} {n : ℕ} {v : List Reply} {l : List (Refusal Γ)}
theorem began_pos (h : f) : began st i r f =
    settleAll r.attempts r.msg (put st i (startAt (st.party i) r)) (signs r.msg r.attempts st.settled st.signed) st.values := by
  simp only [began, if_pos h]; rfl
theorem began_neg (h : ¬ f) : began st i r f = put st i (startAt (st.party i) r) := by simp only [began, if_neg h]; rfl
theorem settles_eq {st : State Γ (Held ρ)} (A : Mat) (s : Pair) {d : Decidable f} :
    (if f then (Answer.done (ρ := ρ), ·) <$> settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r (put st i (startAt (st.party i) r))
      else pure (.done, put st i (startAt (st.party i) r))) = pure (.done, began st i r f) := by
  by_cases h : f
  · rw [if_pos h, settle_eq, began_pos h]; rfl
  · rw [if_neg h, began_neg h]
variable {cap : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops}
theorem next_start (hi : i ∉ C) (h : MayStart st i r) : Next C cap E T st (began st i r (Fires C st i r)) := by
  by_cases f : Fires C st i r
  · rw [began_pos f]; exact .fire i r _ _ hi h f (signs_after _ _ _ _)
  · rw [began_neg f]; exact .start i r hi h f

/-! ## The runs after a start -/

theorem snoc_cases {α : Type} {l : List α} {a b : α} (h : (l ++ [a])[n]? = some b) : l[n]? = some b ∨ (n = l.length ∧ b = a) := by
  rw [List.getElem?_append] at h
  split_ifs at h with l
  · exact .inl h
  · obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact .inr ⟨by simp at k; omega, by simp⟩
theorem start_runs : ((began st i r f).party j).runs = if j = i then (st.party j).runs ++ [⟨r, [], true⟩] else (st.party j).runs := by
  by_cases e : j = i
  · subst e; simp [began, startAt]
  · simp [began, e]
theorem start_old {x} (h : (st.party j).runs[n]? = some x) : ((began st i r f).party j).runs[n]? = some x := by
  rw [start_runs]
  split_ifs
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  · exact h
theorem start_new : ((began st i r f).party i).runs[(st.party i).runs.length]? = some ⟨r, [], true⟩ := by simp [start_runs]
theorem start_mem {x} (h : x ∈ ((began st i r f).party j).runs) : x ∈ (st.party j).runs ∨ x = ⟨r, [], true⟩ := by
  rw [start_runs] at h
  split_ifs at h
  · simpa using h
  · exact .inl h
theorem start_has (h : Has (began st i r f) j r') : Has st j r' ∨ r' = r :=
  let ⟨x, hx, e⟩ := h; (start_mem hx).imp (fun k => ⟨x, k, e⟩) fun k => by rw [← e, k]
theorem start_sent (e : v ≠ []) (h : HasSent (began st i r f) j r' v) : HasSent st j r' v := by
  obtain ⟨x, hx, k⟩ := h
  rcases start_mem hx with hx | rfl
  · exact ⟨x, hx, k⟩
  · exact (e (List.prefix_nil.1 k.2)).elim
theorem not_has (R : Runs st i) (h : MayStart st i r) : ¬ Has st i r := by
  rintro ⟨x, hx, rfl⟩
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h.2.2.1
  exact (R.ready (MayStart.ready h a ha)).2.2 n x hx ha
theorem audit_runs : ((put st i (auditAt (st.party i) l)).party j).runs = (st.party j).runs := by
  by_cases e : j = i
  · subst e; simp [put, auditAt]
  · simp [put, e]
theorem audit_new : l ∈ ((put st i (auditAt (st.party i) l)).party i).audits := by simp [put, auditAt]
theorem not_audited (h : (st.party i).MayAudit l) : l ∉ (st.party i).audits := fun k =>
  let ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h.1; (h.2.2.2 y hy).2.2 l k (List.mem_map.2 ⟨y, hy, rfl⟩)
/-- What a search in a list returns lies in the list. -/
theorem found_mem {α β : Type} {L : List β} {p : α → β → Bool} {l : List α} {ys : List β} (h : l.mapM (fun a => L.find? (p a)) = some ys) :
    ∀ y ∈ ys, y ∈ L := by
  induction l generalizing ys with
  | nil => obtain rfl : [] = ys := by simpa using h
           simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [List.mem_of_find?_eq_some hb, ih hbs y hy]
end Pure

/-! ## The two forms of the rules -/

variable {X : Setup} {st : X.St} {i : X.G.H} {r : Request X.Γ} {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out}
  {l : List (Refusal X.Γ)}
theorem memory_start (h : i ∉ X.C ∧ MayStart st i r) :
    memory (G := X.G) X.ρ X.cap hash X.a X.s (.start i r) st = pure (.done, began st i r (Fires X.C st i r)) :=
  (if_pos h).trans (settles_eq _ _)
theorem memory_start_no (h : ¬ (i ∉ X.C ∧ MayStart st i r)) :
    memory (G := X.G) X.ρ X.cap hash X.a X.s (.start i r) st = pure (.refused, st) := if_neg h
theorem engine_start (h : i ∉ X.C ∧ MayStart st i r) : X.engine (.start i r) st = .pure (.done, began st i r (Fires X.C st i r)) :=
  (congrArg LowerBounds.Exact.law ((if_pos h).trans (settles_eq _ _))).trans (LowerBounds.Exact.law_pure _)
theorem engine_start_no (h : ¬ (i ∉ X.C ∧ MayStart st i r)) : X.engine (.start i r) st = .pure (.refused, st) :=
  (congrArg LowerBounds.Exact.law (if_neg h)).trans (LowerBounds.Exact.law_pure _)
theorem memory_audit (h : i ∉ X.C ∧ (st.party i).MayAudit l) :
    memory (G := X.G) X.ρ X.cap hash X.a X.s (.audit i l) st = pure (.done, put st i (auditAt (st.party i) l)) := if_pos h
theorem memory_audit_no (h : ¬ (i ∉ X.C ∧ (st.party i).MayAudit l)) :
    memory (G := X.G) X.ρ X.cap hash X.a X.s (.audit i l) st = pure (.refused, st) := if_neg h
theorem engine_audit (h : i ∉ X.C ∧ (st.party i).MayAudit l) :
    X.engine (.audit i l) st = .pure (.done, put st i (auditAt (st.party i) l)) :=
  (congrArg LowerBounds.Exact.law (if_pos h)).trans (LowerBounds.Exact.law_pure _)
theorem engine_audit_no (h : ¬ (i ∉ X.C ∧ (st.party i).MayAudit l)) : X.engine (.audit i l) st = .pure (.refused, st) :=
  (congrArg LowerBounds.Exact.law (if_neg h)).trans (LowerBounds.Exact.law_pure _)
end ExactSeeds.Robust.Proof.Start
