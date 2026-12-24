import ExactSeeds.SlotRuns.Proof.Facts
import LowerBounds.Exact.Proof.Law
/-! The rules at a start and at the pass of a round of approval, as functions of the state. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Start
open Classical Finset Function Common Engine Protocol Setup
open ExactSeeds.Proof

/-- The signed messages after the attempts of a list have settled. -/
def signs (msg : Bytes) : List Name → (Name → Option Bytes) → List Bytes → List Bytes
  | [], _, l => l
  | a :: as, s, l => if s a = none then signs msg as (update s a (some msg)) (msg :: l) else signs msg as s l
section Pure
variable {Γ : Profile} {ρ : Rule} {Q : Type} {R : Q → Type} {C : Finset (Fin Γ.N)} {τ : Type}
theorem settle_eq (A : Mat) (s : Pair) (r : RunReq Γ.N) (st : State Γ.N (Held ρ)) :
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
/-- The state with a new memory at party `i`, in which the attempts of `r` have settled if `f` holds. -/
def began (st : State Γ.N τ) (i : Fin Γ.N) (p : Local Γ.N) (r : RunReq Γ.N) (f : Prop) : State Γ.N τ :=
  { st with
    party := update st.party i p
    settled := if f then fun a => if a ∈ r.attempts ∧ st.settled a = none then some r.msg else st.settled a else st.settled
    signed := if f then signs r.msg r.attempts st.settled st.signed else st.signed }
variable {st : State Γ.N τ} {i j : Fin Γ.N} {r r' : RunReq Γ.N} {f : Prop} {p : Local Γ.N} {n n' : ℕ} {v w : List Reply}
theorem began_pos (h : f) : began st i p r f =
    settleAll r.attempts r.msg (put st i p) (signs r.msg r.attempts st.settled st.signed) st.values := by
  simp only [began, if_pos h]; rfl
theorem began_neg (h : ¬ f) : began st i p r f = put st i p := by simp only [began, if_neg h]; rfl
theorem settles_eq {st : State Γ.N (Held ρ)} (A : Mat) (s : Pair) {f' : Prop} {d : Decidable f'} (e : f' ↔ f) :
    (if f' then (Answer.done (ρ := ρ), ·) <$> settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r (put st i p)
      else pure (.done, put st i p)) = pure (.done, began st i p r f) := by
  by_cases h : f
  · rw [if_pos (e.2 h), settle_eq, began_pos h]; rfl
  · rw [if_neg (mt e.1 h), began_neg h]
variable {cap : ℕ} {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops}
theorem next_start (hi : i ∉ C) (h : MayStart Γ st i r) : Next Γ C cap E T st
    (began st i (startAt Γ (st.party i) r) r (Fires Γ C (put st i (startAt Γ (st.party i) r)) r)) := by
  by_cases f : Fires Γ C (put st i (startAt Γ (st.party i) r)) r
  · rw [began_pos f]; exact .fire i r _ _ hi h f (signs_after _ _ _ _)
  · rw [began_neg f]; exact .start i r hi h f
theorem next_approved (hi : i ∉ C) (h : (st.party i).runs[n]? = some ⟨r, false, v, true⟩) (s : Started Γ C st r.S r) :
    Next Γ C cap E T st (began st i (approvedAt (st.party i) n r v) r True) := by
  rw [began_pos trivial]; exact .approved i n r v _ _ h hi s (signs_after _ _ _ _)

/-! ## The runs after a start -/

theorem snoc_cases {α : Type} {g : Fin Γ.N → List α} {a b : α} (h : (update g i (g i ++ [a]) j)[n]? = some b) :
    (g j)[n]? = some b ∨ (j = i ∧ n = (g i).length ∧ b = a) := by
  by_cases e : j = i
  · subst e
    rw [update_self, List.getElem?_append] at h
    split_ifs at h with l
    · exact .inl h
    · obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr ⟨rfl, by simp at k; omega, by simp⟩
  · exact .inl (by rwa [update_of_ne e] at h)
theorem start_runs : ((began st i (startAt Γ (st.party i) r) r f).party j).runs =
    update (fun j => (st.party j).runs) i ((st.party i).runs ++ [⟨r, !Γ.approval || r.again, [], true⟩]) j := by
  by_cases e : j = i
  · subst e; simp [began, startAt]
  · simp [began, update_of_ne e]
theorem start_old {x} (h : (st.party j).runs[n]? = some x) :
    ((began st i (startAt Γ (st.party i) r) r f).party j).runs[n]? = some x := by
  rw [start_runs]
  by_cases e : j = i
  · subst e; rw [update_self, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  · rwa [update_of_ne e]
theorem start_new : ((began st i (startAt Γ (st.party i) r) r f).party i).runs[(st.party i).runs.length]? =
    some ⟨r, !Γ.approval || r.again, [], true⟩ := by simp [start_runs]
theorem start_mem {x} (h : x ∈ ((began st i (startAt Γ (st.party i) r) r f).party j).runs) :
    x ∈ (st.party j).runs ∨ (j = i ∧ x = ⟨r, !Γ.approval || r.again, [], true⟩) := by
  obtain ⟨n, h⟩ := List.getElem?_of_mem h
  rw [start_runs] at h
  exact (snoc_cases (g := fun j => (st.party j).runs) h).imp List.mem_of_getElem? fun k => ⟨k.1, k.2.2⟩
theorem start_has : Has (began st i (startAt Γ (st.party i) r) r f) j r' ↔ Has st j r' ∨ (j = i ∧ r' = r) := by
  refine ⟨fun ⟨x, hx, e⟩ => (start_mem hx).imp (fun k => ⟨x, k, e⟩) fun k => ⟨k.1, by rw [← e, k.2]⟩, ?_⟩
  rintro (⟨x, hx, e⟩ | ⟨rfl, rfl⟩)
  · exact let ⟨_, h⟩ := List.getElem?_of_mem hx; ⟨x, List.mem_of_getElem? (start_old h), e⟩
  · exact ⟨_, List.mem_of_getElem? start_new, rfl⟩
theorem start_sent (h : HasSent Γ (began st i (startAt Γ (st.party i) r) r f) j r' v) (e : v ≠ []) : HasSent Γ st j r' v := by
  obtain ⟨x, hx, k⟩ := h
  rcases start_mem hx with hx | ⟨-, rfl⟩
  · exact ⟨x, hx, k⟩
  · exact (e (List.prefix_nil.1 k.2.2)).elim
theorem start_tokens : ((began st i (startAt Γ (st.party i) r) r f).party j).tokens = (st.party j).tokens := by
  by_cases e : j = i
  · subst e; simp [began, startAt]
  · simp [began, update_of_ne e]
theorem not_has (R : Runs st i) (h : MayStart Γ st i r) : ¬ Has st i r := by
  rintro ⟨x, hx, rfl⟩
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h.2.2.2.2.1
  exact (R.ready (h.2.2.2.2.2.2.2.2.1 a ha)).2.2 n x hx ha

/-! ## The runs after the pass of a round of approval -/

theorem approved_runs : ((began st i (approvedAt (st.party i) n r v) r f).party j).runs =
    if j = i then (st.party j).runs.set n ⟨r, true, v, true⟩ else (st.party j).runs := by
  by_cases e : j = i
  · subst e; simp [began, approvedAt]
  · simp [began, e]
theorem approved_old (h : ¬ (j = i ∧ n' = n)) :
    ((began st i (approvedAt (st.party i) n r v) r f).party j).runs[n']? = (st.party j).runs[n']? := by
  rw [approved_runs]
  split_ifs with e
  · exact List.getElem?_set_ne fun k => h ⟨e, k.symm⟩
  · rfl
theorem approved_mem {x} (h : x ∈ ((began st i (approvedAt (st.party i) n r v) r f).party j).runs) :
    x ∈ (st.party j).runs ∨ (j = i ∧ x = ⟨r, true, v, true⟩) := by
  rw [approved_runs] at h
  split_ifs at h with e
  · exact (List.mem_or_eq_of_mem_set h).imp_right fun k => ⟨e, k⟩
  · exact .inl h
theorem approved_sent (h : HasSent Γ (began st i (approvedAt (st.party i) n r []) r f) j r' v) (e : v ≠ []) :
    HasSent Γ st j r' v := by
  obtain ⟨x, hx, k⟩ := h
  rcases approved_mem hx with hx | ⟨-, rfl⟩
  · exact ⟨x, hx, k⟩
  · exact (e (List.prefix_nil.1 k.2.2)).elim
theorem approved_tokens {y} (h : y ∈ ((began st i (approvedAt (st.party i) n r v) r f).party j).tokens) :
    y ∈ (st.party j).tokens ∨ y = (r.msg, r.O, r.S) := by
  by_cases e : j = i
  · subst e; simpa [began, approvedAt, or_comm] using h
  · exact .inl (by simpa [began, update_of_ne e] using h)
end Pure

/-! ## The two forms of the rules -/

variable {X : Setup} {st : X.St} {i : X.G.H} {r : RunReq X.Γ.N} {n : ℕ} {v : List Reply} {Q : Type} {R : Q → Type}
  {hash : Bytes → Prog Q R Out} {f : Prop}
theorem memory_start (h : i ∉ X.C ∧ MayStart X.Γ st i r)
    (e : (if X.Γ.approval then r.again ∧ ∃ r' : RunReq X.Γ.N, (r'.msg, r'.O, r'.S) = (r.msg, r.O, r.S) ∧
        Started X.Γ X.C (put st i (startAt X.Γ (st.party i) r)) r.S r'
      else Started X.Γ X.C (put st i (startAt X.Γ (st.party i) r)) (if X.Γ.fixed then r.S else r.O) r) ↔ f) :
    memory (G := X.G) X.ρ X.C X.cap hash X.a X.s (.start i r) st = pure (.done, began st i (startAt X.Γ (st.party i) r) r f) :=
  (if_pos h).trans (settles_eq _ _ e)
theorem memory_start_no (h : ¬ (i ∉ X.C ∧ MayStart X.Γ st i r)) :
    memory (G := X.G) X.ρ X.C X.cap hash X.a X.s (.start i r) st = pure (.refused, st) := if_neg h
theorem engine_start (h : i ∉ X.C ∧ MayStart X.Γ st i r) : X.engine (.start i r) st =
    .pure (.done, began st i (startAt X.Γ (st.party i) r) r (Fires X.Γ X.C (put st i (startAt X.Γ (st.party i) r)) r)) :=
  (congrArg LowerBounds.Exact.law ((if_pos h).trans (settles_eq _ _ Iff.rfl))).trans (LowerBounds.Exact.law_pure _)
theorem engine_start_no (h : ¬ (i ∉ X.C ∧ MayStart X.Γ st i r)) : X.engine (.start i r) st = .pure (.refused, st) :=
  (congrArg LowerBounds.Exact.law (if_neg h)).trans (LowerBounds.Exact.law_pure _)
theorem memory_approved (h : (st.party i).runs[n]? = some ⟨r, false, v, true⟩) (s : Started X.Γ X.C st r.S r) :
    memory (G := X.G) X.ρ X.C X.cap hash X.a X.s (.approved i n) st =
      pure (.done, began st i (approvedAt (st.party i) n r v) r True) := by
  simp only [memory, h]
  exact settles_eq _ _ (iff_true_intro s)
theorem engine_approved (hi : i ∉ X.C) (h : (st.party i).runs[n]? = some ⟨r, false, v, true⟩) (s : Started X.Γ X.C st r.S r) :
    X.engine (.approved i n) st = .pure (.done, began st i (approvedAt (st.party i) n r v) r True) := by
  refine (congrArg LowerBounds.Exact.law ?_).trans (LowerBounds.Exact.law_pure _)
  simp only [Protocol.host, h]
  rw [if_pos ⟨hi, s⟩, began_pos trivial]
  exact congrArg (Functor.map _) (settle_eq _ _ _ _)
end ExactSeeds.SlotRuns.Proof.Start
