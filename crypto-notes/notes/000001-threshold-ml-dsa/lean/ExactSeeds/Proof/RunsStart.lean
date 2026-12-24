import ExactSeeds.Proof.RunsLooks
/-! # The start of a run, its round of approval, and the whole run -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : RunReq E.Γ.N} {n : ℕ} {st s : E.St}
/-- The memory of a party that has started the run. -/
def started (r : RunReq E.Γ.N) (p : Local E.Γ.N) : Local E.Γ.N :=
  { p with
    ready := fun a => if a ∈ r.attempts then false else p.ready a
    hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
    runs := p.runs ++ [⟨r, !E.Γ.approval || r.again, [], true⟩] }
/-- The memory of a party that has passed the round of approval. -/
def agreed (r : RunReq E.Γ.N) (n : ℕ) (p : Local E.Γ.N) : Local E.Γ.N :=
  { p with runs := p.runs.set n ⟨r, true, [], true⟩, tokens := (r.msg, r.O, r.S) :: p.tokens }
/-- The memory of a party that is about to send Top. -/
def begun (r : RunReq E.Γ.N) (n : ℕ) (p : Local E.Γ.N) : Local E.Γ.N :=
  if E.Γ.approval = true ∧ r.again = false then agreed r n (started r p) else started r p

/-- All honest online parties may start the run as their run `n`, and its attempts still own their kept parts. -/
structure Ready (r : RunReq E.Γ.N) (n : ℕ) (st : E.St) : Prop where
  online : Online r
  may : ∀ j ∈ r.O \ E.C, MayStart E.Γ st j r
  length : ∀ j ∈ r.O \ E.C, (st.party j).runs.length = n
  own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x
  clean : Clean st
theorem mayStart_congr {j} (h : MayStart E.Γ st j r) (e : s.party j = st.party j) (e' : s.batches = st.batches) :
    MayStart E.Γ s j r := by
  unfold MayStart State.From at h ⊢
  rw [e, e']; exact h
theorem Ready.sub (h : Ready r n st) : r.S ⊆ r.O := let ⟨j, hj⟩ := h.online.honest; (h.may j hj).2.2.1

/-- Each party of `D` has applied `f`, and attempts have settled. -/
def Moved (r : RunReq E.Γ.N) (st : E.St) (D : Finset (Fin E.Γ.N)) (f : Local E.Γ.N → Local E.Γ.N) (s : E.St) : Prop :=
  s = { E.putAll st D fun _ => f with settled := s.settled, signed := s.signed } ∧ Settles r.msg st s
theorem Moved.party {D f} (h : Moved r st D f s) : s.party = (E.putAll st D fun _ => f).party := by rw [h.1]
theorem Moved.step {D f j s'} (h : Moved r st D f s) (nj : j ∉ D)
    (e : s' = { { s with party := update s.party j (f (s.party j)) } with settled := s'.settled, signed := s'.signed })
    (e' : Settles r.msg { s with party := update s.party j (f (s.party j)) } s') : Moved r st (insert j D) f s' := by
  refine ⟨?_, h.2.trans ((Settles.of_eq (s := s) (s' := { s with party := update s.party j (f (s.party j)) }) rfl rfl).trans e')⟩
  rw [e, h.party, putAll_out nj, update_putAll (f := fun _ => f), h.1]
  rfl

theorem ends_starts (h : Ready r n st) : E.Ends (toAll E.Γ E.ρ E.C r.O (.start · r)) st fun _ s =>
    Moved r st (r.O \ E.C) (started r) s ∧ ((E.Γ.approval = true → r.again = true) → ∀ a ∈ r.attempts, s.settled a ≠ none) := by
  refine ends_mono (ends_toAll r.O _ (fun D _ s => Moved r st D (started r) s ∧
    (D = r.O \ E.C → (E.Γ.approval = true → r.again = true) → ∀ a ∈ r.attempts, s.settled a ≠ none))
    ⟨⟨by simp, .of_eq rfl rfl⟩, fun e => absurd e.symm h.online.honest.ne_empty⟩ fun D _ j hj nj _ s ⟨m, _⟩ => ?_)
    fun _ _ x => ⟨x.1, x.2 rfl⟩
  have may : j ∉ E.C ∧ MayStart E.Γ s j r :=
    ⟨(mem_sdiff.1 hj).2, mayStart_congr (h.may j hj) (by rw [m.party, putAll_out nj]) (by rw [m.1]; rfl)⟩
  set s1 : E.St := { s with party := update s.party j (started r (s.party j)) }
  by_cases c : if E.Γ.approval then r.again = true else Started E.Γ E.C s1 (if E.Γ.fixed then r.S else r.O) r
  · obtain ⟨s', e, e1, e2, e3⟩ := settle_eq r s1
    refine ends_ask (o := .done) (st' := s') ((if_pos may).trans ((if_pos c).trans ?_)) ⟨m.step nj e1 e2, fun _ _ => e3⟩
    erw [e]; rfl
  · have m' : Moved r st (insert j D) (started r) s1 := m.step nj rfl (.of_eq rfl rfl)
    refine ends_ask (o := .done) (st' := s1) ((if_pos may).trans (if_neg c)) ⟨m', fun all ap => absurd ?_ c⟩
    split_ifs with a f
    · exact ap a
    all_goals
      intro i hi hc
      have hi' : i ∈ insert j D := all ▸ mem_sdiff.2 ⟨by first | exact h.sub hi | exact hi, hc⟩
      exact ⟨⟨r, !E.Γ.approval || r.again, [], true⟩, by rw [m'.party, putAll_in hi']; simp [started], rfl⟩

theorem ends_approved (hon : Online r) (sub : r.S ⊆ r.O)
    (runs : ∀ j ∈ r.O \ E.C, (st.party j).runs[n]? = some ⟨r, false, [], true⟩) :
    E.Ends (toAll E.Γ E.ρ E.C r.O (.approved · n)) st fun _ s =>
      Moved r st (r.O \ E.C) (agreed r n) s ∧ ∀ a ∈ r.attempts, s.settled a ≠ none := by
  refine ends_mono (ends_toAll r.O _ (fun D _ s => Moved r st D (agreed r n) s ∧
    (D.Nonempty → ∀ a ∈ r.attempts, s.settled a ≠ none))
    ⟨⟨by simp, .of_eq rfl rfl⟩, fun e => absurd e not_nonempty_empty⟩ fun D _ j hj nj _ s ⟨m, _⟩ => ?_)
    fun _ _ x => ⟨x.1, x.2 hon.honest⟩
  have hr : (s.party j).runs[n]? = some ⟨r, false, [], true⟩ := by rw [m.party, putAll_out nj]; exact runs j hj
  have all : j ∉ E.C ∧ Started E.Γ E.C s r.S r := ⟨(mem_sdiff.1 hj).2, fun i hi hc => by
    have hi' := runs i (mem_sdiff.2 ⟨sub hi, hc⟩)
    rw [m.party]
    by_cases c : i ∈ D
    · rw [putAll_in c]
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi').1), rfl⟩
    · rw [putAll_out c]; exact ⟨_, List.mem_of_getElem? hi', rfl⟩⟩
  obtain ⟨s', e, e1, e2, e3⟩ := settle_eq r { s with party := update s.party j (agreed r n (s.party j)) }
  refine ends_ask (o := .done) (st' := s') ?_ ⟨m.step nj e1 e2, fun _ => e3⟩
  simp only [Scene.host, Protocol.host, hr, if_pos all]
  erw [e]; rfl

/-- The output of a run on the values `h`. -/
def output (r : RunReq E.Γ.N) (h : Held E.ρ) : Option Sig := result r h (E.five r h) (unmarked r [E.φ0 r h, E.φ1 r h]) 0
/-- What a whole run leaves. -/
structure Ran (r : RunReq E.Γ.N) (n : ℕ) (st : E.St) (p : Option Sig × List Reply) (s : E.St) : Prop where
  out : p.1 = output r st.values
  given : ∀ y, y ∈ s.given ↔ y ∈ st.given ∨ ∃ σ ∈ p.1, y = (r.msg, σ)
  settles : Settles r.msg st s
  settled : ∀ a ∈ r.attempts, s.settled a ≠ none
  same : s.values = st.values ∧ s.batches = st.batches ∧ s.count = st.count ∧ s.owner = st.owner
  clean : Clean s
  others : ∀ j ∉ r.O \ E.C, s.party j = st.party j
  three : p.2.length = 3 ↔ unmarked r [E.φ0 r st.values] = []
  closed : p.2.length = 3 → ∀ j ∈ r.O \ E.C, s.party j = (begun r n (st.party j)).closeRun E.Γ n ⟨r, true, p.2, true⟩

theorem ends_run (h : Ready r n st) : E.Ends (run E.H E.Γ E.ρ E.C E.pk r n) st (Ran r n st) := by
  have go {s : E.St} (m : Moved r st (r.O \ E.C) (begun r n) s) (set : ∀ a ∈ r.attempts, s.settled a ≠ none)
      (runs : ∀ j ∈ r.O \ E.C, (begun r n (st.party j)).runs[n]? = some ⟨r, true, [], true⟩) :
      E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (6 * r.attempts.length + 6) [] .done) s (Ran r n st) := by
    have e0 : E.stepAt r [] = .top := by simp only [Scene.stepAt, step]
    have val : s.values = st.values := by rw [m.1]; rfl
    refine ends_mono (ends_rounds h.online ⟨fun j hj => by rw [m.party, putAll_in hj, e0]; exact runs j hj, by rw [e0]; rfl,
      by rw [e0]; exact List.nil_subset _, by simp [e0, Scene.givenOf], rfl, fun _ _ => rfl, by rw [m.1]; exact h.clean⟩
      (by rw [m.1]; exact h.own) set) fun p s' ⟨⟨d1, ⟨o, a⟩, d2⟩, t, c⟩ => ?_
    rw [val] at d1 d2 t
    refine ⟨d1, fun y => ?_, m.2.trans (.of_eq a.settled (by rw [a.frame])), a.settled ▸ set, ?_, a.clean, fun j hj => ?_, t,
      fun x j hj => by rw [c x j hj, m.party, putAll_in hj]⟩
    · rw [a.given, val, d2, ← d1, m.1]
      cases p.1 <;> simp [Scene.putAll]
    · rw [a.frame, m.1]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [a.others j hj, m.party, putAll_out hj]
  have last j (hj : j ∈ r.O \ E.C) : (started r (st.party j)).runs[n]? = some ⟨r, !E.Γ.approval || r.again, [], true⟩ := by
    rw [← h.length j hj]; simp [started]
  refine ends_bind (ends_starts h) fun _ s ⟨m, set⟩ => ?_
  by_cases c : E.Γ.approval = true ∧ r.again = false
  · rw [if_pos c]
    refine ends_bind (ends_approved h.online h.sub fun j hj => ?_) fun _ s' ⟨m', set'⟩ => go ⟨?_, m.2.trans m'.2⟩ set' fun j hj => ?_
    · rw [m.party, putAll_in hj, last j hj, c.1, c.2]; rfl
    · rw [m'.1, m.1]
      simp only [Scene.putAll, begun, if_pos c]
      congr 1
      funext j
      split_ifs <;> rfl
    · rw [begun, if_pos c]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (last j hj)).1
  · rw [if_neg c]
    have c' : E.Γ.approval = true → r.again = true := fun a => by simpa [a] using c
    refine ends_bind (ends_pure (Post := fun _ s' => s' = s) rfl) fun _ _ e => e ▸ go ?_ (set c') fun j hj => ?_
    · rw [show begun r n = started r from funext fun p => if_neg c]; exact m
    · rw [begun, if_neg c, last j hj]
      cases a : E.Γ.approval <;> simp_all
end ExactSeeds.Proof.Runs
