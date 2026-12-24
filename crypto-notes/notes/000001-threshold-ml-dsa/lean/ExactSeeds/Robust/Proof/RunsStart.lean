import ExactSeeds.Robust.Proof.RunsLooks
/-! # The start of a run, and the whole run -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : Request E.Γ} {n : ℕ} {st s : E.St}
/-- The memory of a party that has started the run. -/
def started (r : Request E.Γ) (p : Local E.Γ) : Local E.Γ :=
  { p with
    ready := fun a => if a ∈ r.attempts then false else p.ready a
    hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
    runs := p.runs ++ [⟨r, [], true⟩] }

/-- All honest online parties may start the run as their run `n`, and its attempts still own their kept parts. -/
structure Ready (r : Request E.Γ) (n : ℕ) (st : E.St) : Prop where
  online : Online r
  may : ∀ j ∈ r.O \ E.C, MayStart st j r
  length : ∀ j ∈ r.O \ E.C, (st.party j).runs.length = n
  own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x
  clean : Clean st
theorem mayStart_congr {j} (h : MayStart st j r) (e : s.party j = st.party j) (e' : s.batches = st.batches) :
    MayStart s j r := by
  unfold MayStart State.preparers at h ⊢
  rw [e, e']; exact h
theorem Ready.pos (h : Ready r n st) : 0 < r.attempts.length :=
  let ⟨j, hj⟩ := h.online.honest; List.length_pos_iff.2 (h.may j hj).2.2.1

/-- Each party of `D` has applied `f`, and attempts have settled. -/
def Moved (r : Request E.Γ) (st : E.St) (D : Finset (Fin E.Γ.N)) (f : Local E.Γ → Local E.Γ) (s : E.St) : Prop :=
  s = { E.putAll st D fun _ => f with settled := s.settled, signed := s.signed } ∧ Settles r.msg st s
theorem Moved.party {D f} (h : Moved r st D f s) : s.party = (E.putAll st D fun _ => f).party := by rw [h.1]
theorem Moved.step {D f j s'} (h : Moved r st D f s) (nj : j ∉ D)
    (e : s' = { { s with party := update s.party j (f (s.party j)) } with settled := s'.settled, signed := s'.signed })
    (e' : Settles r.msg { s with party := update s.party j (f (s.party j)) } s') : Moved r st (insert j D) f s' := by
  refine ⟨?_, h.2.trans ((Settles.of_eq (s := s) (s' := { s with party := update s.party j (f (s.party j)) }) rfl rfl).trans e')⟩
  rw [e, h.party, putAll_out nj, update_putAll (f := fun _ => f), h.1]
  rfl

/-- All honest online parties start. The attempts have settled by the last start, since the quorum is then reached. -/
theorem ends_starts (h : Ready r n st) : E.Ends (toAll E.Γ E.ρ E.C r.O (.start · r)) st fun _ s =>
    Moved r st (r.O \ E.C) (started r) s ∧ ∀ a ∈ r.attempts, s.settled a ≠ none := by
  refine ends_mono (ends_toAll r.O _ (fun D _ s => Moved r st D (started r) s ∧
    (D = r.O \ E.C → ∀ a ∈ r.attempts, s.settled a ≠ none))
    ⟨⟨by simp, .of_eq rfl rfl⟩, fun e => absurd e.symm h.online.honest.ne_empty⟩ fun D _ j hj nj _ s ⟨m, _⟩ => ?_)
    fun _ _ x => ⟨x.1, x.2 rfl⟩
  have may : j ∉ E.C ∧ MayStart s j r :=
    ⟨(mem_sdiff.1 hj).2, mayStart_congr (h.may j hj) (by rw [m.party, putAll_out nj]) (by rw [m.1]; rfl)⟩
  set s1 : E.St := { s with party := update s.party j (started r (s.party j)) }
  by_cases c : Quorum E.C s1 r
  · obtain ⟨s', e, e1, e2, e3⟩ := settle_eq r s1
    refine ends_ask (o := .done) (st' := s') ((if_pos may).trans ((if_pos c).trans ?_)) ⟨m.step nj e1 e2, fun _ => e3⟩
    erw [e]; rfl
  · have m' : Moved r st (insert j D) (started r) s1 := m.step nj rfl (.of_eq rfl rfl)
    refine ends_ask (o := .done) (st' := s1) ((if_pos may).trans (if_neg c)) ⟨m', fun all => absurd ?_ c⟩
    unfold Quorum
    rw [filter_true_of_mem fun i hi => or_iff_not_imp_left.2 fun hc => ?_]
    · exact h.online.card
    · exact ⟨⟨r, [], true⟩, by rw [m'.party, putAll_in (all ▸ mem_sdiff.2 ⟨hi, hc⟩)]; simp [started], rfl⟩

/-- The output of a run on the values `h`. -/
def output (r : Request E.Γ) (h : Held E.ρ) : Option Sig :=
  result r h (E.five r h) (r.unmarked [E.φ0 r h, E.φ1 r h]) (List.range r.gates.length)
/-- What a whole run leaves. -/
structure Ran (r : Request E.Γ) (n : ℕ) (st : E.St) (p : Option Sig × List Reply) (s : E.St) : Prop where
  out : p.1 = output r st.values
  given : ∀ y, y ∈ s.given ↔ y ∈ st.given ∨ ∃ σ ∈ p.1, y = (r.msg, σ)
  settles : Settles r.msg st s
  settled : ∀ a ∈ r.attempts, s.settled a ≠ none
  same : s.values = st.values ∧ s.batches = st.batches ∧ s.count = st.count ∧ s.owner = st.owner
  clean : Clean s
  others : ∀ j ∉ r.O \ E.C, s.party j = st.party j
  three : p.2.length = 3 ↔ r.unmarked [E.φ0 r st.values] = []
  closed : p.2.length = 3 → ∀ j ∈ r.O \ E.C,
    s.party j = { (started r (st.party j)).closeRun n ⟨r, p.2, true⟩ with refused := (s.party j).refused }
  audits : ∀ j ∈ r.O \ E.C, (s.party j).audits = (st.party j).audits ∧
    ∀ y, y ∈ (s.party j).refused ↔ y ∈ (st.party j).refused ∨ Closes r p.2 y
  last : Gated r → Last r st.values p s

theorem ends_run (h : Ready r n st) : E.Ends (run E.H E.Γ E.ρ E.C E.pk r n) st (Ran r n st) := by
  refine ends_bind (ends_starts h) fun _ s ⟨m, set⟩ => ?_
  have runs j (hj : j ∈ r.O \ E.C) : (started r (st.party j)).runs[n]? = some ⟨r, [], true⟩ := by
    rw [← h.length j hj]; simp [started]
  have e0 : E.stepAt r [] = .top := by simp only [Scene.stepAt, Request.step]
  have val : s.values = st.values := by rw [m.1]; rfl
  refine ends_mono (ends_rounds h.online ⟨fun j hj => by rw [m.party, putAll_in hj, e0]; exact runs j hj, by rw [e0]; rfl,
    by rw [e0]; exact List.nil_subset _, by simp [e0, Scene.givenOf], rfl, fun _ _ => rfl, by rw [m.1]; exact h.clean,
    fun _ _ => ⟨rfl, by simp [Closes]⟩⟩ (by rw [m.1]; exact h.own) set h.pos) fun p s' ⟨⟨d1, ⟨o, a⟩, d2⟩, t, c, l⟩ => ?_
  rw [val] at d1 d2 t l
  refine ⟨d1, fun y => ?_, m.2.trans (.of_eq a.settled (by rw [a.frame])), a.settled ▸ set, ?_, a.clean, fun j hj => ?_, t,
    fun x j hj => by rw [c x j hj, m.party, putAll_in hj], fun j hj => ?_, l⟩
  · rw [a.given, val, d2, ← d1, m.1]
    cases p.1 <;> simp [Scene.putAll]
  · rw [a.frame, m.1]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [a.others j hj, m.party, putAll_out hj]
  · have := a.audits j hj
    rwa [m.party, putAll_in hj] at this
end ExactSeeds.Robust.Proof.Runs
