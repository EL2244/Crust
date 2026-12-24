import Nunatak.Band.Proof.Protocol.Mac
/-! # Few false openings are checked

An honest signer checks at most one false opening in an attempt, and only after it has taken a message. Every step but
the first keeps each attempt's messages, and the first sets one message at most. So there are at most as many records
as signing requests. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- A relation between the attempts of two states: each attempt of the first has one at its place in the second related to
it, and each further attempt of the second meets `New`. -/
def StRel (Rr : AttemptRec M → AttemptRec M → Prop) (New : AttemptRec M → Prop) (st st' : State M) : Prop :=
  (∀ (k : ℕ) (t : AttemptRec M), st.attempts[k]? = some t → ∃ t', st'.attempts[k]? = some t' ∧ Rr t t') ∧
    (∀ (k : ℕ) (t' : AttemptRec M), st'.attempts[k]? = some t' → st.attempts.length ≤ k → New t')

section Rel
variable {Rr : AttemptRec M → AttemptRec M → Prop} {New : AttemptRec M → Prop}

theorem stRel_refl (hr : ∀ t, Rr t t) (st : State M) : StRel Rr New st st :=
  ⟨fun _ t h => ⟨t, h, hr t⟩, fun k t' h hk => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)⟩

theorem stRel_set (hr : ∀ t, Rr t t) {st st' : State M} {j : ℕ} {t t' : AttemptRec M} (h : st.attempts[j]? = some t)
    (e : st'.attempts = st.attempts.set j t') (ht : Rr t t') : StRel Rr New st st' := by
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨fun k u hu => ?_, fun k u hu hk => ?_⟩
  · rw [e]
    by_cases hkj : k = j
    · subst hkj; rw [h] at hu; cases hu; exact ⟨t', List.getElem?_set_self hlt, ht⟩
    · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hu, hr u⟩
  · rw [e] at hu
    have := (List.getElem?_eq_some_iff.1 hu).1
    simp at this; omega

theorem stRel_same (hr : ∀ t, Rr t t) {st st' : State M} (e : st'.attempts = st.attempts) : StRel Rr New st st' := by
  refine ⟨fun k u hu => ⟨u, by rw [e]; exact hu, hr u⟩, fun k u hu hk => ?_⟩
  rw [e] at hu
  exact absurd (List.getElem?_eq_some_iff.1 hu).1 (by omega)

theorem stRel_append (hr : ∀ t, Rr t t) {st st' : State M} {t : AttemptRec M} (e : st'.attempts = st.attempts ++ [t])
    (hn : New t) : StRel Rr New st st' := by
  refine ⟨fun k u hu => ⟨u, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hu).1]; exact hu, hr u⟩,
    fun k u hu hk => ?_⟩
  rw [e, List.getElem?_append_right hk] at hu
  have hk' : k - st.attempts.length = 0 := by
    have := (List.getElem?_eq_some_iff.1 hu).1; simp at this; omega
  rw [hk'] at hu; simp at hu; subst hu; exact hn
end Rel

/-- What every step keeps of an attempt: its roles and openings, each message taken, and each stop. -/
def Keeps (t t' : AttemptRec M) : Prop :=
  t'.roles = t.roles ∧ t'.own = t.own ∧ (∀ i, t.message i ≠ none → t'.message i = t.message i) ∧
    (∀ i, t.stopped i = true → t'.stopped i = true)

theorem keeps_refl (t : AttemptRec M) : Keeps t t := ⟨rfl, rfl, fun _ _ => rfl, fun _ h => h⟩

theorem keeps_of {t t' : AttemptRec M} (h1 : t'.roles = t.roles) (h2 : t'.own = t.own) (h3 : t'.message = t.message)
    (h4 : ∀ i, t.stopped i = true → t'.stopped i = true) : Keeps t t' := ⟨h1, h2, fun _ _ => by rw [h3], h4⟩

theorem stop_mono (f : Signer → Bool) (i : Signer) : ∀ k, f k = true → update f i true k = true := by
  intro k h
  by_cases hk : k = i
  · subst hk; simp
  · rw [update_of_ne hk]; exact h

theorem keeps_msg' {c : Corruption} {t t' : AttemptRec M} {i : Signer} {msg : Bytes}
    (h0 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none)
    (h1 : t'.roles = t.roles) (h2 : t'.own = t.own) (h3 : t'.message = update t.message i (some msg))
    (h4 : t'.stopped = t.stopped) : Keeps t t' := by
  have h := h0.2
  refine ⟨h1, h2, fun k hk => ?_, fun k hk => by rw [h4]; exact hk⟩
  rw [h3]
  by_cases hki : k = i
  · subst hki; exact absurd h hk
  · exact update_of_ne hki _ _

theorem keeps_stop (t : AttemptRec M) (i : Signer) : Keeps t (t.stop i) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun k h => ?_⟩
  simp only [AttemptRec.stop]
  by_cases hk : k = i
  · subst hk; simp
  · rw [update_of_ne hk]; exact h

theorem keeps_msg (t : AttemptRec M) (i : Signer) (msg : Bytes) (h : t.message i = none) :
    Keeps t { t with message := update t.message i (some msg) } := by
  refine ⟨rfl, rfl, fun k hk => ?_, fun _ h => h⟩
  by_cases hki : k = i
  · subst hki; exact absurd h hk
  · exact update_of_ne hki _ _

/-- A step keeps each attempt's messages. -/
abbrev SameMsg (t t' : AttemptRec M) : Prop := t'.message = t.message

/-- A new attempt has no message. -/
abbrev NoMsg (t : AttemptRec M) : Prop := ∀ i, t.message i = none

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **Every step keeps each attempt's roles, openings, messages taken and stops**, and a new attempt has no message. -/
theorem partiesI_keeps (x : Ask M) (st : State M) :
    Leaves (fun r => StRel Keeps NoMsg st r.2) (partiesI W c a s piece (.inr x) st) := by
  cases x
  case step1 j i msg =>
    simp only [partiesI]
    split
    · exact leaves_pure (stRel_same keeps_refl (by rfl))
    split
    · split
      · refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
        exact leaves_pure (stRel_set keeps_refl (by assumption) (by rfl) (by exact keeps_msg' (by assumption) rfl rfl rfl rfl))
      · exact leaves_pure (stRel_set keeps_refl (by assumption) (by rfl) (by exact keeps_msg' (by assumption) rfl rfl rfl rfl))
    · exact leaves_pure (stRel_same keeps_refl (by rfl))
  all_goals simp only [partiesI, parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (stRel_same keeps_refl (by rfl))
      | exact leaves_pure (stRel_set keeps_refl (by assumption) (by rfl) (by exact keeps_of rfl rfl rfl (fun _ h => h)))
      | exact leaves_pure (stRel_set keeps_refl (by assumption) (by rfl) (by exact keeps_of rfl rfl rfl (stop_mono _ _)))
      | exact leaves_pure (stRel_set keeps_refl (by assumption) (by rfl) (by exact keeps_msg' (by assumption) rfl rfl rfl rfl))
      | exact leaves_pure (stRel_append keeps_refl (by rfl) (fun _ => rfl)))

/-- The ask gives a message to an honest signer. -/
def Ask.isStep1 : Ask M → Bool
  | .step1 .. => true
  | _ => false

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **Every step but the first keeps each attempt's messages.** -/
theorem partiesI_sameMsg (x : Ask M) (hx : x.isStep1 = false) (st : State M) :
    Leaves (fun r => StRel SameMsg NoMsg st r.2) (partiesI W c a s piece (.inr x) st) := by
  cases x <;> simp only [Ask.isStep1, Bool.true_eq_false] at hx <;> simp only [partiesI, parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (stRel_same (Rr := SameMsg) (New := NoMsg) (fun _ => rfl) (by rfl))
      | exact leaves_pure (stRel_set (Rr := SameMsg) (New := NoMsg) (fun _ => rfl) (by assumption) (by rfl) (by rfl))
      | exact leaves_pure (stRel_append (Rr := SameMsg) (New := NoMsg) (fun _ => rfl) (by rfl) (fun _ => rfl)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The first step changes the messages of its own attempt alone. -/
theorem partiesI_step1_msg (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) :
    Leaves (fun r => r.2.attempts.length = st.attempts.length ∧ ∀ k, k ≠ j → r.2.attempts[k]? = st.attempts[k]?)
      (partiesI W c a s piece (.inr (.step1 j i msg)) st) := by
  have hset : ∀ (st' : State M) (t' : AttemptRec M), st'.attempts = st.attempts.set j t' →
      st'.attempts.length = st.attempts.length ∧ ∀ k, k ≠ j → st'.attempts[k]? = st.attempts[k]? := fun st' t' e =>
    ⟨by rw [e, List.length_set], fun k hk => by rw [e, List.getElem?_set_ne (Ne.symm hk)]⟩
  simp only [partiesI]
  split
  · exact leaves_pure ⟨rfl, fun _ _ => rfl⟩
  split
  · split
    · refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
      exact leaves_pure (hset _ _ rfl)
    · exact leaves_pure (hset _ _ rfl)
  · exact leaves_pure ⟨rfl, fun _ _ => rfl⟩
end Steps

/-! ## The count of attempts with a message -/

/-- The number of attempts in which some signer has taken a message. -/
def msgCount (st : State M) : ℕ :=
  ((Finset.range st.attempts.length).filter fun k =>
    ∃ t, st.attempts[k]? = some t ∧ (t.message 0 ≠ none ∨ t.message 1 ≠ none)).card

theorem msgCount_le_of_same {st st' : State M} (h : StRel SameMsg NoMsg st st') : msgCount st' ≤ msgCount st := by
  refine Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ e => e)
  intro k hk
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk ⊢
  obtain ⟨hk1, t', ht', hm⟩ := hk
  by_cases hlt : k < st.attempts.length
  · obtain ⟨t, ht⟩ : ∃ t, st.attempts[k]? = some t := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨t'', ht'', hs⟩ := h.1 k t ht
    rw [ht'] at ht''; cases ht''
    exact ⟨hlt, t, ht, by simpa [SameMsg, hs] using hm⟩
  · have := h.2 k t' ht' (by omega)
    simp [NoMsg] at this
    simp [this] at hm

theorem msgCount_step1 {st st' : State M} {j : ℕ} (hl : st'.attempts.length = st.attempts.length)
    (h : ∀ k, k ≠ j → st'.attempts[k]? = st.attempts[k]?) : msgCount st' ≤ msgCount st + 1 := by
  unfold msgCount
  rw [hl]
  calc ((Finset.range st.attempts.length).filter fun k =>
        ∃ t, st'.attempts[k]? = some t ∧ (t.message 0 ≠ none ∨ t.message 1 ≠ none)).card
      ≤ (((Finset.range st.attempts.length).filter fun k =>
        ∃ t, st.attempts[k]? = some t ∧ (t.message 0 ≠ none ∨ t.message 1 ≠ none)) ∪ {j}).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton] at hk ⊢
        by_cases hkj : k = j
        · exact Or.inr hkj
        · exact Or.inl ⟨hk.1, by rw [← h k hkj]; exact hk.2⟩
    _ ≤ _ := Finset.card_union_le _ _ |>.trans (by simp)

/-! ## The records -/

variable (c : Corruption)

/-- What the records keep: each passes the chance's premise, its honest signer has taken a message and stopped, and no two
are in one attempt. -/
def RecInv (u : State M × Extra M) : Prop :=
  (∀ r ∈ u.2.records, RecOK c u.1 r ∧
    ∃ t, u.1.attempts[r.j]? = some t ∧ t.stopped r.k.rev = true ∧ t.message r.k.rev ≠ none) ∧
  (u.2.records.map Rec.j).Nodup

theorem records_le {u : State M × Extra M} (h : RecInv c u) : u.2.records.length ≤ msgCount u.1 := by
  rw [← List.length_map (f := Rec.j), ← List.toFinset_card_of_nodup h.2]
  refine Finset.card_le_card fun k hk => ?_
  simp only [List.mem_toFinset, List.mem_map] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  obtain ⟨-, t, ht, -, hm⟩ := (h.1 r hr)
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨(List.getElem?_eq_some_iff.1 ht).1, t, ht, ?_⟩
  generalize r.k.rev = k at hm
  fin_cases k
  · exact Or.inl hm
  · exact Or.inr hm

theorem falseRec_spec {x : Ask M} {st : State M} {rec : Rec M} (h : falseRec c x st = some rec) :
    ∃ j i m t msg, x = .step2 j i m ∧ st.attempts[j]? = some t ∧ t.message i = some msg ∧
      ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧ c.At t.roles (roleOf i.rev) ∧
      m.1 ≠ t.own i.rev ∧ rec = ⟨j, i.rev, m.1, m.2⟩ := by
  cases x with
  | step2 j i m =>
    simp only [falseRec] at h
    rcases hj : st.attempts[j]? with _ | t
    · simp [hj] at h
    rcases hm : t.message i with _ | msg
    · simp [hj, hm] at h
    simp only [hj, hm] at h
    split_ifs at h with hc
    cases h
    exact ⟨j, i, m, t, msg, rfl, hj, hm, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
  | _ => simp [falseRec] at h

section Run
variable (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- On a false opening the ideal signer stops. -/
theorem partiesI_false {j : ℕ} {i : Signer} {m : Opening M} {st : State M} {t : AttemptRec M} {msg : Bytes}
    (hj : st.attempts[j]? = some t) (hm : t.message i = some msg) (h1 : ¬ c.At t.roles (roleOf i))
    (h2 : t.seen i = none) (h3 : t.stopped i = false) (h4 : c.At t.roles (roleOf i.rev)) (h5 : m.1 ≠ t.own i.rev) :
    partiesI W c a s piece (.inr (.step2 j i m)) st = pure (none, st.put j (t.stop i)) := by
  simp only [partiesI, hj, hm]
  rw [if_pos ⟨h1, h2, h3, Or.inl h4⟩]
  simp only [if_pos h4]
  rw [if_neg (fun hc => h5 hc.2)]
end Run
end Nunatak.Band.Protocol
