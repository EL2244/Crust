import Nunatak.Band.Proof.Protocol.Kept
import Nunatak.Band.Proof.Protocol.UntilBadInv
/-! # The real parties and the ideal ones agree until bad

Between two honest signers nothing differs. A corrupt signer's opening that differs from the true one is refused by the
ideal parties and accepted by the real ones only if its tag passes, which the record then shows. Where an attempt is
settled and `G` has no value at its point, both parties draw a fresh value and keep it; if `G` has a value there, the
record shows it. And the table of `G` holds each settled attempt's offsets at its point while no such settling has
happened, so an honest signer that reads the table reads the attempt's offsets. A request made before the other signer
takes a message is refused by the ideal dealer, and by the real one unless it names the true string, which the record then
shows. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped ENNReal

variable {M : Mac}

theorem signer_cases (i k : Signer) : k = i ∨ k = i.rev := by
  fin_cases i <;> fin_cases k <;> simp

theorem rev_ne (i : Signer) : i.rev ≠ i := by fin_cases i <;> decide

theorem rev_rev (i : Signer) : i.rev.rev = i := Fin.rev_rev i

/-- The table holds each settled attempt's offsets at its point. -/
def TableHolds (c : Corruption) (st : State M) : Prop :=
  ∀ j t, st.attempts[j]? = some t → Settled c t → st.table (pointOf j t) = some t.trueOffsets

/-- An honest signer that has taken a message, with the other's the same if it is honest, settles the attempt. -/
theorem settled_of {c : Corruption} {t : AttemptRec M} {i : Signer} {msg : Bytes} (hm : t.message i = some msg)
    (hc : ¬ c.At t.roles (roleOf i)) (hb : c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg) : Settled c t := by
  intro k hk
  rcases signer_cases i k with h | h <;> subst h
  · refine ⟨by simp [hm], fun hb' => ?_⟩
    rcases hb with hb | hb
    · exact absurd hb hb'
    · rw [hb, hm]
  · have hb' : t.message i.rev = some msg := by
      rcases hb with hb | hb
      · exact absurd hb hk
      · exact hb
    refine ⟨by simp [hb'], fun _ => ?_⟩
    rw [rev_rev, hm, hb']

theorem both_own (i : Signer) (o : Signer → Eta × Omega) :
    Protocol.both i (o i).2 (o i.rev).2 = fun k => (o k).2 := by
  funext k
  rcases signer_cases i k with rfl | rfl
  · simp [Protocol.both]
  · simp [Protocol.both, rev_ne]

section Agree
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem lookup_some {Q : Type} {R : Q → Type} {T : Table} {x : Point} {ζ : Offsets} (h : T x = some ζ) :
    (lookup T x : Prog Q R (Offsets × Table)) = pure (ζ, T) := by
  simp [lookup, h]

theorem lookupI_eq {Q : Type} {R : Q → Type} (b : Bool) {T : Table} {x : Point} (h : ¬ (b = true ∧ T x ≠ none)) :
    (lookupI b T x : Prog Q R (Offsets × Table)) = lookup T x := by
  cases b
  · rfl
  · have hx : T x = none := by simpa using h
    simp [lookupI, lookup, hx]

/-- At step 1 the two parties run the same program, unless the step settles an attempt whose hidden piece is not `C`
while `G` has a value at its point. -/
theorem step1_eq (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) (hh : hitOf c (.step1 j i msg) st = false) :
    parties W c a s piece (.inr (.step1 j i msg)) st = partiesI W c a s piece (.inr (.step1 j i msg)) st := by
  simp only [parties, partiesI]
  rcases hj : st.attempts[j]? with _ | t
  · rfl
  simp only [hitOf, hj, AttemptRec.hidden] at hh
  have hh := of_decide_eq_false hh
  simp only
  by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg
    · rw [if_pos h2, if_pos h2]
      have h3 : ¬ (decide (lackedBy (c.role t.roles) ≠ 2) = true ∧ st.table (j, fun k => (t.own k).2) ≠ none) := by
        intro h
        refine hh ⟨h1.1, h1.2, ?_, by simpa using h.1, h.2⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by rwa [update_of_ne (rev_ne i)] at h2)
      rw [lookupI_eq _ h3]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-- At step 2 the two parties run the same program, unless a false opening passes its tag. -/
theorem step2_eq (j : ℕ) (i : Signer) (named : Opening M) (st : State M) (hT : TableHolds c st)
    (hf : ∀ r, falseRec c (.step2 j i named) st = some r → ¬ r.Passes st) :
    parties W c a s piece (.inr (.step2 j i named)) st = partiesI W c a s piece (.inr (.step2 j i named)) st := by
  simp only [parties, partiesI]
  rcases hj : st.attempts[j]? with _ | t
  · rfl
  simp only
  rcases hm : t.message i with _ | msg
  · rfl
  simp only
  by_cases hc : ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧
      (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)
  · rw [if_pos hc, if_pos hc]
    have hset : Settled c t := settled_of hm hc.1 hc.2.2.2
    have hpt := hT j t hj hset
    by_cases hb : c.At t.roles (roleOf i.rev)
    · simp only [if_pos hb]
      by_cases ho : named.1 = t.own i.rev
      · by_cases ht : named.2 = M.tag (t.key i.rev) named.1
        · rw [if_pos ht, if_pos ⟨ht, ho⟩, ho, both_own, show (fun k => (t.own k).2) = (pointOf j t).2 from rfl,
            show ((j, (pointOf j t).2) : Point) = pointOf j t from rfl, lookup_some hpt]
          simp only [pure_bind]
          rfl
        · rw [if_neg ht, if_neg (fun h => ht h.1)]
      · have hne : ¬ named.2 = M.tag (t.key i.rev) named.1 := fun e =>
          hf ⟨j, i.rev, named.1, named.2⟩ (by simp [falseRec, hj, hm, hc, hb, ho]) ⟨t, hj, e⟩
        rw [if_neg hne, if_neg (fun h => ho h.2)]
    · simp only [if_neg hb]
      by_cases ht : t.tag i.rev = M.tag (t.key i.rev) (t.own i.rev)
      · rw [if_pos ht, if_pos ⟨ht, trivial⟩, both_own, show (fun k => (t.own k).2) = (pointOf j t).2 from rfl,
          show ((j, (pointOf j t).2) : Point) = pointOf j t from rfl, lookup_some hpt]
        simp only [pure_bind]
        rfl
      · rw [if_neg ht, if_neg (fun h => ht h.1)]
  · rw [if_neg hc, if_neg hc]

/-- At a request the two parties run the same program, unless it comes before the other signer takes a message and names
the true string. -/
theorem request_eq (r : DealerRequest) (st : State M) (hg : ∀ z, guessOf c (.request r) st = some z → ¬ Guessed st z) :
    parties W c a s piece (.inr (.request r)) st = partiesI W c a s piece (.inr (.request r)) st := by
  simp only [parties, partiesI]
  rcases hj : st.attempts[r.attempt]? with _ | t
  · rfl
  simp only
  by_cases h : c.At t.roles (roleOf r.signer) ∧ t.message r.signer.rev ≠ none
  · rw [if_pos h]
  · rw [if_neg h]
    have hn : ¬ (c.At t.roles (roleOf r.signer) ∧ r.omega = (t.own r.signer.rev).2) := fun hc => by
      have hm : t.message r.signer.rev = none := by
        by_contra hm; exact h ⟨hc.1, hm⟩
      exact hg (r.attempt, r.signer.rev, r.omega) (by simp only [guessOf, hj]; rw [if_pos ⟨hc.1, hm⟩]) ⟨t, hj, hc.2⟩
    simp only [dealer]
    rw [if_neg hn]
    rfl

/-- At each ask the real and ideal parties run one program, unless the step settles an attempt while `G` has a value at
its point, a false opening passes its tag, or an early request names the true string. -/
theorem step_eq (x : Ask M) (st : State M) (hT : TableHolds c st) (hh : hitOf c x st = false)
    (hf : ∀ r, falseRec c x st = some r → ¬ r.Passes st) (hg : ∀ z, guessOf c x st = some z → ¬ Guessed st z) :
    parties W c a s piece (.inr x) st = partiesI W c a s piece (.inr x) st := by
  cases x with
  | step1 j i msg => exact step1_eq W c a s piece j i msg st hh
  | step2 j i m => exact step2_eq W c a s piece j i m st hT hf
  | request r => exact request_eq W c a s piece r st hg
  | _ => rfl
end Agree

/-! ## The table holds the offsets of settled attempts -/

theorem holds_of_put {c : Corruption} {st st' : State M} {j : ℕ} {t t' : AttemptRec M} (h : st.attempts[j]? = some t)
    (e : st'.attempts = st.attempts.set j t') (hT : st'.table = st.table) (hm : t'.message = t.message)
    (ho : t'.own = t.own) (hz : t'.trueOffsets = t.trueOffsets) (hr : t'.roles = t.roles) (H : TableHolds c st) :
    TableHolds c st' := by
  intro i u hu hs
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
  rw [e] at hu
  rw [hT]
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self hlt] at hu
    cases hu
    have hs' : Settled c t := by
      intro k hk; have := hs k (by rwa [hr]); rwa [hm, hr] at this
    have := H i t h hs'
    simp only [pointOf, ho, hz] at this ⊢
    exact this
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hu
    exact H i u hu hs

theorem holds_same {c : Corruption} {st st' : State M} (e : st' = st) (H : TableHolds c st) : TableHolds c st' := e ▸ H

theorem holds_table {c : Corruption} (st : State M) (T : Table) (hT : ∀ x, st.table x ≠ none → T x = st.table x)
    (H : TableHolds c st) : TableHolds c { st with table := T } := by
  intro j t ht hs
  have := H j t ht hs
  show T _ = _
  rw [hT _ (by rw [this]; simp), this]

/-- An attempt with no message yet is not settled, since some signer is honest. -/
theorem not_settled_new {c : Corruption} {t : AttemptRec M} (h : ∀ i, t.message i = none) : ¬ Settled c t := by
  intro hs
  by_cases h0 : c.At t.roles (roleOf 0)
  · by_cases h1 : c.At t.roles (roleOf 1)
    · have e := h0.2.symm.trans h1.2; exact absurd e (by decide)
    · exact (hs 1 h1).1 (h 1)
  · exact (hs 0 h0).1 (h 0)

section Holds
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Steps 3 to 5 keep the table, and the messages, openings and offsets of each attempt. -/
theorem parties_holds_late (x : Ask M) (st : State M) (H : TableHolds c st)
    (hx : (∃ j i m, x = .step3 j i m) ∨ (∃ j i m, x = .step4 j i m) ∨ (∃ j m, x = .step5 j m)) :
    Leaves (fun r => TableHolds c r.2) (parties W c a s piece (.inr x) st) := by
  rcases hx with ⟨j, i, m, rfl⟩ | ⟨j, i, m, rfl⟩ | ⟨j, m, rfl⟩
  all_goals simp only [parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure H
      | exact leaves_pure (holds_of_put (by assumption) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) H))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- The ideal step 2 keeps the table, and the messages, openings and offsets of each attempt. -/
theorem step2_holds (j : ℕ) (i : Signer) (m : Opening M) (st : State M) (H : TableHolds c st) :
    Leaves (fun r => TableHolds c r.2) (partiesI W c a s piece (.inr (.step2 j i m)) st) := by
  simp only [partiesI]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure H
      | exact leaves_pure (holds_of_put (by assumption) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) H))

theorem leaves_bind_of {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
    {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem lookupI_leaves {Q : Type} {R : Q → Type} (b : Bool) (T : Table) (p : Point) (hb : b = true → T p = none) :
    Leaves (fun r : Offsets × Table => r.2 p = some r.1 ∧ ∀ x, x ≠ p → r.2 x = T x)
      (lookupI b T p : Prog Q R (Offsets × Table)) := by
  cases b
  · simp only [lookupI, Bool.false_eq_true, if_false, lookup]
    split
    · rename_i ζ h; exact leaves_pure ⟨h, fun _ _ => rfl⟩
    · exact leaves_map _ fun ζ => ⟨by simp, fun x hx => by simp [hx]⟩
  · simp only [lookupI, if_true, hb rfl]
    exact leaves_map _ fun ζ => ⟨by simp, fun x hx => by simp [hx]⟩

theorem lookup_leaves {Q : Type} {R : Q → Type} (T : Table) (p : Point) :
    Leaves (fun r : Offsets × Table => ∀ x, T x ≠ none → r.2 x = T x) (lookup T p : Prog Q R (Offsets × Table)) := by
  simp only [lookup]
  split
  · exact leaves_pure fun _ _ => rfl
  · rename_i h
    exact leaves_map _ fun ζ x hx => by
      have : x ≠ p := fun e => hx (e ▸ h)
      simp [this]

/-- The ideal step 1 keeps the invariant, unless it settles an attempt while `G` has a value at its point. -/
theorem step1_holds (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) (H : TableHolds c st)
    (hh : hitOf c (.step1 j i msg) st = false) :
    Leaves (fun r => TableHolds c r.2) (partiesI W c a s piece (.inr (.step1 j i msg)) st) := by
  simp only [partiesI]
  rcases hj : st.attempts[j]? with _ | t
  · exact leaves_pure H
  simp only [hitOf, hj, AttemptRec.hidden] at hh
  have hh := of_decide_eq_false hh
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
  simp only
  by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
  · rw [if_pos h1]
    by_cases h2 : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg
    · rw [if_pos h2]
      have h2' : c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg := by
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by rwa [update_of_ne (rev_ne i)] at h2)
      have hb : decide (lackedBy (c.role t.roles) ≠ 2) = true → st.table (j, fun k => (t.own k).2) = none := by
        intro hd
        by_contra hne
        exact hh ⟨h1.1, h1.2, h2', by simpa using hd, hne⟩
      refine leaves_bind_of (lookupI_leaves _ _ _ hb) fun ζT hζ => ?_
      obtain ⟨ζ, T⟩ := ζT
      obtain ⟨hp, hx⟩ := hζ
      dsimp only at hp hx
      refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_pure ?_
      intro k v hv hs
      by_cases hkj : k = j
      · subst hkj
        simp only [List.getElem?_set_self hlt, Option.some.injEq] at hv
        subst hv
        exact hp
      · simp only [List.getElem?_set_ne (Ne.symm hkj)] at hv
        show T (pointOf k v) = _
        rw [hx (pointOf k v) (fun e => hkj (congrArg Prod.fst e))]
        exact H k v hv hs
    · rw [if_neg h2]
      refine leaves_pure ?_
      intro k u hu hs
      by_cases hkj : k = j
      · subst hkj
        simp only [State.put, List.getElem?_set_self hlt, Option.some.injEq] at hu
        subst hu
        exfalso
        have := (hs i h1.1).2
        by_cases hb : c.At t.roles (roleOf i.rev)
        · exact h2 (Or.inl hb)
        · exact h2 (Or.inr ((this hb).trans (by simp)))
      · simp only [State.put, List.getElem?_set_ne (Ne.symm hkj)] at hu
        exact H k u hu hs
  · rw [if_neg h1]
    exact leaves_pure H

/-- A query to `G` keeps the invariant. -/
theorem offsets_holds (x : Point) (st : State M) (H : TableHolds c st) :
    Leaves (fun r => TableHolds c r.2) (partiesI W c a s piece (.inr (.offsets x)) st) := by
  simp only [partiesI, parties]
  refine leaves_bind_of (lookup_leaves st.table x) fun ζT hζ => ?_
  obtain ⟨ζ, T⟩ := ζT
  exact leaves_pure (holds_table st T hζ H)

/-- A prepared attempt keeps the invariant. -/
theorem prepare_holds (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (st : State M) (H : TableHolds c st) :
    Leaves (fun r => TableHolds c r.2) (partiesI W c a s piece (.inr (.prepare roles X u own keys tags)) st) := by
  simp only [partiesI, parties]
  refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_pure ?_
  intro k v hv hs
  by_cases hk : k < st.attempts.length
  · rw [List.getElem?_append_left hk] at hv
    exact H k v hv hs
  · rw [List.getElem?_append_right (by omega)] at hv
    have hv' := List.mem_of_getElem? hv
    simp only [List.mem_singleton] at hv'
    subst hv'
    exact absurd hs (not_settled_new fun _ => rfl)

/-- A request leaves the state as it was. -/
theorem partiesI_request (r : DealerRequest) (st : State M) :
    Leaves (fun y => y.2 = st) (partiesI W c a s piece (.inr (.request r)) st) := by
  simp only [partiesI]
  split
  · exact leaves_pure rfl
  split
  · exact leaves_bind _ fun _ => leaves_pure rfl
  · exact leaves_pure rfl

theorem leaves_imp {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (hm : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hm a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

/-- Each ideal step keeps the invariant, unless it settles an attempt while `G` has a value at its point. -/
theorem partiesI_holds (x : Ask M) (st : State M) (H : TableHolds c st) (hh : hitOf c x st = false) :
    Leaves (fun r => TableHolds c r.2) (partiesI W c a s piece (.inr x) st) := by
  cases x with
  | offsets y => exact offsets_holds W c a s piece y st H
  | prepare roles X u own keys tags => exact prepare_holds W c a s piece roles X u own keys tags st H
  | step1 j i msg => exact step1_holds W c a s piece j i msg st H hh
  | step2 j i m => exact step2_holds W c a s piece j i m st H
  | step3 j i m => exact parties_holds_late W c a s piece _ st H (Or.inl ⟨j, i, m, rfl⟩)
  | step4 j i m => exact parties_holds_late W c a s piece _ st H (Or.inr (Or.inl ⟨j, i, m, rfl⟩))
  | step5 j m => exact parties_holds_late W c a s piece _ st H (Or.inr (Or.inr ⟨j, m, rfl⟩))
  | request r => exact leaves_imp (partiesI_request W c a s piece r st) fun y hy => by rw [hy]; exact H
end Holds

/-! ## The run -/

section Run
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem mem_map_law {α β : Type} {f : α → β} {p : LowerBounds.Exact.Plain α} {b : β} (h : b ∈ (law (f <$> p)).support) :
    ∃ a ∈ (law p).support, f a = b := by
  rw [LowerBounds.Exact.law_map, PMF.mem_support_map_iff] at h; exact h

/-- What a result of either host is made of: a result of the parties, and the record of the ask. -/
theorem hostX_mem {x : Ask M} {u : State M × Extra M} {r : PReply M (.inr x) × State M × Extra M}
    (hr : r ∈ (hostX H E c a s piece (.inr x) u).support) :
    r.2.2 = book c x u.1 u.2 ∧ Kept u.1 r.2.1 := by
  obtain ⟨r', hr', rfl⟩ := mem_map_law hr
  exact ⟨rfl, leaves_law (parties_kept (PW H E) c a s piece _ u.1) r' hr'⟩

theorem hostIX_mem {x : Ask M} {u : State M × Extra M} {r : PReply M (.inr x) × State M × Extra M}
    (hr : r ∈ (hostIX H E c a s piece (.inr x) u).support) :
    r.2.2 = book c x u.1 u.2 ∧ Kept u.1 r.2.1 ∧ ∃ r' ∈ (law (partiesI (PW H E) c a s piece (.inr x) u.1)).support,
      r'.2 = r.2.1 := by
  obtain ⟨r', hr', rfl⟩ := mem_map_law hr
  exact ⟨rfl, leaves_law (partiesI_kept (PW H E) c a s piece _ u.1) r' hr', r', hr', rfl⟩

theorem bad_of_book {x : Ask M} {u : State M × Extra M} {st' : State M} (hk : Kept u.1 st')
    (h : hitOf c x u.1 = true ∨ (∃ r, falseRec c x u.1 = some r ∧ r.Passes u.1) ∨
      ∃ z, guessOf c x u.1 = some z ∧ Guessed u.1 z) : Bad (st', book c x u.1 u.2) := by
  rcases h with h | ⟨r, hr, hp⟩ | ⟨z, hz, hp⟩
  · right; left; simp [book, h]
  · left; exact ⟨r, by simp [book, hr], hp.kept hk⟩
  · right; right; exact ⟨z, by simp [book, hz], hp.kept hk⟩

theorem bad_book {x : Ask M} {u : State M × Extra M} {st' : State M} (hk : Kept u.1 st') (h : Bad u) :
    Bad (st', book c x u.1 u.2) := by
  rcases h with ⟨r, hr, hp⟩ | h | ⟨z, hz, hp⟩
  · left; exact ⟨r, by simp [book, hr], hp.kept hk⟩
  · right; left; simp [book, h]
  · right; right; exact ⟨z, by simp [book, hz], hp.kept hk⟩

/-- **The real parties and the ideal ones agree until bad.** -/
theorem mean_hostX_le {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) {F : α × State M × Extra M → ℝ≥0∞}
    (h1 : ∀ r, F r ≤ 1) :
    mean (lawWith (hostX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) F ≤
      mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) F +
        mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) fun r => ind (Bad r.2) := by
  refine mean_lawWith_until_bad_inv (Inv := fun u => TableHolds c u.1) ?_ ?_ ?_ p _ ?_ h1
  · intro x u hu hb r hr
    rcases x with y | x
    · exact y.elim
    by_cases e : parties (PW H E) c a s piece (.inr x) u.1 = partiesI (PW H E) c a s piece (.inr x) u.1
    · have he : hostX H E c a s piece (.inr x) u = hostIX H E c a s piece (.inr x) u := by
        unfold hostX hostIX
        exact congrArg (fun q : (PW H E).Prog (PReply M (.inr x) × State M) =>
          LowerBounds.Exact.law ((fun r : PReply M (.inr x) × State M => (r.1, r.2, bookAt c (Sum.inr x) u.1 u.2)) <$> q)) e
      rw [he]
    have hbad : hitOf c x u.1 = true ∨ (∃ r, falseRec c x u.1 = some r ∧ r.Passes u.1) ∨
        ∃ z, guessOf c x u.1 = some z ∧ Guessed u.1 z := by
      by_contra hn
      simp only [not_or, not_exists, not_and, Bool.not_eq_true] at hn
      exact e (step_eq (PW H E) c a s piece x u.1 hu hn.1 hn.2.1 hn.2.2)
    have z1 : hostX H E c a s piece (.inr x) u r = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hm
      obtain ⟨e1, hk⟩ := hostX_mem H E c a s piece hm
      exact hr (by rw [show r.2 = (r.2.1, r.2.2) from rfl, e1]; exact bad_of_book c hk hbad)
    have z2 : hostIX H E c a s piece (.inr x) u r = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hm
      obtain ⟨e1, hk, -⟩ := hostIX_mem H E c a s piece hm
      exact hr (by rw [show r.2 = (r.2.1, r.2.2) from rfl, e1]; exact bad_of_book c hk hbad)
    rw [z1, z2]
  · intro x u hb r hr
    rcases x with y | x
    · exact y.elim
    obtain ⟨e1, hk, -⟩ := hostIX_mem H E c a s piece hr
    rw [show r.2 = (r.2.1, r.2.2) from rfl, e1]
    exact bad_book c hk hb
  · intro x u hu _ r hr hnb
    rcases x with y | x
    · exact y.elim
    obtain ⟨e1, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
    have hh : hitOf c x u.1 = false := by
      by_contra hne
      exact hnb (by rw [show r.2 = (r.2.1, r.2.2) from rfl, e1]; right; left; simp [book, Bool.eq_true_of_not_eq_false hne])
    show TableHolds c r.2.1
    rw [← e2]
    exact leaves_law (partiesI_holds (PW H E) c a s piece x u.1 hu hh) r' hr'
  · intro j t ht; simp at ht

theorem law_map_back {α β : Type} (f : α → β) (g : β → α) (h : ∀ a, g (f a) = a) (p : LowerBounds.Exact.Plain α) :
    (law (f <$> p)).map g = law p := by
  rw [LowerBounds.Exact.law_map, PMF.map_comp]
  convert PMF.map_id (law p)
  funext a; exact h a

/-- The parties with the record, read without it, are the real parties. -/
theorem hostX_map (x : Empty ⊕ Ask M) (u : State M × Extra M) :
    (hostX H E c a s piece x u).map (fun r => (r.1, r.2.1)) = hostR H E c a s piece x u.1 := by
  unfold hostX hostR
  exact law_map_back _ _ (fun _ => rfl) _

/-- The real parties, read through the record. -/
theorem mean_hostR_eq {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (u : State M × Extra M)
    (F : α × State M → ℝ≥0∞) :
    mean (lawWith (hostR H E c a s piece) p u.1) F = mean (lawWith (hostX H E c a s piece) p u) fun r => F (r.1, r.2.1) := by
  rw [← lawWith_abs (fun u : State M × Extra M => u.1) (fun x u => hostX_map H E c a s piece x u) p u, mean_map]
end Run
end Nunatak.Band.Protocol
