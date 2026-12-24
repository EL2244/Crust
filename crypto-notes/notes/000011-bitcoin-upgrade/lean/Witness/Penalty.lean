import Proof.Cover
/-!
A contract with a penalty, for Appendix A. The adversary may publish `cheat`. The party then relies on `penalty`, and the
adversary can `sweep` the same coin after `δ` blocks. Another coin of the party is open to `theft` through three leaves.
-/
namespace Upgrade.Cover.Penalty

inductive Tx | cheat | penalty | sweep | theft deriving DecidableEq
/-- `ecc` and `pqc` are the party's witnesses for the penalty, and the primed ones are the adversary's. -/
inductive Wit | free | ecc | pqc | ecc' | pqc' | bySecret | byOnce | byLoose deriving DecidableEq
inductive Key | me | once | them
open Tx Wit Key Item Classical

/-- The delay, and the flaws of a variant. -/
structure Flags where
  δ : ℕ
  /-- The adversary can make an ECC witness for the penalty. -/
  sharedEcc : Prop := False
  /-- It can make a PQC one. -/
  sharedPqc : Prop := False
  /-- The backup witness reveals a preimage. -/
  reveals : Prop := False
  /-- It uses a one-time key that has signed before. -/
  reuses : Prop := False
  /-- Its signature also completes the theft. -/
  loose : Prop := False
  /-- It is made for another txid. -/
  other : Prop := False
  /-- The party lacks its signature. -/
  locked : Prop := False

def First (o : Outline Unit Tx) (e : ℕ) : Prop := cheat ∈ o.block e ∧ ∀ s < e, cheat ∉ o.block s
def In (o : Outline Unit Tx) (t : Tx) : Prop := ∃ h, t ∈ o.block h

@[reducible] noncomputable def contract (F : Flags) : Protocol where
  Event := Unit
  Tx := Tx
  Wit := Wit
  Secret := Unit
  Key := Key
  Msg := ℕ
  items
    | free | ecc' | pqc' => {signature them 0}
    | ecc => {signature me 0}
    | pqc => {i | i = signature me 1 ∨ F.reveals ∧ i = preimage () ∨ F.reuses ∧ i = signature once 1}
    | bySecret => {preimage ()}
    | byOnce => {signature once 2}
    | byLoose => {signature me 1}
  pqc w := w ≠ ecc ∧ w ≠ ecc'
  completes t
    | free => t = cheat ∨ t = sweep
    | ecc => t = penalty
    | pqc => t = penalty ∧ ¬ F.other
    | ecc' => t = penalty ∧ F.sharedEcc
    | pqc' => t = penalty ∧ F.sharedPqc
    | bySecret | byOnce => t = theft
    | byLoose => t = theft ∧ F.loose
  conflict t t' := t = penalty ∧ t' = sweep ∨ t = sweep ∧ t' = penalty
  ancestor p t := p = cheat ∧ (t = penalty ∨ t = sweep)
  consistent o := (∀ h, sweep ∈ o.block h → ∃ e, First o e ∧ e + F.δ ≤ h) ∧
    (∀ h, penalty ∈ o.block h → ∃ e, First o e ∧ e < h) ∧ ¬ (In o penalty ∧ In o sweep)
  needs _ := ∅
  own k := k ≠ them
  oneTime k := k = once
  given _ _ := {signature once 0}
  gets _ _ := {i | F.locked → i ≠ signature me 1}
  called o t := if h : t = penalty ∧ ∃ e, First o e then some h.2.choose else none
  usual _ _ := ecc
  backup _ _ := pqc
  payout o := if ¬ In o sweep ∧ ¬ In o theft ∧ (In o cheat → In o penalty) then 1 else 0

variable {F : Flags}

theorem First.unique {o e e'} (a : First o e) (b : First o e') : e = e' := by
  rcases lt_trichotomy e e' with h | h | h
  exacts [(b.2 _ h a.1).elim, h, (a.2 _ h b.1).elim]

theorem called_iff {o t e} : (contract F).called o t = some e ↔ t = penalty ∧ First o e := by
  simp only [contract]
  split_ifs with h
  · exact ⟨fun k => ⟨h.1, Option.some.inj k ▸ h.2.choose_spec⟩, fun k => congrArg _ (h.2.choose_spec.unique k.2)⟩
  · exact ⟨nofun, fun k => (h ⟨k.1, _, k.2⟩).elim⟩

theorem able : Able (contract F) := fun _ _ t e c => by
  obtain ⟨rfl, -⟩ := called_iff.1 c
  exact ⟨rfl, fun i k => ⟨0, by omega, by rintro - rfl; simp at k⟩⟩

theorem ordered : Ordered (contract F) where
  founded := ⟨fun _ => ⟨_, fun _ k => k.1 ▸ ⟨_, fun _ k => by simp at k⟩⟩⟩
  first _ _ _ e _ c a := .inl ⟨e, le_rfl, _, (called_iff.1 c).2.1, .inl a.1.symm⟩

/-- Every variant keeps its guarantee while nothing is disabled and the delay exceeds the allowance. -/
theorem guarantees {Δ D : ℕ} (le : Δ ≤ D) (lt : D < F.δ) : Guarantees (contract F) 1 Δ D := fun r l u h tk => by
  have seen : ∀ h i, r.Seen h i → i = signature once 0 ∨ i = signature me 0 := by
    rintro h i (⟨s, -, k⟩ | ⟨s, -, t, w, se, k⟩)
    · exact .inl k
    · exact .inr (by rw [(u s t w se).2] at k; exact k)
  have pen : In r.outline cheat → In r.outline penalty := fun k => by
    have f : First r.outline (Nat.find k) := ⟨Nat.find_spec k, fun s => Nat.find_min k⟩
    have : Settled r.outline penalty (Nat.find k + D) :=
      (tk penalty _ (called_iff.2 ⟨rfl, f⟩)).elim (·.mono (by omega)) (·.2)
    obtain ⟨s, a, t', b, rfl | (⟨-, rfl⟩ | ⟨c, -⟩) | ⟨_, ⟨rfl, -⟩, c⟩⟩ := this
    · exact ⟨s, b⟩
    · obtain ⟨e, f', c⟩ := l.consistent.1 s b
      have := f.unique f'; omega
    · cases c
    · simp at c
  refine (ite_eq_left ⟨fun ⟨s, k⟩ => ?_, fun ⟨s, w, k⟩ => ?_, pen⟩).ge
  · obtain ⟨e, f, -⟩ := l.consistent.1 s k
    exact l.consistent.2.2 ⟨pen ⟨e, f.1⟩, s, k⟩
  · obtain ⟨c, v⟩ := l.valid s _ w k
    cases w <;> simp at c
    · simpa using seen _ _ (v (preimage ()) rfl)
    · rcases v (signature once 2) rfl with k | k | ⟨-, m₁, m₂, ne, a, b⟩
      · simpa using seen _ _ k
      · simp at k
      · have := seen _ _ a; have := seen _ _ b; simp_all
    · rcases v (signature me 1) rfl with k | k | ⟨k, -⟩
      · simpa using seen _ _ k
      · simp at k
      · simp at k

theorem seen {r : Run (contract F)} (l : r.Legal) {h i} (k : r.Seen h i) : i = signature once 0 ∨
    ∃ s < h, r.sent s penalty ecc ∧ i = signature me 0 ∨ r.sent s penalty pqc ∧ i ∈ (contract F).items pqc := by
  rcases k with ⟨s, -, k⟩ | ⟨s, lt, t, w, se, k⟩
  · exact .inl k
  obtain ⟨-, e, c, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := l.sends s t w se <;> obtain ⟨rfl, -⟩ := called_iff.1 c
  exacts [.inr ⟨s, lt, .inl ⟨se, k⟩⟩, .inr ⟨s, lt, .inr ⟨se, k⟩⟩]

/-- Without the last five flaws, the contract meets the cover condition. -/
theorem covered (h₁ : ¬ F.reveals) (h₂ : ¬ F.reuses) (h₃ : ¬ F.loose) (h₄ : ¬ F.other) (h₅ : ¬ F.locked) :
    Covered (contract F) where
  unaided _ _ t e c := by
    obtain ⟨rfl, -⟩ := called_iff.1 c
    exact ⟨by simp, ⟨rfl, h₄⟩, fun i _ => ⟨0, by omega, fun k => (h₅ k).elim⟩⟩
  harmless r l := by
    refine harmless able l ⟨fun s t x _ k => ?_, fun h k m₁ m₂ _ ot a b => ?_, fun s t k m t' w' se i _ c j => ?_⟩
    · simp [h₁] at k
    · obtain rfl : k = once := ot
      have := seen l a; have := seen l b; simp_all
    · obtain ⟨-, e, c', -⟩ := l.sends s t _ se
      obtain ⟨rfl, -⟩ := called_iff.1 c'
      cases w' <;> simp_all [contract]

theorem alone_ecc (h : ¬ F.sharedEcc) : Alone (contract F) (¬ (contract F).pqc ·) := fun r l t e s w c k v => by
  obtain ⟨rfl, -⟩ := called_iff.1 c
  have cp := v.1
  cases w <;> simp [h] at k cp
  rcases v.2 (signature me 0) rfl with g | g | ⟨g, -⟩
  · rcases seen l g with g | ⟨s, lt, ⟨se, -⟩ | ⟨-, g⟩⟩
    · simp at g
    · exact ⟨s, lt, _, se, by simp⟩
    · simp at g
  all_goals simp at g

theorem alone_pqc (h : ¬ F.sharedPqc) : Alone (contract F) (contract F).pqc := fun r l t e s w c k v => by
  obtain ⟨rfl, -⟩ := called_iff.1 c
  have cp := v.1
  cases w <;> simp [h] at k cp
  rcases v.2 (signature me 1) (.inl rfl) with g | g | ⟨g, -⟩
  · rcases seen l g with g | ⟨s, lt, ⟨-, g⟩ | ⟨se, -⟩⟩
    · simp at g
    · simp at g
    · exact ⟨s, lt, _, se, by simp⟩
  all_goals simp at g

end Upgrade.Cover.Penalty
