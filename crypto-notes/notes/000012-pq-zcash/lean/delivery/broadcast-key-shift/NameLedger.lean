import Mathlib
namespace BroadcastKeyShift
/-- Ideal names: a birth name shows its label (epoch e, index i), and a pool name its activation j. -/
inductive Name | birth (e i : ℕ) | pool (j i : ℕ)
/-- live, snapshot: pairs (name, birth name of the issue). paused: names that cannot be spent.
issued, spent, spentNames and the second parts of the pairs are bookkeeping that no rule reads. -/
structure State where
  epoch : ℕ
  hops : ℕ
  live : Set (Name × Name)
  remembered : Set Name
  snapshot : Set (Name × Name)
  paused : Set Name
  issued : Set Name
  spent : List Name
  spentNames : Set Name
open Name
inductive Step : State → State → Prop
  | issue (s : State) (e i) (h1 : e ≤ s.epoch) (h2 : s.epoch ≤ e + 1) (h : birth e i ∉ s.remembered) :
      Step s { s with live := insert (birth e i, birth e i) s.live, remembered := insert (birth e i) s.remembered,
                      issued := insert (birth e i) s.issued }
  | tick (s : State) :
      Step s { s with epoch := s.epoch + 1, remembered := {a ∈ s.remembered | ∃ i, a = birth s.epoch i} }
  | spend (s : State) (a o) (h : (a, o) ∈ s.live) (hp : a ∉ s.paused) :
      Step s { s with live := {z ∈ s.live | z.1 ≠ a}, spent := o :: s.spent, spentNames := insert a s.spentNames }
  | snap (s : State) (S) (h : S ⊆ s.live) : Step s { s with snapshot := S, paused := Prod.fst '' S }
  | discard (s : State) : Step s { s with snapshot := ∅, paused := ∅ }
  | activate (s : State) (π : Name → ℕ) (h : ∀ z ∈ s.snapshot, ∀ z' ∈ s.snapshot, π z.1 = π z'.1 → z.1 = z'.1) :
      Step s { s with hops := s.hops + 1, snapshot := ∅, paused := ∅,
                      live := {z | (∃ a, (a, z.2) ∈ s.snapshot ∧ z.1 = pool (s.hops + 1) (π a)) ∨
                        (z ∈ s.live ∧ ∀ o, (z.1, o) ∉ s.snapshot)} }
def init : State := ⟨0, 0, ∅, ∅, ∅, ∅, ∅, [], ∅⟩

def old (s : State) : Name → Prop
  | birth e i => birth e i ∈ s.issued
  | pool j _ => j ≤ s.hops
structure Inv (s : State) : Prop where
  bij : ∀ a o a' o', (a, o) ∈ s.live → (a', o') ∈ s.live → (a = a' ↔ o = o')
  once : s.spent.Nodup
  dead : ∀ a o, (a, o) ∈ s.live → o ∉ s.spent ∧ o ∈ s.issued ∧ a ∉ s.spentNames ∧ old s a
  kept : ∀ o ∈ s.issued, o ∈ s.spent ∨ ∃ a, (a, o) ∈ s.live
  fb : ∀ o ∈ s.spent, o ∈ s.issued
  lab : ∀ e i, birth e i ∈ s.issued → e ≤ s.epoch ∧ (s.epoch ≤ e + 1 → birth e i ∈ s.remembered)
  fo : ∀ a ∈ s.spentNames, old s a
  sn : ∀ a o, (a, o) ∈ s.snapshot → a ∈ s.paused ∧ (a, o) ∈ s.live

lemma old_mono {s t : State} (h1 : s.issued ⊆ t.issued) (h2 : s.hops ≤ t.hops) {a} (h : old s a) : old t a := by
  cases a
  · exact h1 h
  · exact le_trans h h2

theorem step_inv {s t : State} (I : Inv s) (st : Step s t) : Inv t := by
  have same : ∀ (S : Set (Name × Name)) (P : Set Name), (∀ a o, (a, o) ∈ S → a ∈ P ∧ (a, o) ∈ s.live) →
      Inv { s with snapshot := S, paused := P } := fun S P h =>
    ⟨I.bij, I.once, fun a o c => by
      obtain ⟨p, q, r, u⟩ := I.dead _ _ c
      exact ⟨p, q, r, old_mono (s := s) le_rfl le_rfl u⟩, I.kept, I.fb, I.lab,
      fun a c => old_mono (s := s) le_rfl le_rfl (I.fo a c), h⟩
  cases st with
  | issue e i h1 h2 h =>
    have nb : birth e i ∉ s.issued := fun c => h ((I.lab e i c).2 h2)
    have n1 : ∀ o, (birth e i, o) ∉ s.live := fun o c => nb (I.dead _ _ c).2.2.2
    have n2 : ∀ a, (a, birth e i) ∉ s.live := fun a c => nb (I.dead _ _ c).2.1
    refine ⟨?_, I.once, ?_, ?_, fun o c => Or.inr (I.fb o c), ?_,
      fun a c => old_mono (s := s) (by exact Set.subset_insert _ _) (by exact le_rfl) (I.fo a c),
      fun a o c => (I.sn a o c).imp id Or.inr⟩
    · rintro a o a' o' (c | c) (c' | c')
      · cases c; cases c'; simp
      · cases c; exact ⟨fun z => (n1 _ (z ▸ c')).elim, fun z => (n2 _ (z ▸ c')).elim⟩
      · cases c'; exact ⟨fun z => (n1 _ (z ▸ c)).elim, fun z => (n2 _ (z ▸ c)).elim⟩
      · exact I.bij _ _ _ _ c c'
    · rintro a o (c | c)
      · cases c; exact ⟨fun z => nb (I.fb _ z), Or.inl rfl, fun z => nb (I.fo _ z), Or.inl rfl⟩
      · obtain ⟨p, q, r, u⟩ := I.dead _ _ c
        exact ⟨p, Or.inr q, r, old_mono (s := s) (by exact Set.subset_insert _ _) (by exact le_rfl) u⟩
    · rintro o (c | c)
      · exact Or.inr ⟨_, Or.inl (by rw [c])⟩
      · exact (I.kept o c).imp id fun ⟨a, z⟩ => ⟨a, Or.inr z⟩
    · rintro e' i' (c | c)
      · cases c; exact ⟨h1, fun _ => Or.inl rfl⟩
      · exact ⟨(I.lab _ _ c).1, fun z => Or.inr ((I.lab _ _ c).2 z)⟩
  | tick =>
    refine ⟨I.bij, I.once, fun a o c => ?_, I.kept, I.fb, fun e i c => ?_,
      fun a c => old_mono (s := s) le_rfl le_rfl (I.fo a c), I.sn⟩
    · obtain ⟨p, q, r, u⟩ := I.dead _ _ c
      exact ⟨p, q, r, old_mono (s := s) le_rfl le_rfl u⟩
    · have := I.lab e i c
      refine ⟨by simp; omega, fun z => ?_⟩
      have e' : e = s.epoch := by simp at z; omega
      exact ⟨this.2 (by omega), i, by rw [e']⟩
  | spend a o h hp =>
    refine ⟨fun _ _ _ _ c c' => I.bij _ _ _ _ c.1 c'.1, List.nodup_cons.2 ⟨(I.dead _ _ h).1, I.once⟩, ?_, ?_, ?_,
      I.lab, ?_, ?_⟩
    · rintro b p ⟨c, ne⟩
      obtain ⟨w, q, r, u⟩ := I.dead _ _ c
      refine ⟨?_, q, fun z => z.elim ne r, old_mono (s := s) le_rfl le_rfl u⟩
      simp only [List.mem_cons, not_or]; exact ⟨fun z => ne ((I.bij _ _ _ _ c h).2 z), w⟩
    · intro p c
      rcases I.kept p c with z | ⟨b, z⟩
      · exact Or.inl (List.mem_cons_of_mem _ z)
      · by_cases k : b = a
        · exact Or.inl (by rw [(I.bij _ _ _ _ z h).1 k]; exact List.mem_cons_self)
        · exact Or.inr ⟨b, z, k⟩
    · intro p c; rcases List.mem_cons.1 c with z | z
      · exact z ▸ (I.dead _ _ h).2.1
      · exact I.fb _ z
    · rintro b (c | c)
      · rw [c]; exact old_mono (s := s) le_rfl le_rfl (I.dead _ _ h).2.2.2
      · exact old_mono (s := s) le_rfl le_rfl (I.fo _ c)
    · exact fun b p c => ⟨(I.sn b p c).1, (I.sn b p c).2, fun k => hp (k ▸ (I.sn b p c).1)⟩
  | snap S h => exact same _ _ fun a o c => ⟨⟨_, c, rfl⟩, h c⟩
  | discard => exact same _ _ fun _ _ c => c.elim
  | activate π h =>
    have sc : ∀ {a o}, (a, o) ∈ s.snapshot → (a, o) ∈ s.live := fun c => (I.sn _ _ c).2
    have nw : ∀ i, ¬ old s (pool (s.hops + 1) i) := fun i c => by simp [old] at c
    have mix : ∀ {a o b o'}, (a, o) ∈ s.snapshot → (b, o') ∈ s.live → (∀ o, (b, o) ∉ s.snapshot) →
        (pool (s.hops + 1) (π a) = b ↔ o = o') := fun c c' n' =>
      ⟨fun z => (nw _ (z ▸ (I.dead _ _ c').2.2.2)).elim, fun z => (n' _ ((I.bij _ _ _ _ (sc c) c').2 z ▸ c)).elim⟩
    refine ⟨?_, I.once, ?_, ?_, I.fb, I.lab,
      fun a c => old_mono (s := s) (by exact le_rfl) (by exact Nat.le_succ _) (I.fo a c), fun _ _ c => c.elim⟩
    · rintro a o a' o' (⟨b, c, rfl⟩ | ⟨c, n⟩) (⟨b', c', rfl⟩ | ⟨c', n'⟩)
      · rw [← I.bij _ _ _ _ (sc c) (sc c')]
        exact ⟨fun z => h _ c _ c' (by injection z), fun z => by rw [z]⟩
      · exact mix c c' n'
      · rw [eq_comm, @eq_comm _ o]; exact mix c' c n
      · exact I.bij _ _ _ _ c c'
    · rintro a o (⟨b, c, rfl⟩ | ⟨c, _⟩)
      · obtain ⟨p, q, _, _⟩ := I.dead _ _ (sc c)
        exact ⟨p, q, fun z => nw _ (I.fo _ z), by simp [old]⟩
      · obtain ⟨p, q, r, u⟩ := I.dead _ _ c
        exact ⟨p, q, r, old_mono (s := s) (by exact le_rfl) (by exact Nat.le_succ _) u⟩
    · intro o c
      refine (I.kept o c).imp id fun ⟨a, z⟩ => ?_
      by_cases k : ∃ o', (a, o') ∈ s.snapshot
      · obtain ⟨o', k⟩ := k
        have : o' = o := (I.bij _ _ _ _ (sc k) z).1 rfl
        exact ⟨_, Or.inl ⟨a, this ▸ k, rfl⟩⟩
      · exact ⟨a, Or.inr ⟨z, fun o' y => k ⟨o', y⟩⟩⟩

/-- Each issue is spent at most once; an unspent issue has exactly one live entry, and a spent one none;
a spent name is never live again. -/
theorem ledger {s : State} (r : Relation.ReflTransGen Step init s) :
    s.spent.Nodup ∧ (∀ o ∈ s.issued, o ∉ s.spent → ∃! a, (a, o) ∈ s.live) ∧
    (∀ a o, (a, o) ∈ s.live → o ∈ s.issued ∧ o ∉ s.spent ∧ a ∉ s.spentNames ∧ ∀ o', (a, o') ∈ s.live → o' = o) := by
  have I : Inv s := by
    induction r with
    | refl => constructor <;> simp [init]
    | tail _ st ih => exact step_inv ih st
  refine ⟨I.once, fun o b n => ?_, fun a o c => ⟨(I.dead _ _ c).2.1, (I.dead _ _ c).1, (I.dead _ _ c).2.2.1,
    fun o' c' => (I.bij _ _ _ _ c' c).1 rfl⟩⟩
  obtain ⟨a, c⟩ := (I.kept o b).resolve_left n
  exact ⟨a, c, fun a' c' => (I.bij _ _ _ _ c' c).2 rfl⟩

open Relation.ReflTransGen in
/-- A run that issues an entry, moves it through a hop and spends it under its pool name. -/
theorem spend_after_hop : ∃ s, Relation.ReflTransGen Step init s ∧ s.spent = [birth 0 0] ∧ pool 1 0 ∈ s.spentNames := by
  refine ⟨_, (((refl.tail (Step.issue init 0 0 le_rfl (by simp [init]) (by simp [init]))).tail
    (Step.snap _ _ le_rfl)).tail (Step.activate _ (fun _ => 0) ?_)).tail
    (Step.spend _ (pool 1 0) (birth 0 0) ?_ ?_), rfl, Or.inl rfl⟩ <;> simp [init]

open Relation.ReflTransGen in
/-- If the pause can end while the snapshot stays, an issue is spent twice. -/
theorem late_activation_fails : ∃ s, Relation.ReflTransGen
    (fun s t => Step s t ∨ t = { s with paused := ∅ }) init s ∧ s.spent = [birth 0 0, birth 0 0] := by
  refine ⟨_, (((((refl.tail (.inl (Step.issue init 0 0 le_rfl (by simp [init]) (by simp [init])))).tail
    (.inl (Step.snap _ _ le_rfl))).tail (.inr rfl)).tail (.inl (Step.spend _ (birth 0 0) (birth 0 0) ?_ ?_))).tail
    (.inl (Step.activate _ (fun _ => 0) ?_))).tail (.inl (Step.spend _ (pool 1 0) (birth 0 0) ?_ ?_)), rfl⟩ <;>
    simp [init]

open Relation.ReflTransGen in
/-- If names are forgotten at the end of the epoch in which they were issued, an issue is spent twice. -/
theorem early_forgetting_fails : ∃ s, Relation.ReflTransGen
    (fun s t => Step s t ∨ t = { s with epoch := s.epoch + 1, remembered := ∅ }) init s ∧
    s.spent = [birth 0 0, birth 0 0] := by
  refine ⟨_, ((((refl.tail (.inl (Step.issue init 0 0 le_rfl (by simp [init]) (by simp [init])))).tail
    (.inl (Step.spend _ (birth 0 0) (birth 0 0) ?_ ?_))).tail (.inr rfl)).tail
    (.inl (Step.issue _ 0 0 ?_ ?_ ?_))).tail (.inl (Step.spend _ (birth 0 0) (birth 0 0) ?_ ?_)), rfl⟩ <;>
    simp [init]
end BroadcastKeyShift
#print axioms BroadcastKeyShift.ledger
#print axioms BroadcastKeyShift.spend_after_hop
#print axioms BroadcastKeyShift.late_activation_fails
#print axioms BroadcastKeyShift.early_forgetting_fails
