import Refine.ChainBoard.Spec.Runs

/-! # Sets of parties, and what a step of the board keeps -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical
open Consensus.Receipts (Stage)

variable {R : Rules}

@[simp] theorem mem_members {S : Parties} {i : Fin R.n} : i ∈ members R S ↔ i.val + 1 ∈ S := by simp [members]

theorem exists_member {j : ℕ} (h : j ∈ Icc 1 R.n) : ∃ i : Fin R.n, j = i.val + 1 := by
  rw [mem_Icc] at h
  exact ⟨⟨j - 1, by omega⟩, by simp; omega⟩

theorem succ_mem (i : Fin R.n) : i.val + 1 ∈ Icc 1 R.n := by
  have := i.isLt
  rw [mem_Icc]; omega

theorem member_succ (i : Fin R.n) : member R (i.val + 1) = some i := by
  have := i.isLt
  simp only [member]
  rw [dif_pos (by omega)]
  simp

theorem card_members {S : Parties} (h : S ⊆ Icc 1 R.n) : #(members R S) = #S := by
  refine card_bij (fun i _ => i.val + 1) (fun i hi => mem_members.1 hi) (fun a _ b _ e => Fin.ext (by omega)) ?_
  intro j hj
  obtain ⟨i, rfl⟩ := exists_member (h hj)
  exact ⟨i, mem_members.2 hj, rfl⟩

theorem members_subset {S T : Parties} (h : S ⊆ Icc 1 R.n) : members R S ⊆ members R T ↔ S ⊆ T := by
  constructor
  · intro hs j hj
    obtain ⟨i, rfl⟩ := exists_member (h hj)
    exact mem_members.1 (hs (mem_members.2 hj))
  · intro hs i hi
    exact mem_members.2 (hs (mem_members.1 hi))

theorem members_mono {S T : Parties} (h : S ⊆ T) : members R S ⊆ members R T :=
  fun _ hi => mem_members.2 (h (mem_members.1 hi))

theorem members_inj {S T : Parties} (hS : S ⊆ Icc 1 R.n) (hT : T ⊆ Icc 1 R.n) : members R S = members R T ↔ S = T :=
  ⟨fun e => Subset.antisymm ((members_subset hS).1 e.le) ((members_subset hT).1 e.ge), fun e => e ▸ rfl⟩

@[simp] theorem members_empty : members R ∅ = ∅ := by ext; simp

theorem members_eq_empty {S : Parties} (h : S ⊆ Icc 1 R.n) : members R S = ∅ ↔ S = ∅ := by
  rw [← members_empty (R := R), members_inj h (empty_subset _)]

theorem members_insert (S : Parties) (i : Fin R.n) : members R (insert (i.val + 1) S) = insert i (members R S) := by
  ext x
  simp [Fin.ext_iff]

theorem members_inter (S T : Parties) : members R (S ∩ T) = members R S ∩ members R T := by ext; simp

theorem members_all : members R (Icc 1 R.n) = univ := by
  ext i
  simp only [mem_members, succ_mem, mem_univ]

theorem mem_those {s : Session} {p : Place → Prop} {j : ℕ} :
    j ∈ s.those p ↔ j ∈ Icc 1 s.rules.n ∧ ∃ a ∈ s.posts j, p a := by simp only [Session.those, mem_filter]

theorem those_subset {s : Session} (h : s.rules = R) (p : Place → Prop) : s.those p ⊆ Icc 1 R.n :=
  fun _ hj => h ▸ (mem_those.1 hj).1

theorem bound_subset {s : Session} (h : s.rules = R) : s.bound ⊆ Icc 1 R.n := by
  unfold Session.bound
  split
  · exact those_subset h _
  · exact empty_subset _

theorem succ_le (r : ℕ) : succ r ≤ r + 1 := by unfold succ; omega
theorem succ_eq {r : ℕ} (h : succ r < 65535) : succ r = r + 1 := by unfold succ at *; omega

/-- The roots that a session has taken. -/
def taken (s : Session) : ℕ := (if s.roots.table.isSome then 1 else 0) + if s.roots.keys.isSome then 1 else 0

theorem apply_some {s s' : Session} {h : ℕ} {e : Entry} (ha : s.apply h e = some s') :
    s.Admits e ∧ s.rules.Authentic e ∧ s.put h e = some s' := by
  unfold Session.apply at ha
  split at ha
  · exact ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, ha⟩
  · cases ha

theorem name_some {s s' : Session} {r : Dig} {c p : Bytes} (hn : s.name r c p = some s') (hd : ¬ s.Done) :
    (∃ x y, s' = { s with roots := x, named := y }) ∧ taken s' = taken s + 1 := by
  unfold Session.name at hn
  have hk : s.roots.keys = none := by
    by_contra hk
    exact hd (Or.inl (Option.isSome_iff_ne_none.2 hk))
  split at hn
  · rename_i ht
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 hn
    split at hz
    · cases hz
      exact ⟨⟨_, _, rfl⟩, by simp [taken, ht, hk]⟩
    · cases hz
  · rename_i t ht
    split at hn
    · cases hn
      exact ⟨⟨_, s.named, rfl⟩, by simp [taken, ht, hk]⟩
    · cases hn

/-- A root opens the next round. -/
theorem apply_root {s s' : Session} {h : ℕ} {e : Entry} (ha : s.apply h e = some s') (he : e.place = none) :
    (∃ x y, s' = Session.next { s with roots := x, named := y } h) ∧ taken s' = taken s + 1 := by
  obtain ⟨had, -, hp⟩ := apply_some ha
  cases e <;> simp only [Entry.place, reduceCtorEq] at he
  simp only [Session.put] at hp
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨⟨x, y, rfl⟩, ht⟩ := name_some hu had.2.1
  exact ⟨⟨x, y, rfl⟩, ht⟩

/-- Another entry changes posts, steps and readers alone. -/
theorem apply_placed {s s' : Session} {h : ℕ} {e : Entry} (ha : s.apply h e = some s') (he : e.place.isSome) :
    ∃ x y z, s' = { s with posts := x, steps := y, readers := z } := by
  obtain ⟨-, -, hp⟩ := apply_some ha
  cases e <;> simp only [Session.put, Option.some.injEq] at hp
  · exact ⟨_, _, s.readers, hp.symm⟩
  · exact ⟨_, s.steps, _, hp.symm⟩
  · exact ⟨_, s.steps, s.readers, hp.symm⟩
  · exact ⟨_, s.steps, _, hp.symm⟩
  · simp [Entry.place] at he

theorem apply_keeps {s s' : Session} {h : ℕ} {e : Entry} (ha : s.apply h e = some s') :
    s'.rules = s.rules ∧ s'.closed = s.closed ∧ s'.participants = s.participants ∧
    s'.round + taken s ≤ s.round + taken s' ∧ (s'.round < 65535 → s.round ≤ s'.round) := by
  cases he : e.place with
  | none =>
    obtain ⟨⟨x, y, rfl⟩, ht⟩ := apply_root ha he
    refine ⟨rfl, rfl, rfl, ?_, fun hl => ?_⟩
    · rw [ht]
      have := succ_le s.round
      simp only [Session.next]
      omega
    · simp only [Session.next] at hl ⊢
      rw [succ_eq hl]
      omega
  | some x =>
    obtain ⟨x, y, z, rfl⟩ := apply_placed ha (by simp [he])
    exact ⟨rfl, rfl, rfl, le_rfl, fun _ => le_rfl⟩

/-- The session after a list of entries. -/
noncomputable abbrev applyAll (h : ℕ) (s : Session) (l : List Entry) : Option Session := l.foldlM (fun s e => s.apply h e) s

theorem applyAll_cons {h : ℕ} {s s' : Session} {e : Entry} {l : List Entry} :
    applyAll h s (e :: l) = some s' ↔ ∃ u, s.apply h e = some u ∧ applyAll h u l = some s' := by
  simp [applyAll, List.foldlM_cons, Option.bind_eq_some_iff]

theorem applyAll_snoc {h : ℕ} {s s' : Session} {e : Entry} {l : List Entry} :
    applyAll h s (l ++ [e]) = some s' ↔ ∃ u, applyAll h s l = some u ∧ u.apply h e = some s' := by
  simp [applyAll, List.foldlM_append, Option.bind_eq_some_iff]

theorem applyAll_keeps {h : ℕ} {l : List Entry} {s s' : Session} (ha : applyAll h s l = some s') :
    s'.rules = s.rules ∧ s'.closed = s.closed ∧ s'.participants = s.participants ∧
    s'.round + taken s ≤ s.round + taken s' ∧ (s'.round < 65535 → s.round ≤ s'.round) := by
  induction l generalizing s with
  | nil =>
    cases ha
    exact ⟨rfl, rfl, rfl, le_rfl, fun _ => le_rfl⟩
  | cons e l ih =>
    obtain ⟨u, hu, hl⟩ := applyAll_cons.1 ha
    obtain ⟨a, b, c, d, e⟩ := apply_keeps hu
    obtain ⟨a', b', c', d', e'⟩ := ih hl
    refine ⟨a'.trans a, b'.trans b, c'.trans c, by omega, fun hx => ?_⟩
    have := e' hx
    have := e (by omega)
    omega

theorem advance_keeps (s : Session) (w h : ℕ) : (s.advance w h).rules = s.rules ∧ (s.advance w h).roots = s.roots ∧
    ((s.advance w h).round = s.round ∨ (s.advance w h).round = succ s.round) := by
  unfold Session.advance
  split
  · split
    · exact ⟨rfl, rfl, .inl rfl⟩
    · split
      · exact ⟨rfl, rfl, .inr rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩
    · split
      · exact ⟨rfl, rfl, .inr rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inr rfl⟩
  · exact ⟨rfl, rfl, .inl rfl⟩

theorem block_some {s s' : Session} {w h : ℕ} {l : List Entry} :
    s.block w h l = some s' ↔ ∃ u, applyAll h { s with closed := none } l = some u ∧ u.advance w h = s' := by
  simp only [Session.block, Option.map_eq_some_iff]

theorem advance_mono {s : Session} {w h : ℕ} (hl : (s.advance w h).round < 65535) : s.round ≤ (s.advance w h).round := by
  rcases (advance_keeps s w h).2.2 with e | e
  · omega
  · rw [e] at hl ⊢
    rw [succ_eq hl]
    omega

theorem block_keeps {s s' : Session} {w h : ℕ} {l : List Entry} (hb : s.block w h l = some s') :
    s'.rules = s.rules ∧ s'.round + taken s ≤ s.round + taken s' + 1 ∧ (s'.round < 65535 → s.round ≤ s'.round) := by
  obtain ⟨u, hu, rfl⟩ := block_some.1 hb
  obtain ⟨a, -, -, d, e⟩ := applyAll_keeps hu
  obtain ⟨a', b', c'⟩ := advance_keeps u w h
  have ht : taken (u.advance w h) = taken u := by simp only [taken, b']
  have hs : taken { s with closed := none } = taken s := rfl
  refine ⟨a'.trans a, ?_, fun hx => ?_⟩
  · have := succ_le u.round
    simp only [hs] at d
    omega
  · have := advance_mono hx
    have := e (by omega)
    simp only at this
    omega

/-- Twice the round, and one more once its posts have ended. -/
def weight (s : Session) : ℕ := 2 * s.round + if s.stage = .posts then 0 else 1

theorem apply_weight {s s' : Session} {h : ℕ} {e : Entry} (ha : s.apply h e = some s') :
    weight s' + 2 * taken s ≤ weight s + 2 * taken s' := by
  cases he : e.place with
  | none =>
    obtain ⟨⟨x, y, rfl⟩, ht⟩ := apply_root ha he
    rw [ht]
    have := succ_le s.round
    simp only [weight, Session.next, if_true]
    omega
  | some x =>
    obtain ⟨x, y, z, rfl⟩ := apply_placed ha (by simp [he])
    exact le_rfl

theorem applyAll_weight {h : ℕ} {l : List Entry} {s s' : Session} (ha : applyAll h s l = some s') :
    weight s' + 2 * taken s ≤ weight s + 2 * taken s' := by
  induction l generalizing s with
  | nil =>
    cases ha
    exact le_rfl
  | cons e l ih =>
    obtain ⟨u, hu, hl⟩ := applyAll_cons.1 ha
    have := apply_weight hu
    have := ih hl
    omega

theorem advance_weight (s : Session) (w h : ℕ) : weight (s.advance w h) ≤ weight s + 1 := by
  have := succ_le s.round
  unfold Session.advance
  (repeat' split) <;>
    simp only [weight, Session.enter, Session.close, Session.next, Session.standing, *, reduceCtorEq, if_true,
      if_false] <;> omega

theorem rounds : Rounds := by
  intro R w h₀ E es s h0 hp
  have key : ∀ k ≤ E, weight (s k) ≤ k + 2 + 2 * taken (s k) := by
    intro k
    induction k with
    | zero => intro _; simp [h0, Session.start, weight]
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, he⟩ := block_some.1 (hp k (by omega))
      have h1 : weight u + 2 * taken (s k) ≤ weight (s k) + 2 * taken u :=
        applyAll_weight (s := { s k with closed := none }) hu
      have h2 := advance_weight u w (h₀ + k + 1)
      have h3 : taken (u.advance w (h₀ + k + 1)) = taken u := by simp only [taken, (advance_keeps u w _).2.1]
      have := ih (by omega)
      rw [← he]
      omega
  have := key E le_rfl
  have : taken (s E) ≤ 2 := by unfold taken; split <;> split <;> omega
  have : 2 * (s E).round ≤ weight (s E) := Nat.le_add_right _ _
  omega

variable {w h₀ E : ℕ} {es : ℕ → List Entry} {s : ℕ → Session}

/-- Rounds rise along a run, and stay below the cap. -/
theorem run_mono (hr : Run R w h₀ E es s) {k m : ℕ} (hk : k ≤ m) (hm : m ≤ E) :
    (s k).round ≤ (s m).round ∧ (s m).round < 65535 := by
  have room : ∀ d k, k + d = E → (s k).round < 65535 := by
    intro d
    induction d with
    | zero => intro k e; have := hr.room; simp only [Nat.add_zero] at e; rwa [e]
    | succ d ih =>
      intro k e
      have h1 := ih (k + 1) (by omega)
      have := (block_keeps (hr.passes k (by omega))).2.2 h1
      omega
  refine ⟨?_, room (E - m) m (by omega)⟩
  induction hk with
  | refl => exact le_rfl
  | @step m hk ih =>
    have := (block_keeps (hr.passes m (by omega))).2.2 (room (E - (m + 1)) (m + 1) (by omega))
    exact le_trans (ih (by omega)) this

theorem run_rules (hr : Run R w h₀ E es s) {k : ℕ} (hk : k ≤ E) : (s k).rules = R := by
  induction k with
  | zero => rw [hr.opens]; rfl
  | succ k ih => exact (block_keeps (hr.passes k (by omega))).1.trans (ih (by omega))

end Refine.ChainBoard.Proof
