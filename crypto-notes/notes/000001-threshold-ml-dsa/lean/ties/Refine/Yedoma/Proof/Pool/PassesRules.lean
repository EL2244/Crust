import Refine.Yedoma.Proof.Pool.PassesKeeps
/-! # A pass acts as the model's verdict -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
open yedoma.profile (Kind)
open _root_.ExactSeeds (BatchReq)
open _root_.ExactSeeds.Protocol (Local Hold Item partsOf newOf)
variable {p : Profile} {P : Pool} {o : Order} {made : Outputs} {N b : ℕ} {ν : Naming} {r : BatchReq N}

theorem idxOf_only {β : Type} [BEq β] [LawfulBEq β] {l : List β} {i : ℕ} {y : β} (e : l[i]? = some y) (h : ∀ j, l[j]? = some y → j = i) :
    l.idxOf y = i := h _ (getElem?_idxOf (mem_of_getElem? e))

section
variable (m : P.MayPass p o made) (k : ν.Asks b P o r) (u : ν.Numbers b o made.digest)
include m u in
theorem item_nameOf {x : Named} {c : Kind} (h : (x, c) ∈ o.named) : ν.item (itemOf c) (o.nameOf made.digest (x, c)) = ν.named b c x := by
  cases x with
  | carried => rfl
  | new i =>
    rcases named_kind h with rfl | rfl
    · exact u.1 i (kept_range m h)
    · exact u.2.1 i (fresh_range m h)
include k in
theorem partsOf_kept : partsOf r .kept = o.attempts.map fun a => ν.named b .Kept a.1 := by simp [partsOf, k.attempts]
include k in
theorem partsOf_fresh : partsOf r .fresh = o.attempts.map fun a => ν.named b .Fresh a.2 := by simp [partsOf, k.attempts]
include m k u
/-- The place of a named part in the model's list is the number of its attempt. -/
theorem place_kept {i : ℕ} {a} (e : o.attempts[i]? = some a) : ν.item .kept (keptName o made a) ∈ partsOf r .kept ∧
    ∀ j, (partsOf r .kept)[j]? = some (ν.item .kept (keptName o made a)) ↔ j = i := by
  have one : ∀ {j : ℕ} {c}, o.attempts[j]? = some c → (partsOf r .kept)[j]? = some (ν.item .kept (keptName o made c)) := fun h => by
    rw [partsOf_kept k, getElem?_map, h, Option.map_some, ← item_nameOf m u (mem_named_of h).1]; rfl
  refine ⟨mem_of_getElem? (one e), fun j => ⟨fun h => ?_, fun h => h ▸ one e⟩⟩
  have lt : j < o.attempts.length := by simpa [partsOf_kept k] using (List.getElem?_eq_some_iff.1 h).1
  have e' := List.getElem?_eq_getElem lt
  have := ν.apart.1 _ (Option.some.inj ((one e').symm.trans h))
  exact named_apart m.formed e' e (.inl (by simpa using nameOf_inj m (mem_named_of e').1 (mem_named_of e).1 this))
theorem place_fresh {i : ℕ} {a} (e : o.attempts[i]? = some a) : ν.item .fresh (freshName o made a) ∈ partsOf r .fresh ∧
    ∀ j, (partsOf r .fresh)[j]? = some (ν.item .fresh (freshName o made a)) ↔ j = i := by
  have one : ∀ {j : ℕ} {c}, o.attempts[j]? = some c → (partsOf r .fresh)[j]? = some (ν.item .fresh (freshName o made c)) := fun h => by
    rw [partsOf_fresh k, getElem?_map, h, Option.map_some, ← item_nameOf m u (mem_named_of h).2]; rfl
  refine ⟨mem_of_getElem? (one e), fun j => ⟨fun h => ?_, fun h => h ▸ one e⟩⟩
  have lt : j < o.attempts.length := by simpa [partsOf_fresh k] using (List.getElem?_eq_some_iff.1 h).1
  have e' := List.getElem?_eq_getElem lt
  have := ν.apart.1 _ (Option.some.inj ((one e').symm.trans h))
  exact named_apart m.formed e' e (.inr (by simpa using nameOf_inj m (mem_named_of e').2 (mem_named_of e).2 this))
/-- A part that the model's list holds is named by an attempt. -/
theorem of_partsOf {x : Held Part} (h : ν.part x ∈ partsOf r (itemOf x.item.kind)) :
    ∃ (i : ℕ) (a : Named × Named), o.attempts[i]? = some a ∧ (keptName o made a = x.name ∨ x.name = freshName o made a) := by
  have kept : itemOf x.item.kind = .kept → ∃ (i : ℕ) (a : Named × Named), o.attempts[i]? = some a ∧
      (keptName o made a = x.name ∨ x.name = freshName o made a) := fun c => by
    rw [Naming.part, c, partsOf_kept k] at h
    obtain ⟨a, ha, e⟩ := mem_map.1 h
    obtain ⟨i, ha⟩ := mem_iff_getElem?.1 ha
    exact ⟨i, a, ha, .inl (ν.apart.1 _ ((item_nameOf m u (mem_named_of ha).1).trans e))⟩
  cases c : x.item.kind with
  | Fresh =>
    rw [Naming.part, c, itemOf, partsOf_fresh k] at h
    obtain ⟨a, ha, e⟩ := mem_map.1 h
    obtain ⟨i, ha⟩ := mem_iff_getElem?.1 ha
    exact ⟨i, a, ha, .inr (ν.apart.1 _ ((item_nameOf m u (mem_named_of ha).2).trans e)).symm⟩
  | _ => exact kept (by rw [c]; rfl)
/-- A held part is old, or new with its number in the model. -/
theorem held_part {x : Held Part} (h : x ∈ held P o made) : x ∈ P.parts ∧ (ν.part x).1 ≠ b ∨
    x.state = .locked ∧ (ν.part x).1 = b ∧ (ν.part x).2 < newOf r (itemOf x.item.kind) ∧
      ¬ (itemOf x.item.kind = .kept ∧ made.kept[(ν.part x).2]? = some none ∨
        itemOf x.item.kind = .fresh ∧ made.fresh[(ν.part x).2]? = some none) := by
  rcases mem_held.1 h with h | ⟨i, y, hi, rfl⟩ | ⟨i, y, hi, rfl⟩
  · exact .inl ⟨h, k.old.2.1 x h⟩
  · have lt := m.counts.1 ▸ (List.getElem?_eq_some_iff.1 hi).1
    simp [Naming.part, (m.shapes.1 y (mem_of_getElem? hi)).2, itemOf, u.1 i lt, newOf, k.counts.1, lt, hi]
  · have lt := m.counts.2.1 ▸ (List.getElem?_eq_some_iff.1 hi).1
    have := u.2.1 i lt
    simp only [Order.index] at this
    simp [Naming.part, (m.shapes.2.1 y (mem_of_getElem? hi)).2, itemOf, this, newOf, k.counts.2.1, lt, hi]
end

theorem itemOf_ne (c : Kind) : itemOf c ≠ .gate := by cases c <;> simp [itemOf]
theorem hold_locked {n : ℕ} {s : State} : ν.hold n s = .locked n ↔ s = .locked := by cases s <;> simp [Naming.hold]
theorem hold_other {n n' : ℕ} {s : State} (h : s ≠ .locked) : ν.hold n s = ν.hold n' s := by cases s <;> simp_all [Naming.hold]
theorem gives_of {α : Type} {l : List (Option α)} {i : ℕ} (h : i < l.length) (ne : l[i]? ≠ some none) : ∃ x, l[i]? = some (some x) := by
  rw [List.getElem?_eq_getElem h] at *
  cases e : l[i] <;> simp_all
theorem hold_bound {n : ℕ} {s : State} {y} (h : ν.hold n s = .bound y) : ∃ a, s = .bound a ∧ ν.attempt a = y := by
  cases s <;> simp_all [Naming.hold]

theorem pass_reads {Γ : ExactSeeds.Profile} {n : ℕ} {L : Local Γ.N} {r : BatchReq Γ.N} (carry : Γ.carry = true) (s : P.Sound p)
    (rd : ν.Reads b n P L) (k : ν.Asks b P o r) (m : P.MayPass p o made) (u : ν.Numbers b o made.digest) (b' : ℕ) :
    ν.Reads b' n (P.pass o made) (forget
      ((L.verdict b r true).close Γ (((List.range o.attempts.length).filter (¬ P.Binds o made ·)).map (b, ·)))
      fun k y => y.1 = b ∧ (k = .kept ∧ made.kept[y.2]? = some none ∨ k = .fresh ∧ made.fresh[y.2]? = some none)) := by
  have d := passed s m
  generalize P.pass o made = R at d ⊢
  generalize hC : ((List.range o.attempts.length).filter (¬ P.Binds o made ·)).map (b, ·) = C
  have inC : ∀ y, y ∈ C ↔ y.1 = b ∧ y.2 < o.attempts.length ∧ ¬ P.Binds o made y.2 := fun y => by
    rw [← hC]; simp only [mem_map, mem_filter, mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨i, h, e⟩ => e ▸ ⟨rfl, h⟩, fun h => ⟨y.2, h.2, by rw [← h.1]⟩⟩
  have lt : ∀ {i : ℕ} {a}, o.attempts[i]? = some a → i < o.attempts.length := fun e => (List.getElem?_eq_some_iff.1 e).1
  -- The verdict on what the batch has locked or made, and on all else.
  let New (c : Item) (y : ℕ × ℕ) : Prop := c ≠ .gate ∧ L.hold c y = .locked b ∨ (y.1 = b ∧ y.2 < newOf r c)
  have v0 : ∀ c y, ¬ New c y → (L.verdict b r true).hold c y = L.hold c y := fun c y h => if_neg h
  have v1 : ∀ c y, New c y → y ∉ partsOf r c → (L.verdict b r true).hold c y = .free := fun c y h h' =>
    (if_pos h).trans (by simp [h'])
  have v2 : ∀ c y i, New c y → (∀ j, (partsOf r c)[j]? = some y ↔ j = i) → (L.verdict b r true).hold c y = .bound (b, i) := fun c y i h h' =>
    (if_pos h).trans (by simp [mem_of_getElem? ((h' i).2 rfl), idxOf_only ((h' i).2 rfl) fun j e => (h' j).1 e])
  have c0 : ∀ (M : Local Γ.N) c y, (∀ a ∈ C, M.hold c y ≠ .bound a) → (M.close Γ C).hold c y = M.hold c y := fun M c y h =>
    if_neg (by simpa using h)
  have c1 : ∀ (M : Local Γ.N) c y a, a ∈ C → M.hold c y = .bound a → (M.close Γ C).hold c y = if c = .kept then .free else .gone :=
    fun M c y a h h' => (if_pos ⟨a, h, h'⟩).trans (by simp [carry])
  have locked : ∀ x ∈ held P o made, x.state = .locked → New (itemOf x.item.kind) (ν.part x) := fun x hx st =>
    (held_part m k u hx).imp (fun h => ⟨itemOf_ne _, by rw [rd.parts x h.1, st]; rfl⟩) fun h => ⟨h.2.1, h.2.2.1⟩
  have oldBound : ∀ x ∈ P.parts, ∀ a ∈ C, ν.hold b x.state ≠ .bound a := fun x hx a ha e => by
    obtain ⟨y, st, rfl⟩ := hold_bound e
    obtain ⟨t, ht, rfl, -⟩ := (s.parts x hx).2 y st
    exact k.old.2.2.2 t ht ((inC _).1 ha).1
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun c y h => ?_, fun y => ?_⟩
  · obtain ⟨x, hx, f, nm, it, st⟩ := d.parts z hz
    have ey : ν.part z = ν.part x := by simp [Naming.part, nm, it]
    rw [ey, it]
    refine (if_neg fun h => (held_part m k u hx).elim (fun t => t.2 h.1) fun t => t.2.2.2 h.2).trans ?_
    have bound : ∀ {i : ℕ} {a}, o.attempts[i]? = some a → keptName o made a = x.name →
        itemOf x.item.kind = .kept ∧ (L.verdict b r true).hold (itemOf x.item.kind) (ν.part x) = .bound (b, i) := fun ha e => by
      obtain ⟨st, kd⟩ := kept_locked m ha hx e
      refine ⟨by rw [kd]; rfl, v2 _ _ _ (locked x hx st) ?_⟩
      rw [Naming.part, kd, ← e]
      exact (place_kept m k u ha).2
    rcases st with ⟨i, a, ha, g, e, st⟩ | ⟨no, st⟩
    · rw [c0 _ _ _ fun t ht e' => ?_, (bound ha e).2, st, Naming.hold, u.2.2.2 i (lt ha)]
      rw [(bound ha e).2] at e'
      exact ((inC _).1 (Hold.bound.inj e' ▸ ht)).2.2 g
    · by_cases lk : x.state = .locked
      · rw [st, if_pos lk]
        by_cases h : ν.part x ∈ partsOf r (itemOf x.item.kind)
        · obtain ⟨i, a, ha, e | e⟩ := of_partsOf m k u h
          · rw [c1 _ _ _ (b, i) ((inC _).2 ⟨rfl, lt ha, fun g => no i a ha g e⟩) (bound ha e).2, if_pos (bound ha e).1]; rfl
          · exact absurd e (f a (mem_of_getElem? ha))
        · rw [c0 _ _ _ (by simp [v1 _ _ (locked x hx lk) h]), v1 _ _ (locked x hx lk) h]; rfl
      · have old := held_old hx (.inl lk)
        have same : (L.verdict b r true).hold (itemOf x.item.kind) (ν.part x) = ν.hold b x.state := by
          rw [v0 _ _ ?_, rd.parts x old]
          rintro (⟨-, e⟩ | e)
          · exact lk (hold_locked.1 (rd.parts x old ▸ e))
          · exact k.old.2.1 x old e.1
        rw [c0 _ _ _ (same ▸ oldBound x old), same, st, if_neg lk]
        exact hold_other lk
  · refine (if_neg (by simp)).trans ?_
    rcases mem_append.1 (d.gates ▸ hz) with h | h
    · have same : (L.verdict b r true).hold .gate (ν.item .gate z.name) = ν.hold n z.state := by
        rw [v0 _ _ (by simp [New, k.old.2.2.1 z h]), rd.gates z h]
      rw [c0 _ _ _ fun a _ e => ?_, same]
      obtain ⟨y, st, -⟩ := hold_bound (same ▸ e)
      exact (s.gates z h).2 y st
    · obtain ⟨i, x, hi, rfl⟩ := mem_named.1 h
      have li : i < o.gates := by simpa [m.counts.2.2.2] using (List.getElem?_eq_some_iff.1 hi).1
      have e : ν.item .gate ⟨made.digest, o.gate 0 + i⟩ = (b, i) := by rw [← u.2.2.1 i li]; simp [Order.gate, Order.index, Nat.add_assoc]
      have free := v1 .gate (b, i) (.inr ⟨rfl, by simpa [newOf, k.counts.2.2] using li⟩) (by simp [partsOf])
      rw [e, c0 _ _ _ (by simp [free]), free]; rfl
  · have miss := mt (fun t => if_pos t) h
    have e3 : (forget ((L.verdict b r true).close Γ C) fun k y => y.1 = b ∧
        (k = .kept ∧ made.kept[y.2]? = some none ∨ k = .fresh ∧ made.fresh[y.2]? = some none)).hold c y =
        ((L.verdict b r true).close Γ C).hold c y := if_neg miss
    rw [e3] at h ⊢
    have part : ∀ x ∈ held P o made, x.state = .locked → itemOf x.item.kind = c → ν.part x = y →
        (∃ x ∈ R.parts, itemOf x.item.kind = c ∧ ν.part x = y) ∨ (c = .gate ∧ ∃ x ∈ R.gates, ν.item c x.name = y) ∨
          c = .fresh ∧ ∃ a ∈ R.attempts, ((L.verdict b r true).close Γ C).hold c y = .bound (ν.attempt a.name) := by
      rintro x hx st rfl rfl
      by_cases f : ∀ a ∈ o.attempts, x.name ≠ freshName o made a
      · obtain ⟨z, hz, nm, it, -⟩ := stays_as s m d hx f
        exact .inl ⟨z, hz, by rw [it], by simp [Naming.part, nm, it]⟩
      · simp only [not_forall, not_not] at f
        obtain ⟨a, ha, e⟩ := f
        have kd := (fresh_locked m ha hx e).2
        obtain ⟨i, ha⟩ := mem_iff_getElem?.1 ha
        have v := v2 _ _ i (locked x hx st) (by rw [Naming.part, kd, e]; exact (place_fresh m k u ha).2)
        have g : P.Binds o made i := by
          by_contra g
          exact h ((c1 _ _ _ (b, i) ((inC _).2 ⟨rfl, lt ha, g⟩) v).trans (by rw [kd]; rfl))
        obtain ⟨t, ht, et, -⟩ := binds_attempt m d ha g
        refine .inr (.inr ⟨by rw [kd]; rfl, t, ht, ?_⟩)
        rw [c0 _ _ _ fun a' ha' e' => ((inC _).1 (Hold.bound.inj (v.symm.trans e') ▸ ha')).2.2 g, v, et, u.2.2.2 i (lt ha)]
    by_cases nw : New c y
    · rcases nw with ⟨ng, e⟩ | ⟨e, li⟩
      · rcases rd.others c y (by simp [e]) with ⟨x, hx, rfl, rfl⟩ | ⟨t, -⟩ | ⟨-, a, -, t⟩
        · exact part x (mem_held.2 (.inl hx)) (hold_locked.1 (rd.parts x hx ▸ e)) rfl rfl
        · exact absurd t ng
        · simp [e] at t
      · obtain ⟨_, i⟩ := y
        obtain rfl : _ = b := e
        cases c <;> simp only [newOf, k.counts.1, k.counts.2.1, k.counts.2.2] at li
        · obtain ⟨x, hx⟩ : ∃ x, made.kept[i]? = some (some x) := gives_of (m.counts.1 ▸ li) fun t => miss ⟨rfl, .inl ⟨rfl, t⟩⟩
          have kd := (m.shapes.1 x (mem_of_getElem? hx)).2
          exact part _ (mem_held.2 (.inr (.inl ⟨i, x, hx, rfl⟩))) rfl (by rw [kd]; rfl) (by rw [Naming.part, kd]; exact u.1 i li)
        · obtain ⟨x, hx⟩ : ∃ x, made.fresh[i]? = some (some x) := gives_of (m.counts.2.1 ▸ li) fun t => miss ⟨rfl, .inr ⟨rfl, t⟩⟩
          have kd := (m.shapes.2.1 x (mem_of_getElem? hx)).2
          exact part _ (mem_held.2 (.inr (.inr ⟨i, x, hx, rfl⟩))) rfl (by rw [kd]; rfl) (by rw [Naming.part, kd]; exact u.2.1 i li)
        · have lg : i < made.gates.length := m.counts.2.2.2 ▸ li
          refine .inr (.inl ⟨rfl, _, d.gates ▸ mem_append_right _ (mem_named.2 ⟨i, made.gates[i], by simp [lg], rfl⟩), ?_⟩)
          rw [← u.2.2.1 i li]; simp [Order.gate, Order.index, Nat.add_assoc]
    · have ng : L.hold c y ≠ .gone := fun e => h (by rw [c0 _ _ _ (by simp [v0 c y nw, e]), v0 c y nw, e])
      rcases rd.others c y ng with ⟨x, hx, rfl, rfl⟩ | ⟨t, x, hx, e⟩ | ⟨t, a, ha, e⟩
      · exact .inl ⟨x, old_stays s m d hx fun st => nw (locked x (mem_held.2 (.inl hx)) st), rfl, rfl⟩
      · exact .inr (.inl ⟨t, x, d.gates ▸ mem_append_left _ hx, e⟩)
      · refine .inr (.inr ⟨t, a, (d.attempts a).2 (.inl ha), ?_⟩)
        rw [c0 _ _ _ fun a' ha' e' => ?_, v0 c y nw, e]
        rw [v0 c y nw, e] at e'
        exact k.old.2.2.2 a ha ((inC _).1 (Hold.bound.inj e' ▸ ha')).1
  · have len : r.attempts.length = o.attempts.length := by simp [k.attempts]
    show (if y ∈ C then false else if true = true ∧ y.1 = b ∧ y.2 < r.attempts.length then true else L.ready y) = true ↔ _
    rw [len]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i nc
        split at h
        · rename_i t
          have g : P.Binds o made y.2 := by_contra fun g => nc ((inC y).2 ⟨t.2.1, t.2.2, g⟩)
          obtain ⟨a, ha, e, -, st⟩ := binds_attempt m d (List.getElem?_eq_getElem t.2.2) g
          exact ⟨a, ha, st, by rw [e, u.2.2.2 _ t.2.2, ← t.2.1]⟩
        · obtain ⟨a, ha, t⟩ := (rd.ready y).1 h
          exact ⟨a, (d.attempts a).2 (.inl ha), t⟩
    · rintro ⟨a, ha, st, rfl⟩
      rcases (d.attempts a).1 ha with h | ⟨i, c, l, hc, g, -, f, -, -, rfl⟩
      · have := k.old.2.2.2 a h
        simpa [inC, this] using (rd.ready _).2 ⟨a, h, st, rfl⟩
      · simp [inC, u.2.2.2 i (lt hc), g, lt hc]
end Refine.Yedoma.Proof
