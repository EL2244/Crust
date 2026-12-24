import Refine.Yedoma.Proof.Pool.Cut
/-! # closeRun, fail, dropNamed and lock as such calls -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
variable {p : Profile} {P : Pool}

theorem Cut.refl (s : P.Sound p) : Cut P P (fun _ => False) (fun _ => False) (fun _ => False) :=
  ⟨s.names, by simp, by simp [freed], by simp, by simp, le_rfl⟩

theorem fail_cut (s : P.Sound p) : Cut P P.fail (fun _ => False) (·.state = .locked) (fun _ => False) :=
  parts_cut s (left_nodup _ s.names.1) (fun _ => mem_left) (left_length ..) (by
    refine ⟨.inl, fun h => h.elim id fun ⟨x, _, a, b⟩ => ?_⟩
    rw [a] at b; cases b)

/-- unhook closes the attempt with one name, or notes a loss. -/
theorem unhook_bound {Q : Pool} (n : (Q.parts.map (·.name)).Nodup ∧ (Q.gates.map (·.name)).Nodup ∧ (Q.attempts.map (·.name)).Nodup)
    (y : Name) : Cut Q (Q.unhook (.bound y)) (·.name = y) (fun _ => False) (fun _ => False) := by
  simp only [unhook, attempt]
  cases e : lastWith (fun a : Attempt => a.name = y) Q.attempts with
  | none =>
    have no := lastWith_none.1 e
    exact ⟨n, fun a => ⟨fun h => ⟨h, no a h⟩, And.left⟩, fun z => by
      have : ∀ x, freed Q (·.name = y) x = x := fun x => by
        simp only [freed]; rw [if_neg fun ⟨a, ha, t, _⟩ => no a ha t]
      simp [this], by simp, by simpa using fun a ha t => absurd t (no a ha), le_rfl⟩
  | some i =>
    obtain ⟨a, ea, rfl⟩ := lastWith_some e
    have ha := mem_of_getElem? ea
    refine closed_cut ⟨n.1, n.2.1⟩ (swapOut_nodup n.2.2 ea) (fun b => mem_swapOut n.2.2 ea) (fun b => ?_) ?_
    · simp only [ea, Option.toList_some, mem_singleton]
      exact ⟨fun h => by subst h; exact ⟨ha, rfl⟩, fun ⟨hb, t⟩ => same_of_name n.2.2 hb ha t⟩
    · have := (swapOut_cons_perm ea).length_eq; simp at this; omega
theorem unhook_names (Q : Pool) (s : State) : (Q.unhook s).parts.map (·.name) = Q.parts.map (·.name) := by
  cases s <;> simp only [unhook]
  cases Q.attempt _ <;> simp [closed]
theorem unhook_gates (Q : Pool) (s : State) : (Q.unhook s).gates = Q.gates := by
  cases s <;> simp only [unhook]
  cases Q.attempt _ <;> simp [closed]

/-- One part is dropped. -/
theorem drop_one (s : P.Sound p) {i : ℕ} {x : Held Part} (e : P.parts[i]? = some x) :
    Cut P (unhook { P with parts := swapOut P.parts i } x.state) (fun a => x.state = .bound a.name) (·.name = x.name) (fun _ => False) := by
  have hx := mem_of_getElem? e
  have len : (swapOut P.parts i).length ≤ P.parts.length := by have := (swapOut_cons_perm e).length_eq; simp at this; omega
  have out {b} := parts_cut (h := (·.name = x.name)) (b := b) s (swapOut_nodup s.names.1 e) (fun _ => mem_swapOut s.names.1 e) len
  have spent : (∃ z ∈ P.parts, z.name = x.name ∧ z.state = .spent) ↔ x.state = .spent :=
    ⟨fun ⟨z, hz, a, b⟩ => same_of_name s.names.1 hz hx a ▸ b, fun h => ⟨x, hx, rfl, h⟩⟩
  cases st : x.state with
  | bound y =>
    have one := out (b := P.broken) (by rw [spent, st]; simp)
    exact (one.trans (h' := fun _ => False) (unhook_bound one.names y)).congr (fun a _ => by simp [eq_comm]) (by simp) (by simp)
  | spent => exact (out (b := true) (by rw [spent, st]; simp)).congr (by simp) (by simp) (by simp)
  | free => exact (out (b := P.broken) (by rw [spent, st]; simp)).congr (by simp) (by simp) (by simp)
  | locked => exact (out (b := P.broken) (by rw [spent, st]; simp)).congr (by simp) (by simp) (by simp)

theorem dropParts_cut (short) : ∀ (k i : ℕ) (P : Pool), P.Sound p → P.parts.length ≤ i + k →
    (∀ y ∈ (P.parts.map (·.name)).take i, ¬ y.Fits short) → Cut P (dropParts short k i P)
      (fun a => ∃ x ∈ P.parts, x.name.Fits short ∧ x.state = .bound a.name) (·.name.Fits short) (fun _ => False) := by
  have done : ∀ (i : ℕ) (P : Pool), P.Sound p → P.parts.length ≤ i → (∀ y ∈ (P.parts.map (·.name)).take i, ¬ y.Fits short) → Cut P P
      (fun a => ∃ x ∈ P.parts, x.name.Fits short ∧ x.state = .bound a.name) (·.name.Fits short) (fun _ => False) := by
    intro i P s len no
    rw [take_of_length_le (by simpa using len)] at no
    have no' : ∀ x ∈ P.parts, ¬ x.name.Fits short := fun x hx => no _ (mem_map_of_mem hx)
    exact (Cut.refl s).congr (fun a _ => ⟨False.elim, fun ⟨x, hx, f, _⟩ => no' x hx f⟩) (fun x hx => ⟨False.elim, no' x hx⟩) (by simp)
  intro k
  induction k with
  | zero => exact fun i P s len no => done i P s len no
  | succ k ih =>
    intro i P s len no
    simp only [dropParts]
    cases e : P.parts[i]? with
    | none => exact done i P s (by simpa using e) no
    | some x =>
      have hi := (List.getElem?_eq_some_iff.1 e).1
      have hx := mem_of_getElem? e
      simp only [Option.elim_some]
      split
      · rename_i fit
        have one := drop_one s e
        have names := unhook_names { P with parts := swapOut P.parts i } x.state
        have s1 := one.sound s fun a _ z hz t u => same_of_name s.names.1 hz hx t ▸ u
        have rest := ih i _ s1 (by rw [← length_map (f := (·.name)), names, length_map, swapOut_length hi]; omega)
          (by rw [names, ← map_take, swapOut_take hi, map_take]; exact no)
        refine (one.trans (h' := (·.Fits short)) rest).congr (fun a ha => ?_) (fun z hz => ⟨fun t => t.elim (· ▸ fit) id, .inr⟩) (by simp)
        constructor
        · rintro (t | ⟨z, hz, f, t⟩)
          · exact ⟨x, hx, fit, t⟩
          · obtain ⟨w, hw, -, rfl⟩ := (one.parts z).1 hz
            rcases freed_state (P := P) (g := fun a => x.state = .bound a.name) w with ⟨u, -⟩ | ⟨u, -⟩ <;> rw [u] at t
            · exact ⟨w, hw, f, t⟩
            · cases t
        · rintro ⟨w, hw, f, t⟩
          by_cases c : x.state = .bound a.name
          · exact .inl c
          · refine .inr ⟨_, (one.parts _).2 ⟨w, hw, fun n => c (same_of_name s.names.1 hw hx n ▸ t), rfl⟩, f, ?_⟩
            rcases freed_state (P := P) (g := fun a => x.state = .bound a.name) w with ⟨u, -⟩ | ⟨-, b, -, v, u⟩
            · rw [u, t]
            · exact absurd (v.trans (u.symm.trans t)) c
      · rename_i fit
        refine ih (i + 1) P s (by omega) fun y hy => ?_
        rw [take_add_one, getElem?_map, e, mem_append] at hy
        rcases hy with hy | hy
        · exact no y hy
        · simp at hy; rwa [hy]

theorem dropNamed_cut (s : P.Sound p) (short) : Cut P (P.dropNamed short)
    (fun a => a.name.Fits short ∨ ∃ x ∈ P.parts, x.name.Fits short ∧ x.state = .bound a.name) (·.name.Fits short) (·.name.Fits short) := by
  have one := dropParts_cut (p := p) short P.parts.length 0 P s (by simp) (by simp)
  have s1 := one.sound s fun a _ x hx f t => ⟨x, hx, f, t⟩
  have two := gates_cut s1 (·.name.Fits short) (b := (dropParts short P.parts.length 0 P).broken ||
    decide (∃ x ∈ (without (·.name.Fits short) (dropParts short P.parts.length 0 P).gates).2, x.state ≠ .free)) (by simp [and_assoc])
  have three := shut_cut (two.sound s1 (by simp)) (·.name.Fits short)
  have all := ((one.trans (h' := fun _ => False) two).trans (h' := fun _ => False) three).congr
    (g' := fun a => a.name.Fits short ∨ ∃ x ∈ P.parts, x.name.Fits short ∧ x.state = .bound a.name) (h' := (·.name.Fits short))
    (j' := (·.name.Fits short)) (fun a _ => by simp [or_comm]) (by simp) (by simp)
  convert all using 1
  simp only [dropNamed]
  congr!

/-- closeRun before its gates are freed. -/
noncomputable def cleared (P : Pool) : Pool :=
  let Q := P.shut (·.started)
  ⟨(without (·.state = .spent) Q.parts).1, (without (·.state = .spent) Q.gates).1, Q.attempts, false⟩
theorem closeRun_eq (P : Pool) : P.closeRun = { cleared P with gates := release (fun _ => True) (cleared P).gates } := rfl
theorem cleared_attempts {a : Attempt} : a ∈ (cleared P).attempts ↔ a ∈ P.attempts ∧ ¬ a.started := mem_left
theorem cleared_gates {x : Held Gate} : x ∈ (cleared P).gates ↔ x ∈ P.gates ∧ x.state ≠ .spent := mem_left
theorem cleared_parts (s : P.Sound p) {y : Held Part} :
    y ∈ (cleared P).parts ↔ ∃ x ∈ P.parts, x.state ≠ .spent ∧ y = freed P (·.started) x := by
  simp only [cleared, mem_left, (shut_cut s _).parts]
  have : ∀ x, (freed P (·.started) x).state = .spent ↔ x.state = .spent := fun x => by
    rcases freed_state (P := P) (g := (·.started)) x with ⟨u, -⟩ | ⟨u, a, -, -, v⟩ <;> simp [*]
  constructor
  · rintro ⟨⟨x, hx, -, rfl⟩, n⟩; exact ⟨x, hx, mt (this x).2 n, rfl⟩
  · rintro ⟨x, hx, n, rfl⟩; exact ⟨⟨x, hx, id, rfl⟩, mt (this x).1 n⟩

/-- The parts with the names that S marks are locked. -/
noncomputable def locking (S : Name → Prop) (x : Held Part) : Held Part := if S x.name then { x with state := .locked } else x
@[simp] theorem locking_name (S) (x : Held Part) : (locking S x).name = x.name := by unfold locking; split <;> rfl
@[simp] theorem locking_item (S) (x : Held Part) : (locking S x).item = x.item := by unfold locking; split <;> rfl
/-- Q is P after a join on the parts that S marks. -/
structure Hooked (P Q : Pool) (S : Name → Prop) : Prop where
  parts : Q.parts = P.parts.map (locking S)
  gates : Q.gates = P.gates
  attempts : ∀ a, a ∈ Q.attempts ↔ a ∈ P.attempts ∧ ¬ S a.kept
  names : (Q.attempts.map (·.name)).Nodup
  broken : Q.broken = true ↔ P.broken = true ∨ ∃ a ∈ P.attempts, S a.kept ∧ a.started
  length : Q.attempts.length ≤ P.attempts.length

theorem Hooked.sound {Q S} (k : Hooked P Q S) (s : P.Sound p) : Q.Sound p := by
  refine ⟨⟨by simpa [k.parts, Function.comp_def] using s.names.1, k.gates ▸ s.names.2.1, k.names⟩, fun y hy => ?_, k.gates ▸ s.gates,
    fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_map.1 (k.parts ▸ hy)
    refine ⟨by simpa using (s.parts x hx).1, fun z e => ?_⟩
    by_cases c : S x.name <;> simp only [locking, c, if_true, if_false] at e ⊢
    · cases e
    · obtain ⟨a, ha, t, u⟩ := (s.parts x hx).2 z e
      exact ⟨a, (k.attempts a).2 ⟨ha, u ▸ c⟩, t, u⟩
  · obtain ⟨ha, n⟩ := (k.attempts a).1 ha
    obtain ⟨f1, f2, f3, t, u⟩ := s.attempts a ha
    refine ⟨f1, f2, f3, fun y hy e => ?_, u.imp (fun ⟨x, hx, e⟩ => ⟨_, k.parts ▸ mem_map_of_mem hx, by simpa using e⟩)
      fun ⟨v, w⟩ => ⟨v, k.broken.2 (.inl w)⟩⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (k.parts ▸ hy)
    rw [locking_name] at e
    rw [locking, if_neg (e ▸ n)]
    exact t x hx e

theorem Hooked.trans {Q R S T} (one : Hooked P Q S) (two : Hooked Q R T) : Hooked P R fun y => S y ∨ T y := by
  refine ⟨?_, two.gates.trans one.gates, fun a => ?_, two.names, ?_, two.length.trans one.length⟩
  · rw [two.parts, one.parts, map_map]
    refine map_congr_left fun z _ => ?_
    by_cases t : S z.name <;> by_cases u : T z.name <;> simp [locking, t, u]
  · rw [two.attempts, one.attempts]; tauto
  · rw [two.broken, one.broken]
    simp only [one.attempts]
    constructor
    · rintro ((t | ⟨a, ha, t, u⟩) | ⟨a, ⟨ha, -⟩, t, u⟩)
      exacts [.inl t, .inr ⟨a, ha, .inl t, u⟩, .inr ⟨a, ha, .inr t, u⟩]
    · rintro (t | ⟨a, ha, t, u⟩)
      · exact .inl (.inl t)
      · by_cases v : S a.kept
        exacts [.inl (.inr ⟨a, ha, v, u⟩), .inr ⟨a, ⟨ha, v⟩, t.resolve_left v, u⟩]

theorem lock_one (s : P.Sound p) {i : ℕ} {x : Held Part} (e : P.parts[i]? = some x) (ns : x.state ≠ .spent) :
    Hooked P { P.unhook x.state with parts := mark (P.unhook x.state).parts i .locked } (· = x.name) := by
  have hx := mem_of_getElem? e
  have plain : (∀ y, x.state ≠ .bound y) → Hooked P { P with parts := mark P.parts i .locked } (· = x.name) := fun nb => by
    have no : ∀ a ∈ P.attempts, a.kept ≠ x.name := fun a ha t =>
      ((s.attempts a ha).2.2.2.1 x hx t.symm).2.elim (nb _) fun u => ns u.1
    exact ⟨mark_eq s.names.1 e _, rfl, fun a => ⟨fun h => ⟨h, no a h⟩, And.left⟩, s.names.2.2,
      ⟨.inl, fun h => h.elim id fun ⟨a, ha, t, _⟩ => absurd t (no a ha)⟩, le_rfl⟩
  cases st : x.state with
  | spent => exact absurd st ns
  | free => exact plain (by simp [st])
  | locked => exact plain (by simp [st])
  | bound y =>
    have c := unhook_bound s.names y
    obtain ⟨b, hb, rfl, kb⟩ := (s.parts x hx).2 y st
    have same : ∀ a ∈ P.attempts, a.name = b.name ↔ a.kept = x.name := fun a ha =>
      ⟨fun t => same_of_name s.names.2.2 ha hb t ▸ kb, fun t => ((s.attempts a ha).2.2.2.1 x hx t.symm).2.elim
        (fun u => (State.bound.inj (st.symm.trans u)).symm) fun u => absurd u.1 ns⟩
    obtain ⟨n, en⟩ := lastWith_of_mem (p := fun a : Attempt => a.name = b.name) hb rfl
    obtain ⟨a, ea, na⟩ := lastWith_some en
    have parts : (P.unhook (.bound b.name)).parts = release (· = .bound b.name) P.parts := by
      simp [unhook, attempt, en, closed, ea, na]
    refine ⟨?_, unhook_gates .., fun a => ?_, c.names.2.2, ?_, ?_⟩
    · have e' : (release (· = .bound b.name) P.parts)[i]? = some { x with state := .free } := by simp [release, e, st]
      simp only [parts]
      rw [mark_eq (by simpa using s.names.1) e', release, map_map]
      refine map_congr_left fun z hz => ?_
      by_cases t : z.name = x.name
      · simp only [Function.comp, locking, t, if_true]; split <;> simp [t]
      · have : z.state ≠ .bound b.name := fun u => by
          obtain ⟨d, hd, v, w⟩ := (s.parts z hz).2 _ u
          exact t (w ▸ (same d hd).1 v)
        simp [Function.comp, locking, t, this]
    · exact (c.attempts a).trans (and_congr_right fun ha => by rw [same a ha])
    · rw [c.broken]; simp only [false_and, and_false, exists_false, or_false]
      exact or_congr_right (exists_congr fun a => and_congr_right fun ha => by rw [same a ha])
    · have := c.size
      have l := congrArg length (unhook_names P (.bound b.name))
      simp only [size, unhook_gates, length_map] at this l ⊢
      omega

theorem lock_hooked : ∀ (places : List ℕ) (P : Pool), P.Sound p → (∀ i ∈ places, ∃ x ∈ P.parts[i]?, x.state ≠ .spent) →
    Hooked P (P.lock places) fun y => ∃ i ∈ places, ∃ x ∈ P.parts[i]?, x.name = y := by
  intro places
  induction places with
  | nil => exact fun P s _ => ⟨(List.map_id'' (fun x => by simp [locking]) _).symm, rfl, by simp [lock], s.names.2.2, by simp [lock], le_rfl⟩
  | cons i rest ih =>
    intro P s h
    obtain ⟨x, e, ns⟩ := h i mem_cons_self
    have e : P.parts[i]? = some x := e
    have one := lock_one s e ns
    have at' : ∀ k : ℕ, (mark (P.unhook x.state).parts i .locked)[k]? = (P.parts[k]?).map (locking (· = x.name)) := fun k => by
      rw [← getElem?_map, ← one.parts]
    have two := ih _ (one.sound s) fun k hk => by
      obtain ⟨z, ez, nz⟩ := h k (mem_cons_of_mem _ hk)
      refine ⟨locking (· = x.name) z, by simp only [Option.mem_def] at ez ⊢; rw [at', ez]; rfl, ?_⟩
      unfold locking; split <;> simp [nz]
    have both : ∀ y, (∃ k ∈ i :: rest, ∃ z ∈ P.parts[k]?, z.name = y) ↔
        y = x.name ∨ ∃ k ∈ rest, ∃ z ∈ (mark (P.unhook x.state).parts i .locked)[k]?, z.name = y := fun y => by
      simp [at', e, eq_comm]
    have step : P.lock (i :: rest) = lock { P.unhook x.state with parts := mark (P.unhook x.state).parts i .locked } rest := by
      simp [lock, e]
    rw [step]
    exact funext (fun y => propext (both y)) ▸ one.trans two

/-- What admits has tested, and the join on its places. -/
theorem admits_ok (s : P.Sound p) {o U places} (h : P.admits o U = .ok places) :
    (∀ c ∈ o.carried, ∃ x ∈ P.parts, x.name = c.1 ∧ Serves x c.2 U o.online) ∧ (∀ i ∈ places, i < P.parts.length) ∧
      Hooked P (P.lock places) fun y => ∃ c ∈ o.carried, c.1 = y := by
  unfold admits at h
  split at h
  · rename_i all
    obtain rfl := Except.ok.inj h
    have got : ∀ c ∈ o.carried, ∀ i, find P.parts c.1 = some i → ∃ x, P.parts[i]? = some x ∧ x.name = c.1 ∧ Serves x c.2 U o.online := by
      intro c hc i e
      obtain ⟨k, ek, x, ex, sv⟩ := all c hc
      obtain rfl : k = i := Option.some.inj (Eq.trans (Eq.symm ek) e)
      obtain ⟨z, ez, n⟩ := find_some e
      obtain rfl : z = x := Option.some.inj (ez.symm.trans ex)
      exact ⟨z, ez, n, sv⟩
    refine ⟨fun c hc => ?_, fun i hi => ?_, ?_⟩
    · obtain ⟨i, e, -⟩ := all c hc
      obtain ⟨x, ex, t⟩ := got c hc i e
      exact ⟨x, mem_of_getElem? ex, t⟩
    · obtain ⟨c, hc, e⟩ := mem_filterMap.1 hi
      obtain ⟨x, ex, -⟩ := got c hc i e
      exact (List.getElem?_eq_some_iff.1 ex).1
    · have k := lock_hooked (o.carried.filterMap fun c => find P.parts c.1) P s fun i hi => by
        obtain ⟨c, hc, e⟩ := mem_filterMap.1 hi
        obtain ⟨x, ex, -, sv⟩ := got c hc i e
        exact ⟨x, ex, sv.2.2.2.2⟩
      convert k using 2 with y
      refine ⟨fun ⟨c, hc, t⟩ => ?_, fun ⟨i, hi, x, ex, t⟩ => ?_⟩
      · obtain ⟨i, e, -⟩ := all c hc
        obtain ⟨x, ex, n, -⟩ := got c hc i e
        exact ⟨i, mem_filterMap.2 ⟨c, hc, e⟩, x, ex, n.trans t⟩
      · obtain ⟨c, hc, e⟩ := mem_filterMap.1 hi
        obtain ⟨z, ez, n, -⟩ := got c hc i e
        obtain rfl : z = x := Option.some.inj (ez.symm.trans ex)
        exact ⟨c, hc, n.symm.trans t⟩
  · cases h
end Refine.Yedoma.Proof
