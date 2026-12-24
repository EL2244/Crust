import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRep
/-! # Reads of the store, lists by host and their weight -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {s' : HiddenStore G}

section
variable [h : Ev E v s (store β j p) c m]
include h in
theorem ev_count (i : ℕ) {x : ℕ} (e : ∀ u, slot β j i s u → upto j x u) (l : i < 2 ^ 6 := by decide) : Ev E v x hid (getCode i c) (m + 23) :=
  (ev_slot i h l).as fun _ g => hid_of (e _ g) (Ev.store h).1.cap
instance : Ev E v s.seeds (table (sized 514)) (getCode 4 c) (m + 23) := (ev_slot 4 h).as fun _ => id
instance (priority := 1100) : Ev E v s.cts.length hid (getCode 5 c) (m + 23) := ev_count 5 fun _ => id
instance (priority := 1100) : Ev E v s.kems.length hid (getCode 9 c) (m + 23) := ev_count 9 fun _ => id
instance (priority := 1100) : Ev E v s.pairs.length hid (getCode 11 c) (m + 23) := ev_count 11 fun _ => id
instance (priority := 1100) : Ev E v s.names.length hid (getCode 14 c) (m + 23) := ev_count 14 fun _ => id
instance (priority := 1100) : Ev E v s.shownKems.length hid (getCode 23 c) (m + 23) := ev_count 23 fun _ => id
instance (priority := 1100) : Ev E v s.sources.length hid (getCode 28 c) (m + 23) := ev_count 28 fun _ => id
instance : Ev E v s.hedge (Cost.both (sized β) (sized (β + 1))) (getCode 25 c) (m + 23) := (ev_slot 25 h).as fun _ => id
instance : Ev E v s.owner (maybe seat) (getCode 26 c) (m + 23) := (ev_slot 26 h).as fun _ => id
instance : Ev E v s.pos (upto (2 ^ 25)) (getCode 27 c) (m + 23) := (ev_slot 27 h).as fun _ => id
include h in
/-- A read of the table in field i. -/
theorem ev_read (i : ℕ) {X Y : Type} [Data X] {r : Rep Y} {g : X → Y} {x : X} (h' : Ev E v x (sized b) c' m') (e : ∀ u, slot β j i s u → table r g u)
    (l : i < 2 ^ 6 := by decide) : Ev E v (g x) r (ap .get (getCode i c) c') (m + m' + 2 * b + 25) :=
  (((ev_slot i h l).as (e' := g) e).op .get h' fun _ _ u u' => ⟨u'.1 ▸ u x, Nat.mul_le_mul_left 2 u'.2⟩).le (by omega)
theorem getD_eq (l : List (ℕ ⊕ Bytes)) (n : ℕ) : l.getD n (.inr []) = ((fun n : ℕ => l[n]?) n).getD (.inr []) := List.getD_eq_getElem?_getD
section
variable [h' : Ev E v n (sized b) c' m'] [l : MoulinMajority.Counted.Programs.Le b 301]
abbrev entryCode (i : ℕ) (c c' : Code) : Code := onSome (ap .get (getCode i c) c') (.pair (.num 1) (.num 1)) .snd
instance (priority := 1100) : Ev E v (s.kems.getD n (.inr [])) secret (entryCode 10 c c') (m + 23 + m' + 620) :=
  getD_eq .. ▸ ev_entry ((ev_slot 10 h).as fun _ => id) (h'.as fun _ => sized_le l.out)
instance (priority := 1100) : Ev E v (s.pairs.getD n (.inr [])) secret (entryCode 12 c c') (m + 23 + m' + 620) :=
  getD_eq .. ▸ ev_entry ((ev_slot 12 h).as fun _ => id) (h'.as fun _ => sized_le l.out)
instance (priority := 1100) : Ev E v (s.names.getD n (.inr [])) secret (entryCode 15 c c') (m + 23 + m' + 620) :=
  getD_eq .. ▸ ev_entry ((ev_slot 15 h).as fun _ => id) (h'.as fun _ => sized_le l.out)
end
section
variable [h' : Ev E v n (sized b) c' m']
instance (priority := 1100) : Ev E v (s.pairsOf.getD n none) (maybe seat) (ap .get (getCode 13 c) c') (m + m' + 2 * b + 25) :=
  ev_read 13 (g := fun n => s.pairsOf.getD n none) h' fun _ => id
instance (priority := 1100) : Ev E v (s.caps.zip s.cts)[n]? (maybe (Cost.both (Cost.both seat (sized 520)) (Cost.both seat (sized (2 ^ 14)))))
    (ap .get (getCode 7 c) c') (m + m' + 2 * b + 25) := ev_read 7 (g := fun n : ℕ => (s.caps.zip s.cts)[n]?) h' fun _ => id
instance (priority := 1100) : Ev E v (s.halves.lookup n) (maybe block) (ap .get (getCode 17 c) c') (m + m' + 2 * b + 25) :=
  ev_read 17 (g := fun n => s.halves.lookup n) h' fun _ => id
instance (priority := 1100) : Ev E v (s.disclosed.lookup n) (maybe block) (ap .get (getCode 20 c) c') (m + m' + 2 * b + 25) :=
  ev_read 20 (g := fun n => s.disclosed.lookup n) h' fun _ => id
instance (priority := 1100) : Ev E v (s.shownPairs.lookup n) (maybe block) (ap .get (getCode 24 c) c') (m + m' + 2 * b + 25) :=
  ev_read 24 (g := fun n => s.shownPairs.lookup n) h' fun _ => id
theorem mem_keys {Y : Type} (l : List (ℕ × Y)) (n : ℕ) : ¬ l.lookup n = none ↔ n ∈ l.map (·.1) := by
  simp only [List.lookup_eq_none_iff, List.mem_map, bne_iff_ne, not_forall, not_not, exists_prop]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm
abbrev keyCode (i : ℕ) (c c' : Code) : Code := .ite (.ite (ap .get (getCode i c) c') (.num 0) (.num 1)) (.num 0) (.num 1)
instance (priority := 1200) : Ev E v (n ∈ s.disclosed.map (·.1)) (sized 2) (keyCode 20 c c') (m + m' + 2 * b + 31) :=
  ((inferInstance : Ev E v (¬ s.disclosed.lookup n = none) _ _ _).test (mem_keys ..)).le (by omega)
instance (priority := 1200) : Ev E v (n ∈ s.shownPairs.map (·.1)) (sized 2) (keyCode 24 c c') (m + m' + 2 * b + 31) :=
  ((inferInstance : Ev E v (¬ s.shownPairs.lookup n = none) _ _ _).test (mem_keys ..)).le (by omega)
end
instance (priority := 1100) {x : ℕ × Bytes} [h' : WantCode E v x b c' m'] :
    Ev E v (s.made.lookup x) (maybe hid) (ap .get (getCode 18 c) c') (m + m' + 2 * b + 25) := ev_read 18 (g := fun x => s.made.lookup x) h'.out fun _ => id
instance (priority := 1100) {x : Party G × Bytes} [h' : WantCode E v x b c' m'] :
    Ev E v (s.cts.idxOf? x) (maybe hid) (ap .get (getCode 6 c) c') (m + m' + 2 * b + 25) := ev_read 6 (g := fun x => s.cts.idxOf? x) h'.out fun _ => id
instance (priority := 1100) : Ev E v s.edges asSet (getCode 16 c) (m + 23) := (ev_slot 16 h).as fun _ => id
instance (priority := 1100) : Ev E v s.tagged asSet (getCode 19 c) (m + 23) := (ev_slot 19 h).as fun _ => id
instance (priority := 1100) : Ev E v s.down asSet (getCode 21 c) (m + 23) := (ev_slot 21 h).as fun _ => id
instance (priority := 1100) : Ev E v s.shownKems asSet (getCode 22 c) (m + 23) := (ev_slot 22 h).as fun _ => id
end

/-! ## Writes to tables -/
section
variable {X Y : Type} [Data X] [Inj X] {r : Rep Y} {x : X}
/-- A write at x, where the new function g' is stated apart. -/
theorem ev_write {g g' : X → Y} {y : Y} (h : Ev E v g (table r) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y r c'' m'')
    (e : ∀ z, g' z = if z = x then y else g z) : Ev E v g' (table r) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  (h.op (k := 2 * b) .put (h'.two h'') fun u _ a ⟨_, t, q, a', a''⟩ => by
    subst q; obtain ⟨rfl, l⟩ := a'
    refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 l⟩
    change r _ ((u.put (code x).path t).get _)
    rw [get_put, e]
    by_cases q : z = x
    · subst q; simpa using a''
    · rw [if_neg q, if_neg fun q' => q (Inj.out q')]; exact a z).le (by omega)
abbrev pushCode (c c' c'' : Code) : Code :=
  .comp (ap .put (.comp .fst .fst) (.pair (.comp .snd .fst) (.pair .snd (ap .get (.comp .fst .fst) (.comp .snd .fst))))) (.pair (.pair c c') c'')
/-- The value y is put in front of the list at x. -/
theorem ev_push {g g' : X → List Y} {y : Y} (h : Ev E v g (table (listOf r)) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y r c'' m'')
    (e : ∀ z, g' z = if z = x then y :: g z else g z) : Ev E v g' (table (listOf r)) (pushCode c c' c'') (m + m' + m'' + 4 * b + 30) := by
  refine (((h.two h').two h'').comp (m' := 4 * b + 26) ?_).le (by omega)
  rintro _ ⟨_, t, rfl, ⟨u, k, rfl, a, a'⟩, a''⟩
  have T : Ev E (pair (pair u k) t) g (table (listOf r)) (.comp .fst .fst) 3 := ⟨_, _, rfl, a, le_rfl⟩
  have K : Ev E (pair (pair u k) t) x (sized b) (.comp .snd .fst) 3 := ⟨_, _, rfl, a', le_rfl⟩
  have L := T.op (z := g x) (r'' := listOf r) (k := 2 * b) .get K fun _ _ u u' => ⟨u'.1 ▸ u x, Nat.mul_le_mul_left 2 u'.2⟩
  exact (ev_write (y := y :: g x) T K (((ev_snd a'').two L).as fun _ ⟨_, _, q, a, a'⟩ => q ▸ many.cons a a')
    fun z => (e z).trans (by split_ifs with q; exacts [q ▸ rfl, rfl])).le (by omega)
end

/-! ## The weight -/
theorem weight_le (T : List (Party G)) (a : ℕ) (e : s'.down = s.down) (h : ∀ x, mass s' x ≤ mass s x + if x ∈ T then a else 0) :
    weight s' ≤ weight s + T.length * a := by
  unfold weight; rw [e]
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_le_card fun x q => List.mem_toFinset.2 (Finset.mem_filter.1 q).2).trans
    (List.toFinset_card_le T))) _
theorem ownedBy_add {Y : Type} {l : List Y} {o : List (Option (Party G))} (e : o.length = l.length) (y : Y) (g : Option (Party G)) (x : Party G) :
    ownedBy (l ++ [y]) (o ++ [g]) x = ownedBy l o x ++ if g = some x then [y] else [] := by
  unfold ownedBy; rw [List.zip_append e.symm, List.filterMap_append]; split_ifs with q <;> simp [q]
end MoulinMajority.Adaptive.OnBytes.Code.Relay
