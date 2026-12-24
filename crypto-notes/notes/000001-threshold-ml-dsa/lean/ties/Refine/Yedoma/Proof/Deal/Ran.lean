import Refine.Yedoma.Proof.Deal.Filed
import Refine.Yedoma.Proof.Lines.Codes
/-! # Runs of entries, and the words that list them -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma
open yedoma.deal (Late)
variable {D D' D'' : Dealing} {long : Bool} {late : Late}

/-- The entries of one run. -/
def Dealing.size (D : Dealing) : ℕ := D.code.words * D.code.lines
/-- Entry number k of a run with this turn and count. -/
def Dealing.Made (D : Dealing) (long : Bool) (late : Late) (turn count k : ℕ) (x : Entry) : Prop :=
  let dealers := inTurn D.preparers turn D.code.dealers
  x.count = count ∧ x.long = long ∧ (x.late ↔ late = .All ∨ late = .First ∧ k / D.code.lines = D.code.leadersOf) ∧
    (x.source = none ↔ late = .All) ∧ match D.dealerOf dealers (k / D.code.lines) (k % D.code.lines) with
      | some j => ∃ b a, x.owner = .dealer j b a
      | none => x.owner = .outside (setOf (dealers.take (min k D.code.leadersOf)))
/-- D' is D with the entries of these runs, which had these turns. -/
structure Ran (D D' : Dealing) (long : Bool) (late : Late) (runs : List (List ℕ × ℕ)) (turns : List ℕ) : Prop where
  same : D'.code = D.code ∧ D'.preparers = D.preparers ∧ D.entries <+: D'.entries
  length : D'.entries.length = D.entries.length + D.size * runs.length ∧ turns.length = runs.length
  load : D'.load = D.load + D.size * (runs.map (·.2)).sum
  made : ∀ r < runs.length, runs[r]!.1 = List.range' (D.entries.length + D.size * r) D.size ∧
    ∀ m < D.size, D.Made long late turns[r]! runs[r]!.2 m D'.entries[D.entries.length + D.size * r + m]!

theorem known_facts {k : Code} (h : k.Known) : 0 < k.lines ∧ k.lines ≤ 25 ∧ 2 ≤ k.words ∧ k.words ≤ 4 ∧ (k.lines = 1 ∨ k.words ≤ 3) := by
  have := h.cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
theorem prefix_get {α : Type} [Inhabited α] {l m : List α} (h : l <+: m) {i} (hi : i < l.length) : m[i]! = l[i]! := by
  obtain ⟨t, rfl⟩ := h; exact get_left hi
theorem Ran.nil (h : D'.code = D.code ∧ D'.preparers = D.preparers ∧ D'.entries = D.entries) : Ran D D' long late [] [] :=
  ⟨⟨h.1, h.2.1, h.2.2 ▸ List.prefix_rfl⟩, by simp [h], by simp [Dealing.load, h], nofun⟩
theorem Ran.append {a b s t} (x : Ran D D' long late a s) (y : Ran D' D'' long late b t) : Ran D D'' long late (a ++ b) (s ++ t) := by
  have e : D'.size = D.size := by simp [Dealing.size, x.same.1]
  obtain ⟨l1, l2⟩ := x.length
  obtain ⟨l3, l4⟩ := y.length
  refine ⟨⟨y.same.1.trans x.same.1, y.same.2.1.trans x.same.2.1, x.same.2.2.trans y.same.2.2⟩,
    ⟨by rw [l3, l1, e, List.length_append]; ring, by simp [l2, l4]⟩, by rw [y.load, x.load, e]; simp; ring, fun r hr => ?_⟩
  by_cases c : r < a.length
  · rw [get_left c, get_left (l2 ▸ c)]
    refine ⟨(x.made r c).1, fun m hm => ?_⟩
    rw [prefix_get y.same.2.2 (by rw [l1]; nlinarith)]
    exact (x.made r c).2 m hm
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    have := y.made r (by simpa using hr)
    rw [l1, e, Nat.add_assoc, ← Nat.mul_add] at this
    have e1 : (a ++ b)[a.length + r]! = b[r]! := by simp [List.getElem?_append_right]
    have e2 : (s ++ t)[a.length + r]! = t[r]! := by simp [List.getElem?_append_right, ← l2]
    rw [e1, e2]
    refine ⟨this.1, fun m hm => ?_⟩
    simpa only [Dealing.Made, Dealing.dealerOf, x.same.1, x.same.2.1] using this.2 m hm
theorem Ran.extends {a s} (x : Ran D D' long late a s) : Extends D D' :=
  ⟨x.same.1, x.same.2.1, x.same.2.2.length_le, fun i hi => by rw [prefix_get x.same.2.2 hi]⟩

theorem sum_turns (f : ℕ → ℕ) (R e : ℕ) : ((List.range (e * R)).map fun k => f (k % R)).sum = e * ((List.range R).map f).sum := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih, List.map_map, Nat.succ_mul]
    congr 2
    exact List.map_congr_left fun k hk => by simp [Nat.mod_eq_of_lt (List.mem_range.1 hk)]

/-- The words that list some runs. -/
def wordsOf (k : Code) (runs : List (List ℕ × ℕ)) : List (List Lanes) := (List.range k.words).map fun w =>
  (List.range (k.lines * runs.length)).map fun i => (runs[i % runs.length]!.1[w * k.lines + i / runs.length]!, 0, runs[i % runs.length]!.2)

variable {runs : List (List ℕ × ℕ)} {turns : List ℕ}
theorem Ran.word (x : Ran D D' long late runs turns) {w : ℕ} (hw : w < D.code.words) : (wordsOf D.code runs)[w]! =
    (List.range (D.code.lines * runs.length)).map fun i =>
      (D.entries.length + D.size * (i % runs.length) + (w * D.code.lines + i / runs.length), 0, runs[i % runs.length]!.2) := by
  simp only [wordsOf, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw, Option.map_some, Option.getD_some]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have R : 0 < runs.length := Nat.pos_of_ne_zero fun c => by simp [c] at hi
  have := (x.made _ (Nat.mod_lt i R)).1
  have d : i / runs.length < D.code.lines := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  simp only [List.getElem!_eq_getElem?_getD] at this
  rw [this, List.getElem?_range' (by unfold Dealing.size; nlinarith)]
  simp
/-- Each run of lanes of word w is a whole new entry. -/
theorem Ran.whole (x : Ran D D' long late runs turns) {w : ℕ} (hw : w < D.code.words) {y} (hy : y ∈ (wordsOf D.code runs)[w]!) :
    D.entries.length ≤ y.1 ∧ y.1 < D'.entries.length ∧ y.2.1 = 0 ∧ ∃ t m, m / D.code.lines = w ∧ D.Made long late t y.2.2 m D'.entries[y.1]! := by
  rw [x.word hw] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi := List.mem_range.1 hi
  have R : 0 < runs.length := Nat.pos_of_ne_zero fun c => by simp [c] at hi
  have d : i / runs.length < D.code.lines := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have m : w * D.code.lines + i / runs.length < D.size := by unfold Dealing.size; nlinarith
  have := Nat.mod_lt i R
  refine ⟨by simp [Nat.add_assoc], by rw [x.length.1]; nlinarith, rfl, _, _, ?_, (x.made _ this).2 _ m⟩
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt d), Nat.div_eq_of_lt d]; rfl

theorem Ran.covers (x : Ran D D' long late runs turns) (k : D.code.Known) (s : D'.entries.length < lanes ∧ D'.load < lanes) spans :
    Covers D' ⟨long, (runs.map (·.2)).sum, D.code.lines, spans, wordsOf D.code runs⟩ := by
  have f := known_facts k
  have big : D.code.lines ≤ D.size := by unfold Dealing.size; nlinarith
  refine ⟨by rw [x.same.1], by simp [wordsOf, x.same.1], ?_, fun v hv => ?_⟩
  · have := x.load
    show (runs.map (·.2)).sum * D.code.lines < _
    nlinarith
  · obtain ⟨w, hw, rfl⟩ := mem_get hv
    have hw : w < D.code.words := by simpa [wordsOf] using hw
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rw [x.word hw]; have := x.length.1; simp; nlinarith
    · rw [x.word hw, List.map_map]
      refine (sum_turns (runs[·]!.2) _ _).trans ?_
      rw [Nat.mul_comm]
      congr 2
      exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
    · obtain ⟨-, a, b, t, m, -, c, d, -⟩ := x.whole hw hy
      exact ⟨a, d, by omega⟩

theorem Ran.all (x : Ran D D' long late runs turns) (k : D.code.Known) {i} (hi : i < D'.entries.length) (h : D.entries.length ≤ i) :
    ∃ w < D.code.words, ∃ y ∈ (wordsOf D.code runs)[w]!, y.1 = i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  have f := known_facts k
  have N : 0 < D.size := by unfold Dealing.size; nlinarith
  have r : i / D.size < runs.length := Nat.div_lt_of_lt_mul (by have := x.length.1; omega)
  have m := Nat.mod_lt i N
  have w : i % D.size / D.code.lines < D.code.words := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have l := Nat.mod_lt (i % D.size) f.1
  refine ⟨_, w, _, by rw [x.word w]; exact List.mem_map.2 ⟨i % D.size % D.code.lines * runs.length + i / D.size,
    List.mem_range.2 (by nlinarith), rfl⟩, ?_⟩
  rw [Nat.mul_comm _ runs.length, Nat.mul_add_mod, Nat.mod_eq_of_lt r, Nat.mul_add_div (Nat.zero_lt_of_lt r), Nat.div_eq_of_lt r]
  have := Nat.div_add_mod i D.size
  have := Nat.div_add_mod' (i % D.size) D.code.lines
  simp only; omega

/-- Under leaders, with one run for each pool. -/
theorem Ran.led (x : Ran D D' long late runs turns) {f} (hf : D.code = .leaders f) {w} (hw : w ≤ f) :
    (wordsOf D.code runs)[w]!.length = runs.length ∧ ∀ k < runs.length, let e := D'.entries[((wordsOf D.code runs)[w]!)[k]!.1]!
      let leaders := inTurn D.preparers turns[k]! f
      e.count = runs[k]!.2 ∧ if w < f then ∃ b a, e.owner = .dealer leaders[w]! b a else e.owner = .outside (setOf leaders) := by
  have w1 : w < D.code.words := by rw [hf]; show _ < f + 1; omega
  have one : D.code.lines = 1 := by rw [hf]; rfl
  rw [x.word w1, one]
  refine ⟨by simp, fun k hk => ?_⟩
  have := (x.made k hk).2 w (by unfold Dealing.size; rw [one]; omega)
  simp only [Dealing.Made, Dealing.dealerOf, hf, Code.lines, Code.dealers, Code.leadersOf, Nat.div_one] at this
  have e : ((List.range (1 * runs.length)).map fun i =>
      ((D.entries.length + D.size * (i % runs.length) + (w * 1 + i / runs.length), 0, runs[i % runs.length]!.2) : Lanes))[k]!.1 =
      D.entries.length + D.size * k + w := by simp [hk, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
  simp only [e]
  refine ⟨this.1, ?_⟩
  have o := this.2.2.2.2
  split
  · next c =>
    have c' : w < (inTurn D.preparers turns[k]! f).length := by rwa [inTurn_length]
    rw [List.getElem?_eq_getElem c'] at o
    rwa [getElem!_pos _ w c']
  · next c =>
    obtain rfl : w = f := by omega
    rw [List.getElem?_eq_none (by rw [inTurn_length]), List.take_of_length_le (by simp [inTurn_length])] at o
    exact o
end Refine.Yedoma.Deal
