import Graupel.Adaptive.Keygen.Witness.RelayStage
/-! # The coordinator under falls: the states of key generation along its run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held View Reply Message Point follows through honest)
open Graupel.Keygen.Whole.Relay (Path through_node mem_honest)

/-- A static path with no corrupt party, the schedule, the shares, and the set and values of the list of commitments. -/
structure Plan where (ρ : Path) (when : Party → ℕ) (H : Party → Held) (O : Finset Party) (c : Party → Moulin.F)
variable (T N : ℕ)
namespace Plan
variable (p : Plan)
/-- The parties that have fallen after the falls of round ι. -/
def down (ι : ℕ) : Finset Party := {j | j.val < N ∧ 21 ≤ p.when j ∧ p.when j ≤ ι}
def view (ι : ℕ) : View := if 31 ≤ ι then { p.ρ.v30 T N ∅ with commits := p.c } else p.ρ.view T N ∅ ι
def poly (i : Party) : Party → Point := through T N i (p.ρ.f i).dealt (p.ρ.x i)
def point (j : Party) : Point := ∑ i with i.val < T, p.poly T N i j
def dealt (i : Party) : Party → Point :=
  through T N i (p.ρ.f i).dealt fun j => if j ∈ p.down N 23 then (if i.val < T then p.ρ.x i j else 0) else p.ρ.x i j
def added (j : Party) : Point := ∑ i with i.val < T, if i ∈ p.down N 23 then p.poly T N i j - p.ρ.x i j else 0
/-- The state in which party j has come to round n j, before or after the first store. -/
def run (stored : Bool) (n : Party → ℕ) : Run where
  draws := p.ρ.f
  given j := if 24 ≤ n j then p.dealt T N j else p.ρ.x j
  keys := if stored then fun a => if a.1 ∈ p.down N 31 ∨ a.2 ∈ p.down N 31 then 0 else p.ρ.K a else p.ρ.K
  held := p.H
  round := n
  sent j κ := if 23 ≤ κ ∧ κ ≤ n j ∧ κ ≤ 31 then some (p.view T N κ) else none
  extra j := if 25 ≤ n j then p.added T N j else 0
  vow j := if 30 ≤ n j then (p.view T N 30).check (p.H j) else 0
  own j := if 31 ≤ n j then p.O else ∅
  handle := if stored then some 0 else none
/-- The last round that a party reaches, its round before the replies to round ι, and its round after the first k replies. -/
def last (j : Party) : ℕ := if j.val < N then if j ∈ p.down N 31 then max (p.when j) 22 else 32 else 22
def level (ι : ℕ) (j : Party) : ℕ := min ι (p.last N j)
def mid (ι k : ℕ) (j : Party) : ℕ := if j.val < k then p.level N (ι + 1) j else p.level N ι j
variable {T N p} {ι : ℕ} {i j : Party} {n : Party → ℕ} {b : Bool}
theorem mem_down : j ∈ p.down N ι ↔ j.val < N ∧ 21 ≤ p.when j ∧ p.when j ≤ ι := by simp [down]
theorem down_succ (h : 21 ≤ ι + 1) : p.down N ι ∪ due N (ι + 1) p.when = p.down N (ι + 1) := by
  ext j; simp only [mem_union, mem_down, due, mem_filter, mem_univ, true_and]; omega
theorem level_up (low : 22 ≤ ι) (high : ι ≤ 31) (h : j ∈ honest N (p.down N ι)) : p.level N ι j = ι ∧ p.level N (ι + 1) j = ι + 1 := by
  rw [mem_honest, mem_down] at h
  unfold level last
  rw [if_pos h.1]
  split_ifs with m
  · rw [mem_down] at m; omega
  · omega
theorem level_still (low : 22 ≤ ι) (high : ι ≤ 31) (h : j ∉ honest N (p.down N ι)) : p.level N (ι + 1) j = p.level N ι j := by
  rw [mem_honest, mem_down] at h
  unfold level last
  split_ifs with a m
  · rw [mem_down] at m; omega
  · rw [mem_down] at m; omega
  · omega
theorem level_dealt (low : 24 ≤ ι) (h : j.val < N) : 24 ≤ p.level N ι j ↔ j ∉ p.down N 23 := by
  unfold level last
  rw [if_pos h]
  split_ifs with m <;> simp only [mem_down] at m ⊢ <;> omega
theorem mid_zero : p.mid N ι 0 = p.level N ι := funext fun _ => if_neg (Nat.not_lt_zero _)
theorem mid_all : p.mid N ι 128 = p.level N (ι + 1) := funext fun j => if_pos j.2
theorem mid_self : p.mid N ι i i = p.level N ι i := if_neg (lt_irrefl _)
theorem mid_next : p.mid N ι (i + 1) = update (p.mid N ι i) i (p.level N (ι + 1) i) := by
  funext j
  by_cases e : j = i
  · subst e; rw [update_self]; exact if_pos (Nat.lt_succ_self _)
  · have := Fin.val_ne_of_ne e
    rw [update_of_ne e]
    exact if_congr (by omega) rfl rfl
theorem mid_range (low : 22 ≤ ι) (high : ι ≤ 31) (h : j ∈ honest N (p.down N ι)) (k : ℕ) : ι ≤ p.mid N ι k j ∧ p.mid N ι k j ≤ ι + 1 := by
  have := level_up low high h
  unfold mid; split_ifs <;> omega
theorem dealt_eq (h : i.val < T) : p.dealt T N i = p.poly T N i := by simp only [dealt, poly, if_pos h, ite_self]
theorem again (c : Point) (s : Party → Point) : through T N i c (through T N i c s) = through T N i c s := by
  funext x
  refine sum_congr rfl ?_
  rintro (_ | j) m
  exacts [rfl, congrArg _ (through_node (some_mem_insertNone.1 m) c s)]
theorem run_view (h : n i = ι) (low : 22 ≤ ι) (high : ι ≤ 31) : (p.run T N b n).view i = p.view T N ι := by
  show (if 23 ≤ n i ∧ n i ≤ n i ∧ n i ≤ 31 then some (p.view T N (n i)) else none).getD _ = _
  rw [h]
  split_ifs with a
  · rfl
  · obtain rfl : ι = 22 := by omega
    rfl
theorem echo {C : Finset Party} (low : 23 ≤ ι) (high : ι ≤ 31) (h : ∀ j ∈ honest N C, ι ≤ n j) :
    (p.run T N b n).Echo N C ι (p.view T N ι) := fun j m => if_pos ⟨low, h j m, high⟩
/-- Once all uploaders that deal have dealt, the points of a party add up to its point on the sum of all polynomials. -/
theorem points_eq (all : ∀ j : Party, j.val < T → (24 ≤ n j ↔ j ∉ p.down N 23)) (h : 25 ≤ n i) : (p.run T N b n).points T i = p.point T N i := by
  show ∑ j with j.val < T, (if 24 ≤ n j then p.dealt T N j else p.ρ.x j) i + (if 25 ≤ n i then p.added T N i else 0) = _
  rw [if_pos h, added, ← sum_add_distrib]
  refine sum_congr rfl fun j m => ?_
  have lt := (mem_filter.1 m).2
  by_cases a : j ∈ p.down N 23
  · rw [if_neg fun e => (all j lt).1 e a, if_pos a, add_sub_cancel]
  · rw [if_pos ((all j lt).2 a), if_neg a, add_zero, dealt_eq lt]

/-! ## One step -/
theorem run_update (κ : ℕ) : p.run T N b (update n i κ) = { p.run T N b n with
    given := update (p.run T N b n).given i (if 24 ≤ κ then p.dealt T N i else p.ρ.x i), round := update n i κ
    sent := update (p.run T N b n).sent i fun m => if 23 ≤ m ∧ m ≤ κ ∧ m ≤ 31 then some (p.view T N m) else none
    extra := update (p.run T N b n).extra i (if 25 ≤ κ then p.added T N i else 0)
    vow := update (p.run T N b n).vow i (if 30 ≤ κ then (p.view T N 30).check (p.H i) else 0)
    own := update (p.run T N b n).own i (if 31 ≤ κ then p.O else ∅) } := by
  unfold run
  congr 1 <;> funext j <;> by_cases e : j = i <;> simp [e]
variable (T N p) in
/-- The reply x to round ι, with the set O, sets the parts of party i as the plan has them. -/
def Notes (ι : ℕ) (i : Party) (x : Reply) (O : Finset Party) : Prop := ∀ s : Run, s.draws = p.ρ.f → (ι = 23 → s.given i = p.ρ.x i) →
  s.note T N (p.down N ι) i O x = { s with
    given := if ι = 23 then update s.given i (p.dealt T N i) else s.given
    extra := if ι = 24 then update s.extra i (p.added T N i) else s.extra
    own := if ι = 30 then update s.own i p.O else s.own }
theorem stepped {x O} (h : p.Notes T N ι i x O) (e : n i = ι) (low : 22 ≤ ι) (high : ι ≤ 30) :
    (((p.run T N b n).note T N (p.down N ι) i O x).send T N (p.down N ι) 0 i (ι + 1) (p.view T N (ι + 1))).2 =
      p.run T N b (update n i (ι + 1)) := by
  have keep {β : Type} (f : Party → β) (a : β) (h : f i = a) : f = update f i a := by rw [← h, update_eq_self]
  rw [h _ rfl fun c => if_neg (by omega), run_update]
  unfold Run.send
  dsimp only
  congr 1
  · split_ifs with a c c
    · rfl
    · omega
    · exact keep _ _ (if_pos (by omega))
    · exact keep _ _ (if_neg (by omega))
  · refine congrArg _ (funext fun m => ?_)
    by_cases a : m = ι + 1
    · subst a; rw [update_self, if_pos (by omega)]
    · rw [update_of_ne a]; exact if_congr (by omega) rfl rfl
  · split_ifs with a c c
    · rfl
    · omega
    · exact keep _ _ (if_pos (by omega))
    · exact keep _ _ (if_neg (by omega))
  · split_ifs with a c c
    · rw [a, add_zero]; rfl
    · omega
    · exact keep _ _ (if_pos (by omega))
    · exact keep _ _ (if_neg (by omega))
  · split_ifs with a c c
    · rfl
    · omega
    · exact keep _ _ (if_pos (by omega))
    · exact keep _ _ (if_neg (by omega))

/-! ## Messages and boards -/
variable (T N p) in
/-- The message of party j in round ι. -/
structure Said (ι : ℕ) (j : Party) (m : Message) : Prop where
  padded : m.padded = if j.val < N then
    (p.view T N ι).share (p.H j) (if j.val < T then (p.ρ.f j).own else 0) (if j = 0 then 1 else 0) ι else 0
  rows : m.rows = if ι = 24 ∧ j.val < T then (p.ρ.f j).rows (p.view T N ι).table else 0
  shown : m.shown = if ι = 26 ∧ j.val < T then (p.ρ.f j).projected (p.view T N ι).bits else 0
  list : m.list = if ι = 29 ∧ j.val < N then (p.view T N ι).list (p.point T N j) else 0
  points : ι = 24 → j.val < T → j ∉ p.down N 23 → ∀ c ∈ p.down N 23, c ∉ follows T N j → m.points c = p.poly T N j c
  idle : ¬ j.val < T → m.points = 0
theorem said_send {s : Run} {C : Finset Party} (lt : i.val < N) (a : s.draws i = p.ρ.f i) (a' : s.held i = p.H i)
    (l : ι = 29 → s.points T i = p.point T N i) (d : ι = 24 → i.val < T → i ∉ p.down N 23 → C = p.down N 23 ∧ s.given i = p.poly T N i) :
    p.Said T N ι i (s.send T N C 0 i ι (p.view T N ι)).1 := by
  unfold Run.send
  dsimp only
  rw [a, a']
  by_cases h₁ : ι = 24 ∧ i.val < T
  · rw [if_pos h₁]
    refine ⟨(if_pos lt).symm, (if_pos h₁).symm, (if_neg (by omega)).symm, (if_neg (by omega)).symm, fun e u o c m f => ?_,
      fun a => absurd h₁.2 a⟩
    obtain ⟨rfl, z⟩ := d e u o
    exact (if_pos ⟨m, (mem_down.1 m).1, f⟩).trans (congrFun z c)
  rw [if_neg h₁]
  by_cases h₂ : ι = 26 ∧ i.val < T
  · rw [if_pos h₂]
    exact ⟨(if_pos lt).symm, (if_neg h₁).symm, (if_pos h₂).symm, (if_neg (by omega)).symm, by omega, fun _ => rfl⟩
  rw [if_neg h₂]
  by_cases h₃ : ι = 29
  · rw [if_pos h₃, l h₃]
    exact ⟨(if_pos lt).symm, (if_neg h₁).symm, (if_neg h₂).symm, (if_pos ⟨h₃, lt⟩).symm, by omega, fun _ => rfl⟩
  · rw [if_neg h₃]
    exact ⟨(if_pos lt).symm, (if_neg h₁).symm, (if_neg h₂).symm, (if_neg fun e => h₃ e.1).symm, fun e u => absurd ⟨e, u⟩ h₁,
      fun _ => rfl⟩
theorem said_none (room : T ≤ N) (h : ¬ i.val < N) : p.Said T N ι i ⟨0, 0, 0, 0, 0⟩ :=
  ⟨(if_neg h).symm, (if_neg (by omega)).symm, (if_neg (by omega)).symm, (if_neg (by omega)).symm, by omega, fun _ => rfl⟩
variable {D : Tape} {E : Evaluator} {C : Finset Party} {G : Party → Party → Point} {y : Board D E}
variable (T p) in
/-- The board holds what the falls of C showed, where G gives the points between the parties. -/
structure Knows (C : Finset Party) (G : Party → Party → Point) (y : Board D E) : Prop where
  some : ∀ j, (y.seen j).isSome ↔ j ∈ C
  facts : ∀ j x, y.seen j = .some x → D.read x.1.coins = p.ρ.f j ∧ x.1.held = p.H j ∧ x.1.deals = G j ∧
    ∀ i ∉ C, x.1.gets i = if i.val < T then G i j else 0
theorem Knows.dealing (h : p.Knows T C (p.run T N b n).given y) {x} (e : y.seen j = .some x) (lt : j.val < T) :
    dealing T N x.1 j = p.poly T N j := by
  obtain ⟨a, -, c, -⟩ := h.facts j x e
  rw [Control.dealing, a, c]
  show through T N j _ (if 24 ≤ n j then p.dealt T N j else p.ρ.x j) = _
  split_ifs
  exacts [by rw [dealt_eq lt]; exact again .., rfl]
theorem Knows.gathered (h : p.Knows T C (p.run T N b n).given y) (all : ∀ i : Party, i.val < T → i ∉ C → 24 ≤ n i) {x}
    (e : y.seen j = .some x) : y.gathered T N j x.1 = p.point T N j := by
  refine sum_congr rfl fun i m => ?_
  have lt := (mem_filter.1 m).2
  rcases a : y.seen i with _ | z
  · have out : i ∉ C := fun c => by simpa [a] using (h.some i).2 c
    rw [Option.elim_none, (h.facts j x e).2.2.2 i out, if_pos lt]
    exact congrFun ((if_pos (all i lt out)).trans (dealt_eq lt)) j
  · exact congrFun (h.dealing a lt) j
/-- The falls of one round add what they show. -/
theorem Knows.fall {F : Primitives E} {ω : Party → D.Ω} {s : Run} {c : Config (scheme F T N)} (h : p.Knows T C s.given y)
    (coins : D.read ∘ ω = p.ρ.f) (held : ∀ j ∈ due N ι p.when, s.held j = p.H j) :
    p.Knows T (C ∪ due N ι p.when) s.given { y with seen := fun j => shownBy T N F ω s c ι p.when j <|> y.seen j } := by
  have mem (j) : j ∈ due N ι p.when ↔ j.val < N ∧ p.when j = ι := by simp [due]
  refine ⟨fun j => ?_, fun j x e => ?_⟩ <;> dsimp only at * <;> unfold shownBy at *
  · rw [mem_union, mem, ← h.some]
    split_ifs with a <;> simp [a]
  · split_ifs at e with a
    · cases e
      exact ⟨congrFun coins j, held j ((mem j).2 a), rfl, fun _ _ => rfl⟩
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := h.facts j x (by simpa using e)
      exact ⟨a₁, a₂, a₃, fun i out => a₄ i fun m => out (mem_union_left _ m)⟩
end Plan
end Graupel.Adaptive.Keygen.Control
