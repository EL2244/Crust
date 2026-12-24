import Glaze.Lasting.Copies.Statement

/-! # Values of entries, calls, and the memory that a chain of calls gives -/

namespace Glaze.Lasting.Copies

/-- No test is left out. -/
abbrev rules : Test → Bool := fun _ => false

/-- The value after a take. -/
abbrev Hist.push (h : Hist) (x : List ℕ) : Hist := { h with requests := x :: h.requests }

theorem Hist.calls_push (h : Hist) (x : List ℕ) :
    (h.push x).calls = h.calls ++ x.map fun part => (part, h.push x) := rfl

theorem Hist.Below.refl (h : Hist) : h.Below h := ⟨rfl, rfl, rfl, List.suffix_refl _⟩

theorem Hist.Below.trans {a b c : Hist} (h : a.Below b) (h' : b.Below c) : a.Below c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem Hist.below_push (h : Hist) (x : List ℕ) : h.Below (h.push x) := ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩

theorem Hist.not_push_below (h : Hist) (x : List ℕ) : ¬ (h.push x).Below h := fun hb => by
  have := hb.2.2.2.length_le
  simp at this

theorem Hist.Below.total {a b c : Hist} (h : a.Below c) (h' : b.Below c) : a.Below b ∨ b.Below a := by
  rcases List.suffix_or_suffix_of_suffix h.2.2.2 h'.2.2.2 with e | e
  · exact .inl ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h.2.2.1.trans h'.2.2.1.symm, e⟩
  · exact .inr ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm, h'.2.2.1.trans h.2.2.1.symm, e⟩

theorem callsOf_prefix (c : ℕ) (t : Task) (r : ℕ) (l xs : List (List ℕ)) : callsOf c t r xs <+: callsOf c t r (l ++ xs) := by
  induction l with
  | nil => exact List.prefix_refl _
  | cons x l ih => exact ih.trans (List.prefix_append _ _)

theorem Hist.Below.calls {a b : Hist} (h : a.Below b) : a.calls <+: b.calls := by
  obtain ⟨h1, h2, h3, l, hl⟩ := h
  unfold Hist.calls
  rw [← h1, ← h2, ← h3, ← hl]
  exact callsOf_prefix _ _ _ _ _

theorem Hist.Below.length_le {a b : Hist} (h : a.Below b) : a.calls.length ≤ b.calls.length := h.calls.length_le

theorem Hist.Below.get {a b : Hist} (h : a.Below b) {i : ℕ} (hi : i < a.calls.length) : b.calls[i]? = a.calls[i]? := by
  obtain ⟨l, hl⟩ := h.calls
  rw [← hl, List.getElem?_append_left hi]

theorem Hist.Below.take {a b : Hist} (h : a.Below b) {i : ℕ} (hi : i ≤ a.calls.length) :
    b.calls.take i = a.calls.take i := by
  obtain ⟨l, hl⟩ := h.calls
  rw [← hl, List.take_append_of_le_length hi]

theorem Hist.Below.place {a b : Hist} (h : a.Below b) (σ : Shape) {i : ℕ} (hi : i < a.calls.length) :
    σ.place b i = σ.place a i := by
  unfold Shape.place
  rw [h.take hi, h.2.1]

theorem callsOf_count (c : ℕ) (t : Task) (r : ℕ) (xs : List (List ℕ)) : ∀ y ∈ callsOf c t r xs, y.2.count = c := by
  induction xs with
  | nil => simp [callsOf]
  | cons x xs ih =>
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ih y hy
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      rfl

theorem Hist.count_of_get {h : Hist} {i : ℕ} {y : ℕ × Hist} (e : h.calls[i]? = some y) : y.2.count = h.count :=
  callsOf_count _ _ _ _ y (List.mem_of_getElem? e)

theorem Hist.calls_pos (h : Hist) : 0 < h.calls.length :=
  lt_of_lt_of_le (by simp [callsOf]) (callsOf_prefix h.count h.task h.bytes h.requests []).length_le |>.trans_le (by simp [Hist.calls])

theorem Hist.Below.eq_of_length {a b : Hist} (h : a.Below b) (hl : b.requests.length ≤ a.requests.length) : a = b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases a; cases b
  simp only at h1 h2 h3 h4 hl
  subst h1 h2 h3
  rw [h4.eq_of_length (le_antisymm h4.length_le hl)]

theorem Shape.place_zero (σ : Shape) (h : Hist) : σ.place h 0 = if h.task.pool.isSome then .other else .free := by
  have := h.calls_pos
  have e : ((h.calls.take (0 + 1)).map Prod.fst).length ≤ 1 := by simp
  unfold Shape.place Shape.act
  simp only [e, true_or, if_true]

theorem Shape.place_pool {σ : Shape} {h : Hist} {i : ℕ} (hp : h.task.pool.isSome) : σ.place h i ≠ .store := by
  unfold Shape.place Shape.act
  rw [if_pos hp]
  split_ifs with h1
  · simp
  · exact fun e => h1 (.inr e)

theorem Shape.place_setup {σ : Shape} {h : Hist} {i : ℕ} (hp : h.task.pool = none) :
    σ.place h i ≠ .digits ∧ (σ.place h i = .free → i < h.calls.length → i = 0) := by
  unfold Shape.place Shape.act
  simp only [hp, Option.isSome_none, Bool.false_eq_true, if_false]
  split_ifs with h1 h2
  · refine ⟨by simp, fun _ hi => ?_⟩
    simp only [List.length_map, List.length_take] at h1
    omega
  · simp
  · simp

section
variable {Mem File Coins : Type} (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins)

/-- The memory after `i` calls of a chain. -/
def memAt (h : Hist) (m₀ : Mem) : ℕ → Mem
  | 0 => m₀
  | i + 1 => ((κ.local coins).answer ⟨h, i, .ended, memAt h m₀ i⟩).2

/-- What the call at place `i` of a chain shows. -/
def outAt (h : Hist) (m₀ : Mem) (i : ℕ) : Shown := ((κ.local coins).answer ⟨h, i, .ended, memAt κ coins h m₀ i⟩).1

variable {κ coins}

theorem answer_eq {p : Proc Mem} {m₀ : Mem} (e : p.mem = memAt κ coins p.h m₀ p.place) :
    (κ.local coins).answer p = (outAt κ coins p.h m₀ p.place, memAt κ coins p.h m₀ (p.place + 1)) := by
  simp only [outAt, memAt, Code.local, e]

theorem Hist.Below.memAt {a b : Hist} (h : a.Below b) (m₀ : Mem) {i : ℕ} (hi : i ≤ a.calls.length) :
    memAt κ coins b m₀ i = memAt κ coins a m₀ i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Copies.memAt, Code.local, ih (by omega), h.get hi]

theorem Hist.Below.outAt {a b : Hist} (h : a.Below b) (m₀ : Mem) {i : ℕ} (hi : i < a.calls.length) :
    outAt κ coins b m₀ i = outAt κ coins a m₀ i := by
  simp only [Copies.outAt, Code.local, h.memAt m₀ hi.le, h.get hi]

theorem call_eq {h : Hist} {m₀ : Mem} {i : ℕ} {y : ℕ × Hist} (e : h.calls[i]? = some y) :
    κ.call (memAt κ coins h m₀ i) y.1 (coins y.2 i) = (outAt κ coins h m₀ i, memAt κ coins h m₀ (i + 1)) := by
  simp only [outAt, memAt, Code.local, e, Option.elim]

variable (κ coins)

/-- All calls before place `i` went on, and none was the last step of a set-up. -/
def Alive (σ : Shape) (h : Hist) (m₀ : Mem) (i : ℕ) : Prop :=
  ∀ j < i, (outAt κ coins h m₀ j).goesOn = true ∧ σ.place h j ≠ .store

variable {κ coins}

theorem Hist.Below.alive {σ : Shape} {a b : Hist} (h : a.Below b) (m₀ : Mem) {i : ℕ} (hi : i ≤ a.calls.length) :
    Alive κ coins σ b m₀ i ↔ Alive κ coins σ a m₀ i :=
  forall₂_congr fun j hj => by rw [h.outAt m₀ (by omega), h.place σ (by omega)]

theorem Alive.zero {σ : Shape} {h : Hist} {m₀ : Mem} : Alive κ coins σ h m₀ 0 := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem Alive.succ {σ : Shape} {h : Hist} {m₀ : Mem} {i : ℕ} (a : Alive κ coins σ h m₀ i)
    (g : (outAt κ coins h m₀ i).goesOn = true) (k : σ.place h i ≠ .store) : Alive κ coins σ h m₀ (i + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact a j hj
  · exact ⟨g, k⟩

theorem Alive.mono {σ : Shape} {h : Hist} {m₀ : Mem} {i j : ℕ} (a : Alive κ coins σ h m₀ i) (hj : j ≤ i) :
    Alive κ coins σ h m₀ j := fun k hk => a k (by omega)

end

end Glaze.Lasting.Copies
