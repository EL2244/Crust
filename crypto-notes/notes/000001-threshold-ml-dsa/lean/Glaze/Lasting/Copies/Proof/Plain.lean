import Glaze.Lasting.Copies.Proof.Chain

/-! # A plain process that follows a chain of calls -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type}

section
variable (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (H : Hist) (m₀ : Mem) (ρ : Run Mem)

/-- The plain process has made the first calls of the chain. -/
structure Past : Prop where
  task : ρ.task = H.task
  le : ρ.shown.length ≤ H.calls.length
  parts : ρ.parts = (H.calls.take ρ.shown.length).map Prod.fst
  shown : ∀ j < ρ.shown.length, ρ.shown[j]? = some (outAt κ coins H m₀ j) ∧ σ.place H j ≠ .store

/-- The plain process holds the memory of the chain, and has ended just if the chain has. -/
def Now : Prop :=
  (Alive κ coins σ H m₀ ρ.shown.length → ρ.mem = some (memAt κ coins H m₀ ρ.shown.length)) ∧
    (¬ Alive κ coins σ H m₀ ρ.shown.length → ρ.mem = none)

/-- No call that reads nothing of the log waits at the plain process. -/
def Eager : Prop :=
  ρ.shown.length < H.calls.length → Alive κ coins σ H m₀ ρ.shown.length → σ.place H ρ.shown.length ≠ .free

end

variable {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {H : Hist} {m₀ : Mem} {ρ : Run Mem}

theorem Past.push (P : Past σ κ coins H m₀ ρ) {H' : Hist} (b : H.Below H') : Past σ κ coins H' m₀ ρ :=
  ⟨P.task.trans b.2.1, P.le.trans b.length_le, by rw [b.take P.le, ← P.parts], fun j hj => by
    rw [b.outAt m₀ (hj.trans_le P.le), b.place σ (hj.trans_le P.le)]; exact P.shown j hj⟩

theorem Now.push (N : Now σ κ coins H m₀ ρ) (P : Past σ κ coins H m₀ ρ) {H' : Hist} (b : H.Below H') : Now σ κ coins H' m₀ ρ := by
  unfold Now
  rw [b.alive m₀ P.le, b.memAt m₀ P.le]
  exact N

theorem Past.ended (P : Past σ κ coins H m₀ ρ) : Past σ κ coins H m₀ { ρ with mem := none } := ⟨P.task, P.le, P.parts, P.shown⟩

theorem Past.act (P : Past σ κ coins H m₀ ρ) {y : ℕ × Hist} (hy : H.calls[ρ.shown.length]? = some y) :
    ρ.parts ++ [y.1] = (H.calls.take (ρ.shown.length + 1)).map Prod.fst ∧
      σ.act ρ.task (ρ.parts ++ [y.1]) = σ.place H ρ.shown.length ∧ ρ.parts.length = ρ.shown.length := by
  have e : ρ.parts ++ [y.1] = (H.calls.take (ρ.shown.length + 1)).map Prod.fst := by
    rw [List.take_add_one, hy, List.map_append, ← P.parts]; rfl
  refine ⟨e, by rw [e, P.task]; rfl, ?_⟩
  have := P.le
  rw [P.parts]
  simp [this]

theorem Plain.runs_self {π : Plain Mem File} {c : ℕ} (hr : π.runs c = some ρ) :
    { π with runs := Function.update π.runs c (some ρ) } = π := by rw [← hr, Function.update_eq_self]

/-- One call that passes. -/
theorem step_run {π : Plain Mem File} (hr : π.runs H.count = some ρ) (P : Past σ κ coins H m₀ ρ) (N : Now σ κ coins H m₀ ρ)
    (al : Alive κ coins σ H m₀ ρ.shown.length) {y : ℕ × Hist} (hy : H.calls[ρ.shown.length]? = some y)
    (k : σ.place H ρ.shown.length ≠ .store)
    (hd : σ.place H ρ.shown.length ≠ .free → Disjoint (H.task.pool.elim ∅ Prod.snd) π.marks) :
    ∃ ρ', π.move σ κ coins (.step y) = { π with
        marks := if σ.place H ρ.shown.length = .digits then π.marks ∪ (outAt κ coins H m₀ ρ.shown.length).failed else π.marks
        runs := Function.update π.runs H.count (some ρ') } ∧
      Past σ κ coins H m₀ ρ' ∧ Now σ κ coins H m₀ ρ' ∧ ρ'.shown.length = ρ.shown.length + 1 := by
  obtain ⟨e1, e2, e3⟩ := P.act hy
  have hc := Hist.count_of_get hy
  have hm := N.1 al
  have hl : ρ.shown.length < H.calls.length := (List.getElem?_eq_some_iff.1 hy).1
  have ht := P.task
  obtain ⟨t, parts, shown, mem⟩ := ρ
  obtain ⟨x, h⟩ := y
  simp only at e1 e2 e3 hc hm ht hd k al hy hl ⊢
  subst hm ht
  refine ⟨⟨H.task, parts ++ [x], shown ++ [outAt κ coins H m₀ shown.length],
    if (outAt κ coins H m₀ shown.length).goesOn then some (memAt κ coins H m₀ (shown.length + 1)) else none⟩, ?_, ?_, ?_, by simp⟩
  · have := call_eq (κ := κ) (coins := coins) (m₀ := m₀) hy
    simp only at this
    simp only [Plain.move, hc, hr, e2, e3, this, k, if_false]
    rw [if_neg fun h => h.2 (hd h.1)]
  · refine ⟨rfl, by simpa using hl, by simpa using e1, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · simpa [List.getElem?_append_left hj] using P.shown j hj
    · exact ⟨by simp, k⟩
  · simp only [Now, List.length_append, List.length_singleton]
    exact ⟨fun a => if_pos (a _ (Nat.lt_succ_self _)).1, fun a => if_neg fun g => a (al.succ g k)⟩

theorem step_dead {π : Plain Mem File} {y : ℕ × Hist} (hr : π.runs y.2.count = some ρ) (hm : ρ.mem = none) :
    π.move σ κ coins (.step y) = π := by
  obtain ⟨t, parts, shown, mem⟩ := ρ
  obtain ⟨x, h⟩ := y
  simp only at hm hr
  subst hm
  simp only [Plain.move, hr]

theorem drop_cons {α : Type} {l ys : List α} {y : α} {i : ℕ} (e : l.drop i = y :: ys) : l[i]? = some y ∧ l.drop (i + 1) = ys := by
  constructor
  · rw [← List.head?_drop, e]; rfl
  · rw [← List.tail_drop, e]; rfl

theorem frees_dead {π : Plain Mem File} (hr : π.runs H.count = some ρ) (hm : ρ.mem = none) :
    ∀ ys i, H.calls.drop i = ys → (frees σ H ys i).foldl (Plain.move σ κ coins) π = π
  | [], _, _ => rfl
  | y :: ys, i, e => by
    unfold frees
    split_ifs
    · rw [List.foldl_cons, step_dead (by rw [Hist.count_of_get (drop_cons e).1, hr]) hm]
      exact frees_dead hr hm ys (i + 1) (drop_cons e).2
    · rfl

/-- The calls that read nothing of the log. -/
theorem frees_run : ∀ (ys : List (ℕ × Hist)) (π : Plain Mem File) (ρ : Run Mem), H.calls.drop ρ.shown.length = ys →
    π.runs H.count = some ρ → Past σ κ coins H m₀ ρ → Now σ κ coins H m₀ ρ →
    ∃ ρ', (frees σ H ys ρ.shown.length).foldl (Plain.move σ κ coins) π = { π with runs := Function.update π.runs H.count (some ρ') } ∧
      Past σ κ coins H m₀ ρ' ∧ Now σ κ coins H m₀ ρ' ∧ Eager σ κ coins H m₀ ρ' ∧ ρ.shown.length ≤ ρ'.shown.length ∧
      ∀ j, ρ.shown.length ≤ j → j < ρ'.shown.length → σ.place H j = .free
  | [], π, ρ, e, hr, P, N =>
    ⟨ρ, (Plain.runs_self hr).symm, P, N, fun h => absurd (List.drop_eq_nil_iff.1 e) (not_le.2 h), le_rfl, by omega⟩
  | y :: ys, π, ρ, e, hr, P, N => by
    by_cases al : Alive κ coins σ H m₀ ρ.shown.length
    · unfold frees
      split_ifs with k
      · obtain ⟨ρ₁, e₁, P₁, N₁, l₁⟩ := step_run hr P N al (drop_cons e).1 (by simp [k]) (by simp [k])
        obtain ⟨ρ₂, e₂, P₂, N₂, E₂, l₂, f₂⟩ := frees_run ys (π.move σ κ coins (.step y)) ρ₁ (l₁ ▸ (drop_cons e).2)
          (by simp [e₁]) P₁ N₁
        refine ⟨ρ₂, ?_, P₂, N₂, E₂, by omega, fun j h1 h2 => ?_⟩
        · rw [List.foldl_cons, ← l₁, e₂, e₁]
          simp [k]
        · rcases h1.eq_or_lt with rfl | h1
          · exact k
          · exact f₂ j (by omega) h2
      · exact ⟨ρ, (Plain.runs_self hr).symm, P, N, fun _ _ => k, le_rfl, by omega⟩
    · exact ⟨ρ, (frees_dead hr (N.2 al) _ _ e).trans (Plain.runs_self hr).symm, P, N, fun _ a => absurd a al, le_rfl, by omega⟩

/-- A call at its moment, and the calls after it that read nothing of the log. -/
theorem moment_run {π : Plain Mem File} (hr : π.runs H.count = some ρ) (P : Past σ κ coins H m₀ ρ) (N : Now σ κ coins H m₀ ρ)
    (al : Alive κ coins σ H m₀ ρ.shown.length) {y : ℕ × Hist} {ys : List (ℕ × Hist)} (e : H.calls.drop ρ.shown.length = y :: ys)
    (k : σ.place H ρ.shown.length ≠ .store) (hd : Disjoint (H.task.pool.elim ∅ Prod.snd) π.marks) :
    ∃ ρ', (Ask.step y :: frees σ H ys (ρ.shown.length + 1)).foldl (Plain.move σ κ coins) π = { π with
        marks := if σ.place H ρ.shown.length = .digits then π.marks ∪ (outAt κ coins H m₀ ρ.shown.length).failed else π.marks
        runs := Function.update π.runs H.count (some ρ') } ∧
      Past σ κ coins H m₀ ρ' ∧ Now σ κ coins H m₀ ρ' ∧ Eager σ κ coins H m₀ ρ' ∧ ρ.shown.length < ρ'.shown.length ∧
      ∀ j, ρ.shown.length < j → j < ρ'.shown.length → σ.place H j = .free := by
  obtain ⟨ρ₁, e₁, P₁, N₁, l₁⟩ := step_run hr P N al (drop_cons e).1 k fun _ => hd
  obtain ⟨ρ₂, e₂, P₂, N₂, E₂, l₂, f₂⟩ := frees_run ys (π.move σ κ coins (.step y)) ρ₁ (l₁ ▸ (drop_cons e).2) (by simp [e₁]) P₁ N₁
  refine ⟨ρ₂, ?_, P₂, N₂, E₂, by omega, fun j h1 h2 => f₂ j (by omega) h2⟩
  rw [List.foldl_cons, ← l₁, e₂, e₁]
  simp

/-- The last step of a set-up. -/
theorem store_run {π : Plain Mem File} (hr : π.runs H.count = some ρ) (P : Past σ κ coins H m₀ ρ) (N : Now σ κ coins H m₀ ρ)
    (al : Alive κ coins σ H m₀ ρ.shown.length) {y : ℕ × Hist} {ys : List (ℕ × Hist)} (e : H.calls.drop ρ.shown.length = y :: ys)
    (k : σ.place H ρ.shown.length = .store) (hs : π.store = none) :
    (Ask.step y :: frees σ H ys (ρ.shown.length + 1)).foldl (Plain.move σ κ coins) π = { π with
      store := some (H.count, κ.file (memAt κ coins H m₀ ρ.shown.length))
      marks := ∅
      runs := Function.update π.runs H.count (some { ρ with mem := none }) } := by
  obtain ⟨hy, e'⟩ := drop_cons e
  obtain ⟨-, e2, -⟩ := P.act hy
  have hc := Hist.count_of_get hy
  have hm := N.1 al
  rw [List.foldl_cons]
  have : π.move σ κ coins (.step y) = { π with
      store := some (H.count, κ.file (memAt κ coins H m₀ ρ.shown.length))
      marks := ∅
      runs := Function.update π.runs H.count (some { ρ with mem := none }) } := by
    obtain ⟨t, parts, shown, mem⟩ := ρ
    obtain ⟨x, h⟩ := y
    simp only at e2 hc hm k ⊢
    subst hm
    simp [Plain.move, hc, hr, e2, k, hs]
  rw [this]
  exact frees_dead (ρ := { ρ with mem := none }) (by simp) rfl _ _ e'

end Glaze.Lasting.Copies
