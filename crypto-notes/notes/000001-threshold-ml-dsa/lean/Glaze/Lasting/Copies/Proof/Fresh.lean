import Glaze.Lasting.Copies.Statement

/-! # The plain game reads each cell of coins once at most -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type} {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins}

/-- The process of count `c` has ended or has passed step `i`. -/
def Beyond (π : Plain Mem File) (c i : ℕ) : Prop := ∃ ρ, π.runs c = some ρ ∧ (ρ.mem = none ∨ i < ρ.parts.length)

theorem Beyond.endAll {runs : ℕ → Option (Run Mem)} {c i : ℕ} {ρ : Run Mem} (b : Bool) (e : runs c = some ρ)
    (h : ρ.mem = none ∨ i < ρ.parts.length) : ∃ ρ, endAll b runs c = some ρ ∧ (ρ.mem = none ∨ i < ρ.parts.length) := by
  unfold Copies.endAll
  rw [e]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split_ifs
  · exact .inl rfl
  · exact h

theorem step_runs (π : Plain Mem File) (x : ℕ) (h : Hist) {ρ : Run Mem} {m : Mem} (e : π.runs h.count = some ρ) (hm : ρ.mem = some m) :
    ∃ ρ', (π.move σ κ coins (.step (x, h))).runs = Function.update π.runs h.count (some ρ') ∧
      (ρ'.mem = none ∨ ρ.parts.length < ρ'.parts.length) := by
  obtain ⟨t, parts, shown, mem⟩ := ρ
  obtain rfl : mem = some m := hm
  simp only [Plain.move, e]
  split_ifs
  all_goals first | exact ⟨_, rfl, .inl rfl⟩ | exact ⟨_, rfl, .inr (by simp)⟩

theorem Beyond.move {π : Plain Mem File} {c i : ℕ} (h : Beyond π c i) (a : Ask) : Beyond (π.move σ κ coins a) c i := by
  obtain ⟨ρ, e, h⟩ := h
  cases a with
  | drop => exact Beyond.endAll true e h
  | start c' t =>
    simp only [Plain.move]
    by_cases hs : (π.runs c').isSome = true
    · rw [if_pos hs]; exact ⟨ρ, e, h⟩
    · have ne : c ≠ c' := fun h => hs (by simp [← h, e])
      rw [if_neg hs]
      split
      · split_ifs
        · exact ⟨ρ, by simp [ne, e], h⟩
        · exact ⟨ρ, e, h⟩
      · split_ifs
        · simpa [Beyond, ne] using Beyond.endAll false e h
        · exact ⟨ρ, e, h⟩
      · exact ⟨ρ, e, h⟩
  | step y =>
    obtain ⟨x, h'⟩ := y
    cases e' : π.runs h'.count with
    | none => exact ⟨ρ, by simp [Plain.move, e', e], h⟩
    | some ρ' =>
      cases hm : ρ'.mem with
      | none =>
        obtain ⟨t, parts, shown, mem⟩ := ρ'
        obtain rfl : mem = none := hm
        exact ⟨ρ, by simp [Plain.move, e', e], h⟩
      | some m =>
        obtain ⟨ρ'', er, h''⟩ := step_runs (σ := σ) (κ := κ) (coins := coins) π x h' e' hm
        by_cases hc : c = h'.count
        · subst hc
          obtain rfl : ρ = ρ' := by simpa [e] using e'
          refine ⟨ρ'', by simp [er], h''.imp_right fun l => ?_⟩
          rcases h with h | h
          · simp [h] at hm
          · omega
        · exact ⟨ρ, by simp [er, hc, e], h⟩

theorem cell_some {π : Plain Mem File} {a : Ask} {y : Hist × ℕ} (e : π.cell a = some y) :
    ∃ x h ρ m, a = .step (x, h) ∧ π.runs h.count = some ρ ∧ ρ.mem = some m ∧ y = (h, ρ.parts.length) := by
  cases a with
  | drop => simp [Plain.cell] at e
  | start c t => simp [Plain.cell] at e
  | step z =>
    obtain ⟨ρ, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    exact ⟨z.1, z.2, ρ, m, rfl, e1, e3, e4.symm⟩

theorem freshClaim : FreshClaim := by
  intro Mem File Coins σ κ coins π
  refine ⟨fun coins' a h => ?_, fun a as b h₁ h₂ i e e' hc => ?_⟩
  · cases a with
    | drop => rfl
    | start c t => rfl
    | step y =>
      obtain ⟨x, h'⟩ := y
      simp only [Plain.move]
      split
      · rename_i t parts shown m e
        rw [h h' parts.length (by simp [Plain.cell, e])]
      · rfl
  · obtain ⟨x, h, ρ, m, rfl, e1, e2, e0⟩ := cell_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e0
    obtain ⟨ρ', er, h'⟩ := step_runs (σ := σ) (κ := κ) (coins := coins) π x h₁ e1 e2
    have : ∀ (as : List Ask) (π' : Plain Mem File), Beyond π' h₁.count ρ.parts.length →
        Beyond (as.foldl (Plain.move σ κ coins) π') h₁.count ρ.parts.length := fun as => by
      induction as with
      | nil => exact fun _ => id
      | cons a as ih => exact fun π' b => ih _ (b.move a)
    obtain ⟨ρ₁, e₁, k₁⟩ := this as (π.move σ κ coins (.step (x, h₁))) ⟨ρ', by simp [er], h'⟩
    obtain ⟨x', h'', ρ₂, m', rfl, e3, e4, e5⟩ := cell_some e'
    obtain ⟨rfl, hl⟩ := Prod.mk.inj e5
    rw [List.foldl_cons, ← hc, e₁] at e3
    obtain rfl := Option.some.inj e3
    rcases k₁ with k₁ | k₁
    · simp [k₁] at e4
    · omega

end Glaze.Lasting.Copies
