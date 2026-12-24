import MoulinCores.Witness.Engine.When.Plan

/-! # The book after three batches, and the memory after the message -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {c : p.Crew} {key : Key}

variable (c) in
/-- All signers have joined and passed batch `n`, whose nonce comes from batch `m`. -/
def Took (k : Program) (n m : ℕ) (s s' : F.Home ∅ C') : Prop := let r := reqOf F c k m
  s'.desk.book.requests = s.desk.book.requests ++ [r] ∧ s'.desk.book.tries = s.desk.book.tries + (if k = .attempts then 1 else 0) ∧
  (k = .attempts → (n, 0) ∈ s'.desk.book.rounded) ∧
  ∀ j ∈ p.signers c, loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j
theorem booked_of (most : 0 < F.most) {s₀ s₁ s₂ s₃ : F.Home ∅ C'} {n₀ n₁} (q₀ : s₀.desk.book.requests = [])
    (h₀ : Took c .kits 0 n₀ s₀ s₁) (h₁ : Took c .nonces 1 n₁ s₁ s₂) (h₂ : Took c .attempts 2 1 s₂ s₃)
    (k : s₃.desk.book.key = some key.pub ∧ s₃.named = default) (st : Still s₃) : Booked c key s₃ := by
  refine ⟨k, ⟨n₀, n₁, by rw [h₂.1, h₁.1, h₀.1, q₀]; rfl⟩, ⟨st, h₂.2.2.1 rfl⟩, fun j hj => ?_⟩
  have l₀ := h₀.2.2.2 j hj; have l₁ := h₁.2.2.2 j hj; have l₂ := h₂.2.2.2 j hj
  simp only [loc, Loc.mk.injEq] at l₀ l₁ l₂
  have k₀ : s₁.desk.book.held j (.kit (0, 0)) = some .free := by
    simp [l₀.2.1, Book.pass, new_kit, show (reqOf F c .kits _).program = .kits from rfl]
  have k₁ : s₂.desk.book.held j (.kit (0, 0)) = some .free := by
    simp [l₁.2.1, Book.pass, Book.setStatus, Book.mark, new_nonce, carries_of most, k₀, show (reqOf F c .nonces _).program = .nonces from rfl]
  let B := (s₂.desk.book.mark j (reqOf F c .attempts 1).Carries (.locked 2)).setStatus j 2 .joined
  have whole : ∀ y, (reqOf F c .attempts 1).Names 2 0 y → (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2) := fun y h => by
    rcases ((names_of most).1 h).2 with rfl | b
    exacts [.inr (by simp [B, Book.setStatus, Book.mark, carries_of most]), .inl (new_block.2 b)]
  have bound (y) (h : (reqOf F c .attempts 1).Names 2 0 y) : s₃.desk.book.held j y = some (.bound (2, 0)) := by
    rw [l₂.2.1]
    simp only [Book.pass, update_self]
    have ex : ∃ i, ((reqOf F c .attempts 1).program = .attempts ∧ i < (reqOf F c .attempts 1).size ∧ ∀ y, (reqOf F c .attempts 1).Names 2 i y →
        (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2)) ∧ (reqOf F c .attempts 1).Names 2 i y := ⟨0, ⟨rfl, Nat.one_pos, whole⟩, h⟩
    rw [dif_pos ex, ((names_of most).1 ex.choose_spec.2).1]
  refine ⟨?_, bound _ ((names_of most).2 ⟨rfl, .inl rfl⟩), fun b => bound _ ((names_of most).2 ⟨rfl, .inr ⟨b, rfl⟩⟩), ?_⟩
  · simp [l₂.2.1, Book.pass, Book.setStatus, Book.mark, new_block, carries_of most, names_of most, k₁]
  · rw [l₂.2.2]; simp only [Book.pass, update_self]; exact if_pos ⟨trivial, rfl, Nat.one_pos, whole⟩
theorem Meet.and {α : Type} {all : Bool} {l : PMF α} {Φ Ψ : α → Prop} (a : Meet all l Φ) (b : Meet true l Ψ) : Meet all l fun x => Φ x ∧ Ψ x :=
  a.mono fun x hx e => ⟨e, b x hx⟩

end MoulinCores.Run.Honest
