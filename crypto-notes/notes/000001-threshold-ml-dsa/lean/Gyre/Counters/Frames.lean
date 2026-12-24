import Gyre.Party.Many.Statement.Translator
/-! # The count of frames in a delivery

The member and both translators walk over the frames of a delivery with its length in bytes as the count. The bytes end
first because no frame is shorter than nine bytes. -/
noncomputable section
namespace Gyre.Counters
open Common Gyre.Party Classical
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The member's walk gives the same reply and state at each count from the length in bytes on. -/
theorem frames_same (O : Oracles) (me : Option Identity) : ∀ (n n' : ℕ) (x : Member) (last : Except Abort Bytes) (b : Bytes),
    b.length ≤ n → b.length ≤ n' → Member.frames O H E Ends me n x last b = Member.frames O H E Ends me n' x last b := by
  intro n
  induction n with
  | zero => intro n' x last b h _; obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega); cases n' <;> rfl
  | succ n ih =>
    intro n' x last b h h'
    cases b with
    | nil => cases n' <;> rfl
    | cons a t =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by simp at h'; omega⟩
      have step (len : ℕ) (x last) := ih n' x last ((a :: t).drop (8 + len)) (by simp at h ⊢; omega) (by simp at h' ⊢; omega)
      simp only [Member.frames, step]

/-- The translator for one record is the same program at each count from the length in bytes on. -/
theorem bridge_frames_same {p : Engine.Setup} (κ : Fixed) (wide : Bool) : ∀ (n n' i : ℕ) (last : Except Abort Bytes) (b : Bytes),
    b.length ≤ n → b.length ≤ n' →
    Bridge.framesT (p := p) κ wide H E Ends n i last b = Bridge.framesT κ wide H E Ends n' i last b := by
  intro n
  induction n with
  | zero => intro n' i last b h _; obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega); cases n' <;> rfl
  | succ n ih =>
    intro n' i last b h h'
    cases b with
    | nil => cases n' <;> rfl
    | cons a t =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by simp at h'; omega⟩
      have step (len : ℕ) (last) := ih n' i last ((a :: t).drop (8 + len)) (by simp at h ⊢; omega) (by simp at h' ⊢; omega)
      simp only [Bridge.framesT, step]

/-- The translator for many records is the same program at each count from the length in bytes on. -/
theorem many_frames_same {p : Engine.Setup} (κ : Fixed) (K : ℕ) (wide : Bool) :
    ∀ (n n' i : ℕ) (last : Except Abort Bytes) (b : Bytes), b.length ≤ n → b.length ≤ n' →
    Many.framesT (p := p) κ K wide H E Ends n i last b = Many.framesT κ K wide H E Ends n' i last b := by
  intro n
  induction n with
  | zero => intro n' i last b h _; obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega); cases n' <;> rfl
  | succ n ih =>
    intro n' i last b h h'
    cases b with
    | nil => cases n' <;> rfl
    | cons a t =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by simp at h'; omega⟩
      have step (len : ℕ) (last) := ih n' i last ((a :: t).drop (8 + len)) (by simp at h ⊢; omega) (by simp at h' ⊢; omega)
      simp only [Many.framesT, step]
end Gyre.Counters
