import Refine.SeedEngineFirm.Statement.Claims
import Fips204.Proof.RoundTrips
/-! # The length of a signature -/
namespace Refine.SeedEngineFirm.Proof
open Common Fips204
variable {X : Xof} {b : Bound}

theorem attempts_some {α : Type} {P : α → Prop} {f : ℕ → Option (Option α)} (h : ∀ k a, f k = some (some a) → P a) :
    ∀ n k a, attempts ml87 f n k = some a → P a
  | 0, _, _, e => by cases e
  | n + 1, k, a, e => by
    simp only [attempts, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, e₁, e₂⟩ := e
    cases o with
    | none => exact attempts_some h n _ a e₂
    | some a' => cases e₂; exact h k _ e₁
theorem sign_length {sk M rnd s} (h : signInternal ml87 X b sk M rnd = some s) : s.length = 4627 := by
  simp only [signInternal, signMu, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨A, -, y, e, rfl⟩ := h
  have len (w : R) : (bitPack w (ml87.gamma1 - 1) ml87.gamma1).length = 640 := by rw [bitPack_length]; decide
  have : y.1.length = 64 := attempts_some (P := fun y => y.1.length = 64) (fun k a u => by
    simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at u
    obtain ⟨c, -, u⟩ := u
    split_ifs at u <;> simp only [Option.some.injEq, reduceCtorEq] at u
    rw [← u]; exact List.length_ofFn) _ _ _ e
  rw [sigEncode, List.length_append, List.length_append, length_flatMap_const _ _ _ len, this, hintBitPack_length, Vector.length_toList]; rfl
theorem gives_length {p : Pen} {text n sig} (h : p.Gives text n sig) : sig.length = 4627 := by
  have := h.2.2.1
  unfold Pen.attempt sign at this
  split at this
  · cases this
  · generalize e : signInternal _ _ _ _ _ _ = o at this
    cases o with
    | none => cases this
    | some s => exact Option.some.inj this ▸ sign_length e
theorem signs_length {b tag j on values sig} (h : Signs b tag j on values sig) : sig.length = 4627 := by
  have := h.2
  unfold Fips204.verify at this
  split at this
  · cases this
  · by_contra c
    rw [verifyInternal, verifyMu, if_pos (.inr c)] at this
    cases this

end Refine.SeedEngineFirm.Proof
