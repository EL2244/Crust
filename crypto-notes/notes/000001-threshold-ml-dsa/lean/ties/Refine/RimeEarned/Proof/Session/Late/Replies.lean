import Refine.RimeEarned.Proof.Base
/-! # The list of attempts and the reply to Respond, in the specification -/
noncomputable section
namespace Refine.RimeEarned.Late
open Classical Rust RimeCapped Fips204
variable {φ : Fns} {p : Process}

def Rising (K : ℕ) (l : List ℕ) : Prop := l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < K
theorem enc_length (l : List ℕ) : (l.flatMap (le 2)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, List.length_append, ih, le_length, List.length_cons]; omega
/-- (C0), (C8') and the reply, with the list and the price. -/
def replies (φ : Fns) (p : Process) (f : Flagged) (b : Bytes) : Except Why (List ℕ × Bytes × ℕ) := do
  let a ← f.owner.fits p 6 b
  let ρ := a.g.ρ; let ready (j : ℕ) := (f.ready j).getD default
  let l ← must .malformed (decode (Rising ρ.K) (·.flatMap (le 2)) (b.drop 73))
  need ((∀ j ∈ l, (f.ready j).isSome) ∧ f.given + l.length ≤ 4) .refused
  let z ← must .nobody (a.responses φ f.set f.vw f.Z (l.map fun j => (j, ready j)))
  pure (l, echo φ b (l.flatMap fun j => picked (ready j).ctilde (ready j).c) ++ z, ρ.D)
/-- The state, the reply and the process after the responses. -/
def charged (p : Process) (account : Bytes) (f : Flagged) (z : List ℕ × Bytes × ℕ) : Flagged × Bytes × Process :=
  ({ f with ready := fun j => if j ∈ z.1 then none else f.ready j, given := f.given + z.1.length }, z.2.1,
    p.set f.owner.gid account (p.credit f.owner.gid account - z.1.length * z.2.2))
theorem respond_eq (account : Bytes) (f : Flagged) (b : Bytes) : f.respond φ p account b =
    if account = f.owner.account ∧ ¬ p.Covers f.owner.gid account ((b.length - 73) / 2) then (.wait (wait φ b), p) else
      f.owner.runs p account (charged p account f <$> replies φ p f b) := by
  unfold Flagged.respond replies
  simp only [map_bind, map_pure]
  rfl
theorem of_replies {f : Flagged} {b z} (h : replies φ p f b = .ok z) : ∃ a, f.owner.fits p 6 b = .ok a ∧ z.2.2 = a.g.ρ.D ∧
    Rising a.g.ρ.K z.1 ∧ z.1.length = (b.length - 73) / 2 ∧ (∀ j ∈ z.1, (f.ready j).isSome) ∧ f.given + z.1.length ≤ 4 := by
  unfold replies at h
  cases e : f.owner.fits p 6 b with
  | error w => rw [e] at h; cases h
  | ok a =>
    rw [e] at h
    change (must .malformed (decode (Rising a.g.ρ.K) (·.flatMap (le 2)) (b.drop 73)) >>= _) = _ at h
    cases e' : decode (Rising a.g.ρ.K) (·.flatMap (le 2)) (b.drop 73) with
    | none => rw [e'] at h; cases h
    | some l =>
      rw [e'] at h
      change (need ((∀ j ∈ l, (f.ready j).isSome) ∧ f.given + l.length ≤ 4) .refused >>= _) = _ at h
      by_cases c : (∀ j ∈ l, (f.ready j).isSome) ∧ f.given + l.length ≤ 4
      · rw [need_pos c] at h
        change (must .nobody (a.responses φ f.set f.vw f.Z (l.map fun j => (j, (f.ready j).getD default))) >>= _) = _ at h
        cases e'' : a.responses φ f.set f.vw f.Z (l.map fun j => (j, (f.ready j).getD default)) with
        | none => rw [e''] at h; cases h
        | some r =>
          rw [e''] at h
          cases h
          obtain ⟨h1, h2⟩ := of_decode e'
          have := enc_length l
          rw [h2, List.length_drop] at this
          exact ⟨a, rfl, rfl, h1, by show l.length = _; omega, c⟩
      · rw [need_neg c] at h; cases h
end Refine.RimeEarned.Late
