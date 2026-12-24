import Refine.RimeEarned.Statement.Credit
import Refine.RimeEarned.Proof.Session.Late.Replies
/-! # Each flagged attempt is answered once -/
namespace Refine.RimeEarned
open Late RimeCapped
namespace Answered
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {w} {o : Option α} {a} (h : must w o = .ok a) : o = some a := by
  cases o <;> cases h; rfl
/-- A step that gives a next state has passed all its tests. -/
theorem of_runs {α : Type} {n : Name} {p account} {r : Except Why (α × Fips204.Bytes × Process)} {x b}
    (h : (n.runs p account r).1 = .next x b) : ∃ q, r = .ok (x, b, q) := by
  unfold Name.runs at h
  split_ifs at h
  rcases r with w | ⟨y, c, q⟩ <;> cases h
  exact ⟨q, rfl⟩
/-- The reply is the echo and then the responses under the key that the process holds. -/
theorem body {φ p} {f : Flagged} {b z} (h : replies φ p f b = .ok z) : ∃ x ∈ p.key f.owner.gid,
    x.a.responses φ f.set f.vw f.Z (z.1.map fun j => (j, (f.ready j).getD default)) = some (z.2.1.drop 16) := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨l, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨r, hr, h⟩ := bind_ok h
  obtain ⟨x, hx, ha⟩ := bind_ok ha
  iterate 3 obtain ⟨_, -, ha⟩ := bind_ok ha
  cases ha; cases h
  exact ⟨x, must_ok hx, (must_ok hr).trans (congrArg _ (List.drop_left' (by simp [echo, Fns.H])).symm)⟩
end Answered
open Answered in
theorem once_all : Once := by
  refine ⟨fun φ p account v b f reply h => ?_, fun φ p account f f' b reply h => ?_⟩
  · obtain ⟨q, h⟩ := of_runs h
    iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; rfl
  rw [respond_eq] at h
  split at h
  · cases h
  obtain ⟨q, h⟩ := of_runs h
  cases e : replies φ p f b with
  | error w => rw [e] at h; cases h
  | ok z =>
    rw [e] at h
    cases h
    obtain ⟨a, -, -, h1, h2, h3, h4⟩ := of_replies e
    exact ⟨z.1, h1.2.1.imp ne_of_lt, h2, rfl, h4, body e, fun j => ⟨fun hj => ⟨h3 j hj, if_pos hj⟩, fun hj => if_neg hj⟩⟩
end Refine.RimeEarned
