import Rime.BoundSessions.Witness.RecordStatement
import Rime.Witness.Record
noncomputable section
namespace Rime.BoundSessions.Recorded
open Classical Common
open Shared.Games.Lifted.OneH.Live (Path)
open Rime.Recorded (Record noted path_noted path_agree)
variable {G : Setting} {T : Signer G}
/-- The table with 0 at the inputs that give digests to sign, coins and seeds of the KEM. -/
def blank (g : (z : Ora T) → z.Ans) : (z : Ora T) → z.Ans
  | .h (.round ..) | .h (.certify ..) | .h (.draw _ _ .kem) => (0 : Dig)
  | .h (.draw _ _ .sig) | .h (.draw _ _ (.m ..)) => (0 : Key)
  | z => g z
/-- The table g on the calls of the record, and blank off them. -/
def filled (g : (z : Ora T) → z.Ans) (l : Record (Ora T) Ora.Ans) (z : Ora T) : z.Ans := if ⟨z, g z⟩ ∈ l then g z else blank g z
variable {g : (z : Ora T) → z.Ans} {l : Record (Ora T) Ora.Ans}
theorem filled_matrix (r) : filled g l (.a r) = g (.a r) := ite_self _
theorem filled_identity (s) : filled g l (.h (.identity s)) = g (.h (.identity s)) := ite_self _
theorem filled_cases (z : Ora T) : filled g l z = blank g z ∨ ⟨z, filled g l z⟩ ∈ l := by
  unfold filled; split
  exacts [.inr ‹_›, .inl rfl]
theorem works_filled (w : WorksAt l) : WorksOn (T := T) fun z v => filled g l z = v := by
  have d {m} (h : Digest (T := T) (fun z v => filled g l z = v) m) : Digest (T := T) (fun z v => ⟨z, v⟩ ∈ l) m := by
    rcases h with h | ⟨V, k, j, e, rfl⟩ | ⟨gid, j, b, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => .inl ⟨_, _, _, _, h⟩
    · exact (filled_cases _).imp id fun h => .inr ⟨_, _, _, h⟩
  have c {r} (h : Coins (T := T) (fun z v => filled g l z = v) r) : Coins (T := T) (fun z v => ⟨z, v⟩ ∈ l) r := by
    rcases h with h | ⟨σ, V, rfl⟩ | ⟨σ, V, j, ek, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => .inl ⟨_, _, h⟩
    · exact (filled_cases _).imp id fun h => .inr ⟨_, _, _, _, h⟩
  have s {r} (h : KemSeed (T := T) (fun z v => filled g l z = v) r) : KemSeed (T := T) (fun z v => ⟨z, v⟩ ∈ l) r := by
    rcases h with h | ⟨σ, V, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => ⟨_, _, h⟩
  exact ⟨fun y x m r hx hm hr => w.signs y x m r hx (d hm) (c hr), fun x r hx hr => w.opens x r (s hx) (c hr)⟩
/-- A run is also a run at the filled table of its record. -/
theorem path_filled {α : Type} {p : X T α} {o} (c : Path g (noted p) o) : Path (filled g o.2) p o.1 :=
  path_agree c fun x hx => by
    have e := path_noted c x hx
    rw [filled, if_pos (by rw [e]; exact hx), e]
end Rime.BoundSessions.Recorded
