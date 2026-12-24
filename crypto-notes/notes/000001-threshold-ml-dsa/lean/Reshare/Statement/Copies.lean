import Mathlib.Data.Finset.Basic

/-!
# Copies are found by their names

A secret lies in the record at position 0. A record names the position of a copy before the copy is written, and keeps
this name until the copy is erased and names no copy itself. The word that the secret is erased leaves only while record 0
serves, holds no secret and names no copy. Each write is whole or absent and leaves nothing behind (`Statement/Rooms`).
After a crash a record serves only once it has been started. Positions are taken in rising order. Fields that fail, drops,
loads of older records and copies made by hand are not in the model.
-/

namespace Reshare.Copies

/-- Parts of the rule that a control may take out. -/
structure Rule where
  /-- a copy is written only to a named position -/
  named : Bool
  /-- a name goes only once its record holds no secret -/
  empty : Bool
  /-- and names no copy -/
  deep : Bool

def full : Rule := ⟨true, true, true⟩

structure State where
  holds : ℕ → Bool
  names : ℕ → Finset ℕ
  serves : ℕ → Bool
  told : Bool

inductive Act
  | name (p q : ℕ) | copy (p q : ℕ) | erase (p : ℕ) | unname (p q : ℕ) | crash | start (p : ℕ) | tell

def step (u : Rule) (st : State) : Act → Option State
  | .name p q => if st.serves p ∧ st.holds p ∧ p < q then
      some { st with names := Function.update st.names p (insert q (st.names p)) } else none
  | .copy p q => if st.serves p ∧ st.holds p ∧ p < q ∧ (u.named → q ∈ st.names p) then
      some { st with holds := Function.update st.holds q true } else none
  | .erase p => if st.serves p then some { st with holds := Function.update st.holds p false } else none
  | .unname p q => if st.serves p ∧ st.serves q ∧ (u.empty → st.holds q = false) ∧ (u.deep → st.names q = ∅) then
      some { st with names := Function.update st.names p ((st.names p).erase q) } else none
  | .crash => some { st with serves := fun _ => false }
  | .start p => some { st with serves := Function.update st.serves p true }
  | .tell => if st.serves 0 ∧ st.holds 0 = false ∧ st.names 0 = ∅ then some { st with told := true } else none

def run (u : Rule) : State → List Act → Option State
  | st, [] => some st
  | st, a :: as => (step u st a).bind fun st' => run u st' as

def start : State := ⟨fun p => p = 0, fun _ => ∅, fun _ => true, false⟩

/-- Once the word has left, no record holds the secret. -/
def Claim : Prop := ∀ moves st, run full start moves = some st → st.told = true → ∀ p, st.holds p = false

end Reshare.Copies
