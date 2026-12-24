import KeyMoves.Bytes.Statement.Weight

/-! # Moves of a key on bytes: the queries of the solvers

Only queries to the games are counted. Running time and draws are not. -/
noncomputable section
namespace KeyMoves.Bytes
open Common

/-- Each solver against the KEM asks for at most `n` decapsulations, and each forger for at most `n` signatures. -/
def Queries {T : Sorts} {F : Frame T} (code : Public → Prog (Call F) Call.Ans Prop) (n : ℕ) : Prop :=
  (∀ x w, (GyreHelped.Links.Kem.opener Frame.Slot.host (client code true fun _ => none) x w).Calls Sum.isRight n) ∧ ∀ p vk, (forger code p vk).Calls Sum.isRight n
/-- **The solvers of both claims make at most `calls` queries.** -/
def SolverCalls : Prop := ∀ (T : Sorts) (F : Frame T) (C : Public → Picks (On T)) (calls made : ℕ),
  (∀ A : @Network T Prop, Counted (realCode (F := F) C A) calls made → Queries (realCode (F := F) C A) calls) ∧
  ∀ A : @Network T Unit, Counted (lostCode (F := F) C A) calls made → Queries (lostCode (F := F) C A) calls

end KeyMoves.Bytes
