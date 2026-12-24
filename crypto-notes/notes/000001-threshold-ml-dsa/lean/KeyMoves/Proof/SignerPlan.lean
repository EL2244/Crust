import KeyMoves.Statement.Signer
import KeyMoves.Proof.SignerSide
import MoulinTables.Proof.Three

/-! # Frazil on many working keys: the signer with rules, and the steps -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables
open MoulinCores (bits smoothFactor)
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany bareAll forgerAll)
variable {ι : Type} (s : ι → Crew)

/-- The call is a Commit. -/
def commits : VaultCalls s → Bool | ⟨_, .commit ..⟩ => true | _ => false
/-- Code that calls the hash and the vaults. -/
abbrev CodeAll (α : Type) := Prog (Bytes ⊕ VaultCalls s) (Two (fun _ => Out) (KeyMoves.VaultCalls.Reply s)) α
/-- A caller of the vaults that sees the values which the hash takes. -/
abbrev Viewer := Calls (U := fun i => Ask (s i).p) (fun _ x => x.Shown) Prop
/-- The record and the vault of each working key. -/
abbrev Kept := (i : ι) → Option (Seen₃ (s i).p × Vault (s i).p)
/-- The signers with rules side by side, with the commitments and the calls that are left for all of them. -/
def stepAll (N : Counts) (key : Key) (x : VaultCalls s) (z : Kept s × ℕ × ℕ) : Prog (KeyOnly.Ask Plus) KeyOnly.Ask.Ans (x.Reply × Kept s × ℕ × ℕ) :=
  if (commits s x).toNat ≤ z.2.1 ∧ 1 ≤ z.2.2 then
    (fun r => (r.1, update z.1 x.1 r.2, z.2.1 - (commits s x).toNat, z.2.2 - 1)) <$> ruledStep N key x.2 (z.1 x.1)
  else pure (x.2.refuse, update z.1 x.1 none, z.2)
abbrev ruledAll (N : Counts) : Signer := { bareAll s with
  State := Kept s × ℕ × ℕ, Side := Plus, key := ideal Stock.key, start := (fun _ => some ({}, {}), N.tries, N.calls), step := stepAll s N
  valid := fun z => (∀ i, z.1 i ≠ none) ∧ ∃ i, ∃ t ∈ z.1 i, t.1.keyed }

/-- The counts of calls around the adversary. -/
def CountsAll : Prop := ∀ (ι : Type) (s : ι → Crew) (Q : ℕ) (α : Type) (A : KeyMoves.Forger s α) (h m : ℕ), Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Law.Calls Sum.isLeft (aroundAll s Q A) (h + 544 * m) ∧ Law.Calls (!Sum.isLeft ·) (aroundAll s Q A) (32 * m)
/-- The rules and caps never refuse, bad keys and matrices are paid for, and so is a guess of a coin. -/
def RuledAll : Prop := ∀ (ι : Type) (s : ι → Crew) rank (Q : ℕ) (A : KeyMoves.Forger s (Bytes × Sig)) (m : ℕ), (∀ i, (s i).Ok rank) →
  Law.Calls (!Sum.isLeft ·) (aroundAll s Q A) (32 * m) → let N : Counts := ⟨Q, 32 * m + 1⟩
  Pr (gameMany s Q A) ≤ bits 217 + bits 300 + 32 * m * bits 512 + Pr (gameAll (ruledAll s N) N.caps (Prod.fst <$> aroundAll s Q A))
/-- The late games and the simulators of all working keys are one late game and one simulator, in one form and on coded names. -/
def CodedAll : Prop := ∀ (ι : Type) (s : ι → Crew) rank (N : Counts) ball (key : Key) (D : Viewer s), ThreeOk → (∀ i, (s i).Ok rank) →
  Law.Calls (commits s) D N.tries → Law.Calls (fun _ => true) D N.calls →
  ∃ (F : Form) (p : Profile) (D' : Prog (Use F p) Use.Shown Prop), F.Ok ∧ F.row = .three ∧
    worth (joint fun i => through (late (p := (s i).p) N ball key.pub (keyed _ key.2))) (fun z => ∀ i, z i ≠ none) D (fun _ => some {}) ≤
      worth (late N ball key.pub (keyed F key.2)) (· ≠ none) D' (some {}) ∧
    worth (blind ball key.pub) (fun _ => True) D' {} ≤
      worth (joint fun i => through (blind (p := (s i).p) ball key.pub)) (fun _ => ∀ _ : ι, True) D fun _ => {}

end ManyBooks
