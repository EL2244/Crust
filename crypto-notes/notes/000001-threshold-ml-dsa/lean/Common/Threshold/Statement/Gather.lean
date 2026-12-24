import Common.Threshold.Abort
import Common.Threshold.Statement.Lists
/-! # The list reaches a signature: statement

A claim of unforgeability states beside it a network on which the scheme signs. This is that network for the list. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Statement N → Bytes)

/-- The signature of party `c` for the request: an honest signer approves the request and signs, and the network signs
for a corrupt signer with the key that it holds. -/
def collect (r : Request (ListTypes N Γ)) (held : Fin N → Option (Option Γ.SK)) (c : Fin N) :
    Prog (Move (list (Γ := Γ) code)) Move.Reply (Option Γ.Sig) :=
  if c ∈ r.signers then match held c with
    | some sk => (sk.elim (pure none) (Γ.sign · (code (r.share.key, r.signers, r.msg)))).via
        fun o => call (R := Move.Reply) (Move.oracle (S := list (Γ := Γ) code) o)
    | none => (fun y => y.bind (·.1)) <$> call (R := Move.Reply) (Move.step (S := list (Γ := Γ) code) c 0 (.inl (.sign r)))
  else pure none
/-- The network that collects the signature of each signer, starts machine `i` as coordinator and hands it the list. -/
def gather (r : Request (ListTypes N Γ)) (i : Fin N) :
    Adversary (list (Γ := Γ) code) (Session (ListTypes N Γ) × Request (ListTypes N Γ)) := fun x => do
  let sigs ← each N (collect code r x.2)
  let _ ← call (R := Move.Reply) (Move.step (S := list (Γ := Γ) code) i 1 (.inl (.coordinate r)))
  let _ ← call (R := Move.Reply) (Move.step (S := list (Γ := Γ) code) i 1 (.inr (r.share.key, r.signers, r.msg, sigs)))
  pure (⟨r.share, i, 1⟩, r)

/-- **The list signs.** Take a fixed oracle, a request that names the committee of its key and at least `T` signers in
it, an honest coordinator, and any corrupt set with at most `T - 1` parties of the committee. If one signature on the
request's statement under a fresh key fails with chance at most `δ` (`SignsExcept`), the network `gather` reaches a
valid signature except with chance `#signers · δ`. A signer that always signs has `δ = 0`. -/
def ListReaches : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Statement N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)) (r : Request (ListTypes N Γ)) (i : Fin N) (δ : ℝ),
  SignsExcept Γ g (code (r.share.key, r.signers, r.msg)) δ →
  r.share.com = committeeOf r.share.key → r.signers ⊆ r.share.key.2 → r.share.key.1 ≤ #r.signers → i ∉ C →
  #(r.share.key.2 ∩ C) < r.share.key.1 → (listModel code).Reaches (.fixed g) C (gather code r i) (#r.signers * δ)

/-- **The same in the random oracle model**, for oracles whose answers range over countable types: the chance `δ` that one
signature fails is then taken over the random oracle too. -/
def ListReachesRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ x, Countable (R x)] (N : ℕ) (Γ : SigScheme Q R)
  (code : Statement N → Bytes) (ν : (x : Q) → PMF (R x)) (C : Finset (Fin N)) (r : Request (ListTypes N Γ)) (i : Fin N)
  (δ : ℝ), SignsExceptIn Γ (.random ν) (code (r.share.key, r.signers, r.msg)) δ →
  r.share.com = committeeOf r.share.key → r.signers ⊆ r.share.key.2 → r.share.key.1 ≤ #r.signers → i ∉ C →
  #(r.share.key.2 ∩ C) < r.share.key.1 → (listModel code).Reaches (.random ν) C (gather code r i) (#r.signers * δ)
end Common.Threshold.Witness
