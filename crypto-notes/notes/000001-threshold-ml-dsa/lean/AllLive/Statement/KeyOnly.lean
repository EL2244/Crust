import AllLive.Statement
import Common.Ladder.Statement.Forgery
/-! # The all-live signer: an ending at key-only forgery

The term of SelfTargetMSIS gives way to key-only forgery of stock ML-DSA-65, where the forger
sees `(ρ, t₁)` and no signature, and to one more term of ML-DSA-65's own MLWE. The step reads a uniform key, so it holds at
every row. At stock rows both terms of MLWE are ML-DSA-65's own instance.

The simulator sets the hash at inputs that start with the `μ` of a session, and the verifier of a forgery calls it at an
input that starts with `tr`, the digest of the public key. So a forgery is dropped if `tr` is the `μ` of a session. Such a
run has two inputs with one digest, which `ε₀` pays already, or else `tr` is the start of the public key itself, which has
chance `2^-512`. -/
noncomputable section
namespace AllLive
open Classical Common Common.Hop Finset Real

namespace Inner
variable {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party)
/-- An output that the verifier refuses. -/
def blank : Bytes × Sig := ([], ⟨[], 0, fun _ => false⟩)
/-- The list of the `μ` of all sessions, after a call. -/
def noted (l : List Bytes) : Call r → List Bytes | .start mu => List.ofFn mu :: l | _ => l
variable (r) in
/-- Passes all calls on, and drops the forgery if `tr` is the `μ` of a session and not the start of the public key. -/
def wary : Layer (Shown r) (Call.Reply (r := r)) (Bytes × Sig) (Shown r) (Call.Reply (r := r)) (Bytes × Sig) where
  σ := PK × List Bytes
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i, .of i.1 i.2.1, [])
  host x s := (·, s.1, noted s.2 x) <$> call (Sum.inl x)
  last o s := (fun e : Out => if take 64 e ∈ s.2 ∧ take 64 e ≠ s.1.encode.take 64 then blank else o) <$>
    call (Sum.inl (Call.f s.1.encode))
/-- The forger that runs the simulator on the key that it is given, and returns the caller's forgery. -/
def toForgery : Layer (Shown r) (Call.Reply (r := r)) (Bytes × Sig) ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := State r
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := (fun x => begin C i.1 (i.2 - image i.1.2 (∑ j, x j)) x) <$> sample (r.othersLaw S)
  host x s := upper (answer C qs call x s)
  last o _ := pure o
end Inner

section
variable {G : Setting} (S : Finset G.Party) (A : Adversary G)
/-- The advantage against MLWE with the row's secret, of the distinguisher that tests the forgery after `wary`. -/
def advKeyWary : ℝ :=
  World.rom.mlwe G.r.secretLaw fun a b => (Inner.toKey G.C G.qs S).run ((Inner.wary G.r).run ((outer G).run A)) (a, b)
/-- The forger of stock ML-DSA-65. It sees `t₁`, draws a low part for it, and plays the game over the simulator. -/
def keyOnlyForger : Ladder.KeyOnly World.rom := Ladder.withRefill ((Inner.toForgery G.C G.qs S).run ((outer G).run A))
/-- Key-only forgery of stock ML-DSA-65 under the public key `(ρ, t₁)`. -/
def advKeyOnly : ℝ := World.rom.nma65 false (keyOnlyForger S A)
/-- The advantage against ML-DSA-65's own MLWE of the distinguisher that runs this forger and the verifier. -/
def advStockKey : ℝ := |World.rom.mlwe65 (Ladder.toMlwe World.rom false 55 (keyOnlyForger S A))|
end

section Terms
variable (G : Setting) (S : Finset G.Party) (A : Adversary G) (Qh : ℕ) {α : ℝ} (F : Figures G.r #G.Cᶜ α)
def εcoreKeyOnly : ℝ := ε₂ G Qh + exp (Λ G F / α) *
  (es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + advKeyWary S A + advStockKey S A + advKeyOnly S A + 1 / 2 ^ 512)) ^ (1 - 1 / α)
/-- The bound with the ending at key-only forgery. -/
def boundKeyOnly : ℝ :=
  ε₀ G A Qh + (εA + ε₁ G Qh + exp (Λs G) * εcoreKeyOnly G S A Qh F ^ (1 - 1 / 2 ^ 14 : ℝ)) / G.r.π ^ G.r.h
end Terms

/-- Under the premises of `Claim`, the bound of Theorem 1 of proofs/all-live.md holds with the ending at key-only forgery. -/
def KeyOnlyEnd : Prop := ∀ (G : Setting) (S : Finset G.Party) (α : ℝ) (F : Figures G.r #G.Cᶜ α) (A : Adversary G) (q M Qh : ℕ),
  G.r.Ok → #G.C < G.r.T → Disjoint S G.C → #S = G.r.h → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs →
  Counted A q M → G.qc ≤ M → q + G.r.work * (M + 2) ≤ Qh → (game G).chance A ≤ boundKeyOnly G S A Qh F
/-- The forger calls the hash no more often than the lattice reductions of `Cheap` do. The two distinguishers add the few
calls of `wary` and of the verifier, which no claim counts. -/
def KeyOnlyCheap : Prop := ∀ (G : Setting) (S : Finset G.Party) (A : Adversary G) (q M : ℕ), Counted A q M → #G.C < G.r.N →
  ∀ i, Law.Calls (fun _ => true) (keyOnlyForger S A i) (q + G.r.work * (M + 2) + 9 * 2701 * (G.qs * G.r.K))
end AllLive
