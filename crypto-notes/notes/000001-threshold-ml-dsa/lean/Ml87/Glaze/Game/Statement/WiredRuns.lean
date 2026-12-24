import Ml87.Glaze.Game.Statement.WiredClaims
import Ml87.Glaze.Game.Statement.GeneratedRuns
-- A copy of `Glaze.Game.Statement.WiredRuns` at the constants of ML-DSA-87.
/-! # Glaze with key generation, on signatures and a KEM: counts, figures, an honest run and a control

The honest run asks for primitives that never fail, so it covers no run on ML-KEM-1024, and it gives the shape of the parts and not their distribution. No claim shows a
signature in this game, and no control covers the KEM, the pads or the masks. The count of hash calls in `ClosedWired` holds no call for identity signatures
(`Statement/Wired`). -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Suite Γ.ρ} {test : ℕ → Pair → Prop}

/-- **All choices made**, with the hash calls of the forger and with no clause on the number of views. Here `R = R₀`, and `Q` is read at twice the steps. `R₀` and `Qr` have
no cap, and the term for first steps of pools is at least `R₀ Qr/2¹³¹`. -/
def ClosedWired : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  let n' := doubled n
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n').total ≤ 2 ^ 180 → ∀ (π : Suite Γ.ρ) [Inhabited π.sig.Sig] (C : Finset (Party ρ)) Qr R₀ [NeZero R₀] (U : PieceSet ρ) j
  (A : Adversary (scheme₆ π (tried ρ)) _), C ⊆ U.1 → Counted₆ n A →
  let B := solver' C (guessed n') Qr U j (picking (tried ρ) C n' Qr (planting (tried ρ) C n' Qr R₀ R₀ (wiring R₀ C (tried ρ) n Qr A)))
  let bound (x : ℝ) := primitiveTerms C (client R₀ C (tried ρ) n Qr R₀ A) + wireLoss R₀ n ρ.N + generationLoss n' R₀ ρ.N +
    (1 + 2⁻¹ ^ 53) * R₀ * (guessed n').inPrint Qr x
  let win := (Env.random laws₆).Pr ((modelOn (tried ρ) _ _ _ R₀ Qa Qs Qr).game C
    (fun a g => forgedOn (fun _ vk m s => pure (π.checks vk m s)) #(numbered (unsigned g.log)) a g) A)
  win ≤ bound (lattices U B) ∧
    ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((guessed n').total + 2 ^ 22 * Qa)
/-- **The solvers for the primitives** ask for at most `8 R₀` signatures and `N R₀` decapsulations. -/
def SolverCalls : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test C n Qr R R₀ (A : Adversary (scheme₆ π test) _),
  let B := client R₀ C test n Qr R A
  (∀ i vk, Law.Calls Sum.isRight (signForger C B i vk) (8 * R₀)) ∧ ∀ y x, Law.Calls Sum.isRight (kemTester C B y x) (Γ.ρ.N * R₀)
/-- At up to `2⁴⁰` runs of each party, the figure of `ViewsFigure` also holds the loss for the channels. At `R = R₀ = 2⁴⁰` it reads `2^-23.5`. The number of
terms for the KEM is then under `2^48.3`, and the term for failed decapsulations is not in the figure. -/
def WiredFigure : Prop := ∀ (n : Numbers) (R R₀ Qr N : ℕ), let n' := doubled n
  N ≤ 25 → 1 ≤ R → R₀ ≤ 2 ^ 40 → (guessed n').total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → n.Qa ≤ 2 ^ 72 → wireLoss R₀ n N + generationLoss n' R₀ N +
    (1 + 2⁻¹ ^ 53) * R * ((guessed n').total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ≤ R / 2 ^ (63.5 : ℝ)
/-- Codes exist for all primitives whose ciphertexts are countable. -/
def Coded : Prop := ∀ (ρ : Row) (p : Primitives) [Countable p.kem.CT] [Nonempty p.kem.CT], ∃ π : Suite ρ, π.toPrimitives = p

/-! ## An honest run and a control -/
abbrev Net₆ (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) := Prog (Move (scheme₆ π test)) Move.Reply
abbrev Said₆ (π : Suite Γ.ρ) := Party Γ.ρ → Said₅ Γ × Option π.sig.Sig
/-- One step of each party in the run 0. -/
def everyone₆ (x : Command (types₅ Γ) ⊕ In₆ π) : Net₆ π test (Said₆ π) :=
  each _ fun i => (·.elim (.quiet, none) (·.1)) <$> call (Q := Move (scheme₆ π test)) (.step i 0 x)
def relayed₆ : ℕ → Net₆ π test (Said₆ π)
  | 0 => everyone₆ (.inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ (⟨fun _ => {}, 0, 0, 0⟩, fun _ => [], 0)))
  | s + 1 => do let y ← relayed₆ s; everyone₆ (.inr (.next (bodies fun i => (y i).1) fun i => (y i).2))
/-- The honest network: eight steps and the last delivery. -/
def relay₆ : Adversary (scheme₆ π test) Unit := fun _ => do let y ← relayed₆ 7; let _ ← everyone₆ (.inr (.last fun i => (y i).2))
/-- Signers answer, their signatures pass, and ciphertexts open to their keys. -/
def Suite.Sure (π : Suite Γ.ρ) : Prop :=
  (∀ k ∈ (Env.closed.law π.sig.keygen).support, ∀ m, ∀ s ∈ (Env.closed.law (π.sig.sign k.2 m)).support, ∃ t ∈ s, π.checks k.1 m t) ∧ π.failure = 0
/-- The chance that two keys of one kind are equal, for `N` parties. -/
def Suite.clash (π : Suite Γ.ρ) : ℝ := Env.closed.Pr do
  let id ← each Γ.ρ.N fun _ => π.sig.keygen; let kem ← each Γ.ρ.N fun _ => π.kem.keygen
  pure ¬ (Injective (id · |>.1) ∧ Injective (kem · |>.1))
/-- **An honest key generation ends in a key**, with primitives that never fail and no corrupt party. If the keys differ and all rests pass, each party loads its part of one deal. -/
def CompletesWired : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test R₀ Qa Qs Qr, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ → π.Sure →
  (Env.random laws₆).Pr ((modelOn test _ _ _ R₀ Qa Qs Qr).game ∅ (fun _ g => pure (∃ x d K, x.k.2 = image x.k.1.2 d.secret ∧ x ∈ g.shared.live ∧
    ∀ i, (g.state i).2.1.2 x = some ((dealt x.k d K i, fun _ => none), 0, fun _ => none))) (relay₆ (π := π))) = (1 - π.clash) * passRate Γ test
/-- A forgery under `t = 0`, with no run at all. -/
def pretender [Inhabited π.sig.Sig] (M : Bytes) : Adversary (scheme₆ π test) (Claimed π) := fun _ => do
  let z : Ident Γ.ρ := ⟨fun _ => {}, 0, 0, 0⟩
  let hash (b : Bytes) : Net₆ π test Out := call (Q := Move (scheme₆ π test)) (.oracle (.inl (.inl (.inl b))))
  pure (z, default, M, ⟨(← challengeOf hash (← digest hash z.k.pk M) 0).1, 0, fun _ => false⟩)
/-- **Control: the signatures must be unforgeable.** If each signature passes, the network forges for certain, with no corrupt party. -/
def NeedsSignatures : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test n Qr R R₀ M, (∀ k m s, π.checks k m s) →
  generated₆ test ∅ n Qr R R₀ (pretender (π := π) M) = 1

end Glaze.Game.Generated
