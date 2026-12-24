import Quantum.Borrow.Statement
/-! # Values that blocks give only nearly

No function of blocks is uniform modulo q. A residue is near uniform at each value. A sampler that may fail gives the right
distribution but for a foreign share, and a distribution is a sampler with a cut tail but for a foreign share. Each costs
a term by degree (Quantum.Lift.Statement.Degree), which does not use the depth. Values lie in finite types, so integers
are first cut to a range. -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function
variable {Z : Type} {V : Z → Type}
/-- e D is the price of ν' in place of ν at the degree D. -/
def Share (ν ν' : (z : Z) → PMF (V z)) (e : ℝ → ℝ) : Prop :=
  (∃ δ, 0 ≤ δ ∧ (∀ z v, |(ν' z v).toReal - (ν z v).toReal| ≤ δ * (ν z v).toReal) ∧ e = fun D => 2 * D * δ) ∨
  ∃ ε, 0 ≤ ε ∧ ((∀ z v, (1 - ε) * (ν z v).toReal ≤ (ν' z v).toReal) ∨ ∀ z v, (1 - ε) * (ν' z v).toReal ≤ (ν z v).toReal) ∧
    e = fun D => 8 * D ^ 2 * ε
/-- Each game that lifts to a circuit, such as one that answers messages, pays this price at D = 2 j q + n. -/
def Games : Prop := ∀ (I Q Z α : Type) (R : Q → Type) (V : Z → Type) [∀ z, Fintype (V z)] (ν ν' : (z : Z) → PMF (V z)) e
  (F : (I → Prog Q R α) → Unit → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop) (A : Attacker I Q R α) (j q d n : ℕ),
  Share ν ν' e → Lifts F A (fun _ => true) (Law.Plain (fun _ => true) · j) q d n →
  |(World.romWith ν').Pr (F A.shadow ()) - (World.romWith ν).Pr (F A.shadow ())| ≤ e (2 * j * q + n)
/-- Problems, for any distributions ν that the reading gives nearly. N counts requests for signatures. -/
def ProblemsNear : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Fintype (V z)] (ν : (z : Z) → PMF (V z)) (k : ℕ)
  (name : Z × Fin k ↪ Bytes) read apart e (j q d h : ℕ), let ρ : Room Bytes Out Z V := inBytes name read apart
  let W := World.romWith ν; let D : ℝ := 2 * j * q + h
  let Fit {I α : Type} (A : Attacker I (Bytes ⊕ Z) (Two (fun _ => Out) V) α) := A.Caps (fun _ => true) j q d h
  Share ν (ρ.cell (unif Out)) e →
  (∀ χ A, Fit A → |World.rom.mlwe χ (fun a t => (A.shadow (a, t)).via ρ.lend) - W.mlwe χ (curry A.shadow)| ≤ 2 * e D) ∧
  (∀ b₁ b₂ A, Fit A → |World.rom.msis b₁ b₂ (fun a => (A.shadow a).via ρ.lend) - W.msis b₁ b₂ A.shadow| ≤ e D) ∧
  (∀ b₁ b₂ A, Fit A →
    |World.rom.stmsis b₁ b₂ (fun a t => (A.shadow (a, t)).via ρ.lend) - W.stmsis b₁ b₂ (curry A.shadow)| ≤ e (D + 2)) ∧
  (∀ full χ ω A, Fit A →
    |World.rom.nma full χ ω (fun a => moved <$> (A.shadow a).via ρ.lend) - W.nma full χ ω A.shadow| ≤ e (D + 4)) ∧
  ∀ full χ (L ω N : ℕ) (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) _ (Bytes × Sig)),
    A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → let B a := moved <$> (A.shadow a).via (lendSigning ρ)
    let x := e (2 * q + h + (2 * L + 2) * N + 4)
    |(World.rom.mldsa full χ L ω).euf World.rom.env B - (W.mldsa full χ L ω).euf W.env A.shadow| ≤ x ∧
    |(World.rom.mldsa full χ L ω).suf World.rom.env B - (W.mldsa full χ L ω).suf W.env A.shadow| ≤ x
/-- The number that k blocks spell, and its residue modulo M, read in T by e. The map e must be cheap too, as the digits
in base q of Witness.digits are. -/
def residue {T : Type} {M k : ℕ} [NeZero M] (e : Fin M ≃ T) (v : Fin k → Out) : T :=
  e (Fin.ofNat M (finFunctionFinEquiv fun i => finFunctionFinEquiv (v i)))
/-- It is uniform within the share M / 2^(2048 k). A whole matrix takes 87 blocks. -/
def Readers : Prop := (∀ (T : Type) [Fintype T] [Nonempty T] (M k : ℕ) [NeZero M] (e : Fin M ≃ T) (t : T),
    |((residue e <$> each k fun _ => unif Out) t).toReal - (unif T t).toReal| ≤ M / (256 ^ 256) ^ k * (unif T t).toReal) ∧
  (Fintype.card Mat / (256 ^ 256) ^ 87 : ℝ) ≤ 1 / 2 ^ 1536
end Quantum.Borrow
