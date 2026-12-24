import Ml87.ShortLived.Statement.Many
import Ml87.ShortLived.Statement.Quantum
-- A copy of `ShortLived.Statement.ManyQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Many signers against quantum adversaries

The claim of `ShortLived.Statement.Many` under the rules on oracles, at a quantum adversary's classical shadow
(`BoundQuantum`), and the fact that each reduction of that claim is a quantum program around the adversary, in the sense
of `Common.Hop.Reduction` (`Solvers`): each answers a call of `H`, direct or at a signer, from its table of at most
`U cap` set points, or else passes it on. Lean counts calls and no gates, and the table, of about `2^52` points at
`U = 2^40` and `cap = 3963`, is read at the called point. One budget stands for the first step, the last step and each move, so
the last step's calls for `w` signatures are counted at every move, which is more than the reductions make. -/
noncomputable section
namespace ShortLived.Many
open Common
variable {S : Signer} {I' β α' : Type}

/-- The adversary with its list of signatures cut to the first `w`. -/
def cut (w : ℕ) (𝒜 : Adversary S) : Adversary S := fun a => (fun r => (r.1, r.2.1, r.2.2.take w)) <$> 𝒜 a
/-- `ShortLived.Solves` for adversaries of this game. The layer answers a call of `H`, direct or at a signer, by a look into its
table, which then has at most `m` points. -/
def Solves (F : (Rho × Mat → Prog (Move S.X S.Off) Move.Reply β) → I' → Prg α') (m n : ℕ) : Prop :=
  ∃ (L : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) β I' (fun _ : Bytes => Out) α')
    (table : L.σ → Bytes → Option Out) (ans : _), (∀ y s, L.host (.hash y) s = (·, s) <$> lookBelow (table s) y ∧
      ∀ j, L.host (.signer j (.hash y)) s = (·, s) <$> lookBelow (table s) y) ∧
    Hop.Reduction L Move.isHash (fun _ => true) F table (fun t => {x | t x ≠ none}.encard ≤ m) ans [] 1 n 1
/-- The game answers a call of `H` by that one call. The cut changes no adversary that outputs at most `w` signatures, and
each reduction, of a cut adversary where it reads signatures, is a solver. -/
def Solvers : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (U w : ℕ),
  (∀ a, Law.Pointwise Move.isHash (fun _ => true) 1 (step S U a)) ∧
  (∀ 𝒜 : Adversary S, (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) → cut w 𝒜 = 𝒜) ∧
  ∀ j, Solves (fun (𝒜 : Adversary S) (i : (Rho × Mat) × Vec 8 Fq) => toKeyG W σ0 U j (cut w 𝒜) i.1 i.2) (U * S.cap)
      (S.cap + 7 * w + 4) ∧
    Solves (fun (𝒜 : Judged S) (i : (Rho × Mat) × Vec 8 Fq) => toKeyT W σ0 U j 𝒜 i.1 i.2) (U * S.cap) (S.cap + 4) ∧
    Solves (fun (𝒜 : Adversary S) (i : (Rho × Mat) × Vec 8 Fq) => toSisMany W U (cut w 𝒜) i.1 i.2) (U * S.cap)
      (S.cap + 3 * w + 4)
/-- **Many signers against a quantum adversary** with at most `q` quantum calls of `H` in `d` layers, `h` classical calls and
`w` signatures in its output. The game and the reductions run the adversary's classical shadow. The term for a collision
of digests is cubic in the calls: it is about `2^-122` at `q = h = d = 2^128`, and it passes 1 at about `2^169` calls. The bound
for one signer has no such term. `Many.AtRowsQuantum` has numbers, and the price of the search among challenges. -/
def BoundQuantum : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U : ℕ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move S.X S.Off) Move.Reply (ℕ × Bytes × List Sig)) (q d h w : ℕ),
  𝒜.Caps Move.isHash 1 q d h → (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜.shadow a)) →
  chance S U 𝒜.shadow ≤ sideRules S W σ0 eS μ U w 𝒜.shadow (Rules.quantum q d h)
end ShortLived.Many
