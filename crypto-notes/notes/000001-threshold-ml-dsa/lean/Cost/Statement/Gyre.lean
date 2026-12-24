import Cost.Statement.Ladder
import Gyre.Online.Statement
/-! # Gyre's online game, with counted reductions

`Gyre.Online.Unforgeable` bounds a forger against Gyre's attempts by a forger of the stock signer and by MLWE, for every
function in place of the hash. Here its reductions are programs of the step machine. The forger computes `H` itself, in
superposition if it likes, so it sends no query and no circuit is needed: the reductions cost their own steps and nothing
else. They borrow `H` as a subroutine at a stated price, and are fixed before `H`, ExpandA, the prices and the forger.
They may still hold constants for one named hash. So the stock signer and MLWE are assumed secure against algorithms, quantum ones
among them, of the forger's length and time plus those stated here.

The game is that of `Gyre.Online`: the preparation is ideal, an attempt is one atomic step, and there is no interleaving and no
corruption. The stock signer is that of `Common.Hardness`, on ideal draws, with all of `t` shown, formatted messages and `L` passes.
The step that removes `t₀` (`Common.LowBits`) is not counted. The bound sums one MLWE term for each attempt. If MLWE has advantage
at most `time / 2^λ`, then `2^64` terms of `2^120` steps each come to `2^(184 - λ)`, with `λ` in steps. -/
noncomputable section
namespace Cost.Gyre
open Classical Common Finset Val Ladder Gyre.Online Common.Regularity
open Data (code)
open scoped BigOperators

instance : Data Empty := ⟨Empty.elim⟩
/-- The permutations that absorb `n` bits and squeeze 256 bytes, at `g` steps each. -/
def price (g n : ℕ) : ℕ := g * (n / 1088 + 2)
/-- Uniform numbers and bits as on the ladder, and `H` as subroutine 2. A request to the stock signer costs `ζ`, so the factor
of `ζ` in a bound on steps caps the number of requests. -/
def library (H : Bytes → Out) (g ζ : ℕ) : Library where
  law | 0, u => (unif (Fin (u.snd.nat + 1))).map fun x => num x.val
      | 1, u => (unif (Fin (2 ^ u.snd.nat))).map fun x => num x.val | _, _ => .pure (num 0)
  box | 2, u => pure (code (H (decode u))) | _, _ => pure (num 0)
  fee | 0, u => u.snd.size | 1, u => u.snd.nat | _, u => price g u.size
  toll | .inl _ => ζ | .inr z => price g z.2.size
/-- The forger starts attempts and sees what they show. The first side of each sum is empty, since `H` is no oracle here. -/
abbrev Shows := Two (fun _ : Empty => Unit) fun _ : Ask => Shown
abbrev Signs := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Sig
abbrev Nothing := fun _ : Empty => Unit
instance : ∀ x, Nonempty (Shows x) | .inl x => x.elim | .inr _ => ⟨(0, none)⟩
abbrev Player := Key → Prog (Empty ⊕ Ask) Shows (Bytes × Sig)
variable {Q' : Type} (R' : Q' → Type) (α' : Type) [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library) (M : Reduction)
/-- The program that `M` makes of the forger `B`, on a seed, a matrix and a vector. -/
def around (B : Player) : Key → Prog Q' R' α' := (M.layer E Sum.isLeft : Layer Key Shows (Bytes × Sig) Key R' α').run B
/-- Around `B`, the reduction takes at most `T` steps. Inputs and values for the forger have under `2^18` bits, and signatures from
the signer under `2^16`. -/
def Runs (B : Player) (T : ℕ) : Prop := M.Costs Key α' R' E Sum.isLeft (2 ^ 16) (2 ^ 18) B (2 ^ 18) T fun _ => True
/-- Each message and the forgery have at most `w` bits. -/
def Short (B : Player) (w : ℕ) : Prop := ∀ k, Law.Calls (Sum.elim (fun _ => false) fun x => w < (code x.2).size) (B k) 0 ∧
  Law.Spends (fun _ => false) (B k) 0 fun a _ => (code a).size ≤ w
/-- The steps for `N` attempts. The coin that decides whether to ask the signer may run `208 L` rounds of up to `L` simulated passes,
and the count charges each attempt for all of them. On average an attempt runs about `L` such passes, by a count outside Lean. -/
def steps (g L N w : ℕ) : ℕ := (N + 1) * (208 * L ^ 2 * (2 ^ 28 + 10 * g) + 2 ^ 7 * w + 2 * price g (w + 2 ^ 14))
/-- **Gyre's online game.** One program forges against the stock signer with at most `N` requests. There is one program for each
attempt `τ`, which solves ML-DSA-65's MLWE. The real chance of the coin is cut to 512 bits, which adds `3 N² / 2^512`. -/
def Unforgeable : Prop := ∀ L, 6 ≤ L → L < 2 ^ 16 → ∃ (M : Reduction) (D : Bool → ℕ → Reduction),
  M.size ≤ 2 ^ 17 ∧ (∀ strong, ∀ τ < 2 ^ 128, (D strong τ).size ≤ 2 ^ 18) ∧
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (g ζ N w : ℕ) (B : Player), N ≤ 2 ^ 128 → Starts (.plain H expandA) B N → Short B w →
    let W := World.plain H expandA; let E := library H g ζ
    let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + 3 * N ^ 2 / 2 ^ 512
    let e (strong : Bool) := ∑ τ ∈ range N, W.mlwe65 fun a t => around Nothing Prop E (D strong τ) B (a, t)
    Runs Signs (Bytes × Sig) E M B (steps g L N w + N * ζ) ∧
    (∀ strong, ∀ τ < N, Runs Nothing Prop E (D strong τ) B (steps g L N w)) ∧
    W.Pr (game W false B) ≤ W.euf65 true L (around Signs (Bytes × Sig) E M B) + e false + loss ∧
    W.Pr (game W true B) ≤ W.suf65 true L (around Signs (Bytes × Sig) E M B) + e true + loss + N * L / 2 ^ 25600
/-- At `2^64` attempts, 814 passes, messages of up to `2^20` bits and `2^20` steps for a permutation, each program takes under `2^120` steps,
beside the forger's requests to the signer. -/
def Steps : Prop := ∀ g ≤ 2 ^ 20, steps g 814 (2 ^ 64) (2 ^ 20) ≤ 2 ^ 120
end Cost.Gyre
