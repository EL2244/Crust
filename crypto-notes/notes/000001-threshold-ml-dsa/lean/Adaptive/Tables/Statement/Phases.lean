import Adaptive.Tables.Statement.CellsNamed
import Quantum.Phases.Statement
/-! # Tables in place of encapsulated keys, in phases

This is Theorem K2 of proofs/adaptive-quantum-kem.md. A control bit chooses between the game that reads
every secret as its symbol and the table game. A cell is on if the bit decides how its secrets are read, and off if both
values of the bit read them as the table game does. Exposures cut each run into phases. The game (P, V) has all cells on
before phase P and the cells of V on in phase P, and it reads the bit at the end of phase P. A telescope over P, and over
the cells in a fixed order, bounds the distance of the two games by reductions that each play one game (P, V) with their
challenges in one cell. No factor for the depth stands on the advantages.

A cut is a call of sender or receiver that follows a layer or a classical call with a string. So a corruption counts, and
so do a disclosure of one secret and a repeat of either. Such calls at the start do not count, and calls with no such step
between them count once. A design that discloses many secrets has a large F, and then CBoth serves it better.

If at most b encapsulations may stand in a place, a cell of r members counts min r b times in the search terms. So they
count all n encapsulations in general, and one for each cell if a secret counts only beside its own ciphertext. With 2^16
cells of 2^23 members, b = 1, F = 191, d = 2^32, q = h = 2^128, ν = 1 and |K| = 2^256, y² is 2^-44.4 at B = n 2^-94, which
is the price of CHybrid, and 2^-66.4 at B = m 2^-94. At so many cuts CNBoth is smaller in both cases.

The factor 4 (2 F + 1) stands on B + m η. On its full walk CBoth has (2 c sqrt B + 4 sqrt (n η))², with c = 11.26 at depth
2^32. At m = n, PBoth has the smaller y up to F = 62 if B is at least 8 n η, up to about F = 43 at B = n η, and at F = 0 alone
if the search leads by far and CBoth takes a shorter walk (up to F = 1 against the full walk). CNBoth has no count of cells in its search terms. Against it, at b = 1, the counts are 62 from
B = 2^7 m η on, 55 at 8 m η and 31 at m η. For a classical player CBoth at J = 0 serves better, since y holds the guess
m h μ under its root.

Limits. One exposure opens a cell whole, and the table game is the one on whole cells (COpens). The game many is an
assumption of its own, which CHybrid splits into one IND-CCA advantage for each member. F bounds the cuts on each branch of
the player, whatever the answers. The hashes in the KEM are fixed functions, and all keys are drawn at the start. The
reductions hold one more bit in each input, and their comparisons with secrets and their private table have no price. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type} {M : Box K}
namespace Box

/-- A call that exposes a secret. -/
def Exposure (c : M.Call G) : Prop := (∃ e, c = .sender e) ∨ ∃ b, c = .receiver b
/-- The player makes at most F cuts. -/
def Cuts (A : M.Player RG α) (F : ℕ) : Prop := ∀ i, Phases.Tree.Cuts Exposure (strings · = true) (A.tree i) false F
namespace Cells
variable (C : M.Cells)
/-- The points at which the secrets of exposed cells and of the cells in V are read as their symbols. -/
def onPoint (V : Set C.Γ) (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  ({ s with seen := (C.whole s).seen ∪ {e | C.cell e ∈ V} } : M.State).entry
/-- The calls that hold a hidden secret of a cell in V. -/
def onHidden (V : Set C.Γ) (s : M.State) (c : M.Call G) : Prop := ∃ e, C.cell e ∈ V ∧ (C.whole s).Holds e c
/-- The cells that are on in phase m of the game (P, V). -/
def onIn (P : ℕ) (V : Set C.Γ) (m : ℕ) : Set C.Γ := if m < P then Set.univ else if m = P then V else ∅
/-- The place of a cell in a fixed order, and the cells from the place j on. -/
def rank (γ : C.Γ) : ℕ := Fintype.equivFin C.Γ γ
def later (j : ℕ) : Set C.Γ := {γ | j ≤ C.rank γ}
/-- The count in the search terms, if at most b encapsulations may stand in a place. -/
def targets (b : ℕ) : ℕ := ∑ γ, min (Fintype.card (C.In γ)) b
variable [Fintype K] [Nonempty K]
/-- The reduction for the cell γ and the game (P, V). It plays that game with its challenges in γ, decapsulates for the
receiver of γ by its oracle, and outputs the bit that it reads. It outputs false if γ is exposed before that, and at once
if two ciphertexts are equal. -/
def phaser (A : M.Player RG α) (P : ℕ) (V : Set C.Γ) (γ : C.Γ) :
    Attacker (M.EK × (C.In γ → M.CT) × (C.In γ → K)) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X)
      (Two (Two RG fun _ => Option K) fun _ => M.Y) Bool :=
  ⟨Phases.twin A.S, Phases.pair A.start A.start, fun i => .draw (unif M.Coins) fun z => let s := C.plant γ i z
    if ¬ Distinct s.pub then .ret false else
    Phases.phased (fun m b => host (C.onPoint (if b then ∅ else C.onIn P V m)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (fun m => C.onHidden (C.onIn P V m)) Exposure (strings · = true) (C.exposes γ s) P (A.tree s.pub) s 0 false⟩
variable (E : Env G RG) (A : M.Player RG α)
/-- Its advantage against one key with one challenge for each member of γ: true keys less uniform keys. -/
def lead (P : ℕ) (V : Set C.Γ) (γ : C.Γ) : ℝ :=
  let D := fun i => (· = true) <$> aside (fun _ => unif M.Y) ((C.phaser A P V γ).shadow i)
  M.many (C.In γ) E D true - M.many (C.In γ) E D false
/-- B bounds the sum of the advantages in each of 2 F + 1 families. In F + 1 of them the cell of the reduction is the first
that is on in phase P. In the others it is the last that is off, and there the reduction with the output turned round has
the advantage that counts. -/
def Phased (F : ℕ) (B : ℝ) : Prop := ∀ P ≤ F,
  ∑ γ, C.lead E A P (C.later (C.rank γ)) γ ≤ B ∧ (0 < P → -∑ γ, C.lead E A P (C.later (C.rank γ + 1)) γ ≤ B)
end Cells
end Box
open Box

/-- The reductions have the player's slots and layers, one call for each query, and at most one call for each classical
call. CHybrid turns each into one IND-CCA adversary for each member of its cell. -/
def PCounts : Prop := Box.Each fun M _ A a q d _ => ∀ (C : M.Cells) P V γ,
  (C.phaser A P V γ).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ N, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((C.phaser A P V γ).tree i).skel N
/-- One side, for forgeries. The chance on the right is that of the player itself in the table game on whole cells. B'
bounds one more family, which counts the classical finds in the symbol game. -/
def POne : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b F : ℕ) (B B' : ℝ) P, M.Few b → Cuts A F →
  C.Phased E A F B → C.AtCalls symbols E A B' →
  let n : ℝ := Fintype.card M.E; let m : ℝ := C.targets b; let μ : ℝ := M.ν / Fintype.card K
  let η := (√(h * μ) + 2 * √(d * q * μ)) ^ 2
  chance State.point E A P ≤ (√(chance (fun s => (C.whole s).entry) E A P) + 2 * √((2 * F + 1) * (B + m * η))) ^ 2 +
    B' + n * (n - 1) / Fintype.card K + m * η + n * M.fails + M.twins
/-- Both sides, for claims of secrecy, in roots and in chances. B' bounds one more family, which counts the classical finds
in the table game. -/
def PBoth : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b F : ℕ) (B B' : ℝ) P, M.Few b → Cuts A F →
  C.Phased E A F B → C.AtCalls State.entry E A B' →
  let n : ℝ := Fintype.card M.E; let m : ℝ := C.targets b; let μ : ℝ := M.ν / Fintype.card K
  let η := (√(h * μ) + 2 * √(d * q * μ)) ^ 2
  let y := 2 * √((2 * F + 1) * (B + m * η)); let ε := B' + n * (n - 1) / Fintype.card K + m * h * μ + n * M.fails + M.twins
  let p := chance State.point E A P; let p' := chance (fun s => (C.whole s).entry) E A P
  √p ≤ √(p' + ε) + y ∧ √p' ≤ √(p + ε) + y ∧ |p - p'| ≤ y + ε
/-- Each box meets the premise on places with b = n, and then the count is n. In general it is at most b for each cell. -/
def PSizes : Prop := ∀ (K : Type) (M : Box K) (C : M.Cells), M.Few (Fintype.card M.E) ∧
  C.targets (Fintype.card M.E) = Fintype.card M.E ∧ ∀ b, C.targets b ≤ b * Fintype.card C.Γ
def PClaim : Prop := PCounts ∧ POne ∧ PBoth ∧ PSizes
end Adaptive.Tables
