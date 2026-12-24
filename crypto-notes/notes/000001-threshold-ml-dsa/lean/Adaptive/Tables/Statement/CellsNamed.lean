import Adaptive.Tables.Statement.Cells
import Adaptive.Tables.Statement.Named
/-! # Weak tests over cells, where few encapsulations may stand in a place

The named form over cells. The advantages are summed over cells. The rate r holds no factor for the number of cells or
their sizes, but it holds κ and the sum B' over cells. A place counts once for a cell and meets the keys of the cell with
chance at most b/|K|, so μ is here b ν/|K| and r is at least 2 b² ν/|K|. So naming gains nothing for n ≤ 2 b², and for cells
of one with b ≥ 2 NOne is better by a factor b on r. At b = 1 this is the named form of Theorem K1 of proofs/adaptive-quantum-kem.md, with the term κ beside it
and with 3 J + 6 and 6 J + 9 families.

Limits. The premises are on the game with many challenges, and the bounds are against the table game on whole cells, as
in Adaptive.Tables.Statement.Cells. So later steps must treat a cell with one exposed member as exposed. CHybrid gives
the step from many challenges to one, for the reading families too. The number of cells stays in B, and κ stays as in
Adaptive.Tables.Statement.Named. The test and the private table have no price. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type} {M : Box K}
namespace Box.Cells
variable (C : M.Cells)
/-- Place j of the call holds a string, and a member of the cell may stand there. -/
def Names (γ : C.Γ) (j : ℕ) (s : M.State) (c : M.Call G) : Prop := ∃ e, C.cell e = γ ∧ State.Names e j s c
variable [Fintype K] [Nonempty K] (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X)
/-- The reduction that plays the game of Cells.solver up to a uniform query among N, and outputs it. It gives up on tangled
coins. -/
def namer (A : M.Player RG α) (γ : C.Γ) (quantum : Bool) (N : ℕ) (w : ℝ) :
    Attacker (M.EK × (C.In γ → M.CT) × (C.In γ → K)) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X)
      (Two (Two RG fun _ => Option K) fun _ => M.Y) (Option (Set (M.Call G) × M.State)) :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => let s := C.plant γ i z
    if s.Tangled then .ret none else .draw (unif (Fin (N - 1 + 1))) fun n =>
    pick (host (fun s => pt (C.whole s)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      quantum strings C.covered (fun s c => C.covered s c ∨ C.exposes γ s c) w (A.tree s.pub) s n⟩
variable (E : Env G RG) (A : M.Player RG α)
/-- The chance that it accepts, when it accepts if a uniform place of that query holds a string and a member of the cell may stand there. -/
def reads (γ : C.Γ) (quantum : Bool) (N : ℕ) (w : ℝ) (real : Bool) : ℝ := M.many (C.In γ) E (fun i =>
  .draw (unif (Fin (M.ν - 1 + 1))) fun j =>
    Weak.Shows (C.Names γ j) <$> aside (fun _ => unif M.Y) ((C.namer pt A γ quantum N w).shadow i)) real
/-- B bounds the sum of the sizes of the advantages in both families at the pass w. -/
def Reads (q h : ℕ) (w B : ℝ) : Prop := ∑ γ, |C.reads pt E A γ true q w true - C.reads pt E A γ true q w false| ≤ B ∧
  ∑ γ, |C.reads pt E A γ false h w true - C.reads pt E A γ false h w false| ≤ B
end Box.Cells
open Box

/-- The reductions have the player's slots and layers, one call for each query, and at most one call for each classical
call. -/
def CNCounts : Prop := Box.Each fun M _ A a q d _ => ∀ (C : M.Cells) pt γ quantum N w, 0 ≤ w → w ≤ 1 →
  (C.namer pt A γ quantum N w).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ m, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel m) → ∀ i, Law.Calls (fun _ => true) ((C.namer pt A γ quantum N w).tree i).skel m
/-- COne with r in place of n ν/|K|. B' bounds the reading families and enters r alone. -/
def CNOne : Prop := Box.Each fun {K _ α _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b : ℕ) (s : ℝ) (J : ℕ) (B B' : ℝ) P, 0 < s →
  M.Few b → C.Walks symbols E A s J B → C.AtCalls symbols E A B →
  (Passes s J fun y => C.Reads symbols E A q h (Real.tanh y) B') → C.Reads symbols E A q h 1 B' →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := b * M.ν / Fintype.card K; let κ := n * (n - 1) / Fintype.card K
  let r := rate q d h μ (2 * (b + B') + κ); (8 * d * q + h) * μ < 1 →
  let p₀ := Weak.event (game (fun s => (C.whole s).entry) α) E () A C.covered (fun _ _ => False) 0 P
  chance State.point E A P ≤ (√p₀ + reach s J d (B + κ) (q * r)) ^ 2 + B + κ + (√(h * r) + 2 * √(d * q * r)) ^ 2 +
    n * M.fails + M.twins
/-- CBoth with r in place of n ν/|K|. -/
def CNBoth : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b : ℕ) (s : ℝ) (J : ℕ) (B B' : ℝ) P, 0 < s →
  M.Few b → C.Walks symbols E A s J B → C.Walks State.entry E A s J B → C.AtCalls State.entry E A B →
  (Passes s J fun y => C.Reads symbols E A q h (Real.tanh y) B' ∧ C.Reads State.entry E A q h (Real.tanh y) B') →
  C.Reads State.entry E A q h 1 B' →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := b * M.ν / Fintype.card K; let κ := n * (n - 1) / Fintype.card K
  let r := rate q d h μ (2 * (b + B') + κ); (8 * d * q + h) * μ < 1 →
  let x := reach s J d (B + κ) (q * r); let ε := B + κ + h * r + n * M.fails + M.twins
  let p := chance State.point E A P; let p' := chance (fun s => (C.whole s).entry) E A P
  √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε
def CNClaim : Prop := CNCounts ∧ CNOne ∧ CNBoth
end Adaptive.Tables
