import Common.Tools.Same
import Seed.Statement.LockMany
import Seed.Statement.LockBatch
import Seed.Statement.LongTerm
/-! # The reductions draw their tables lazily

The reductions of this folder draw all that they need at the start, the tables of random oracles included, which no
machine can hold. This file reads such a draw as a table of cells, each one output of a hash or one party's draw. A
reduction is local if, as a program, it is its draw followed by a host whose answers read few cells. The equation holds
draw by draw and for all adversaries, so it fixes the host's answers to those of the written reduction. A local
reduction is a lazy one, which draws a cell when it first reads it and draws nothing else. Each reduction named below is
local, and Seed.Statement.LazySession adds those of the session. The counts bound the cells on which an answer depends.
They leave the order of reads open and count no steps of computation, which a reader judges on the written reduction.
Adversaries are classical: drawing a table as it is read does not serve quantum calls of a hash. -/
noncomputable section
namespace Seed
open Classical Common

/-! ## Cells -/
/-- The values of D, read as tables with an entry in V z at each cell z. -/
structure Cells (D : Type) where
  Z : Type
  V : Z → Type
  get : D ≃ ((z : Z) → V z)
  [finite : ∀ z, Finite (V z)]
  [nonempty : ∀ z, Nonempty (V z)]
attribute [instance] Cells.finite Cells.nonempty
namespace Cells
variable {D D' I : Type} {E : I → Type}
/-- One cell. -/
def one (D : Type) [Finite D] [Nonempty D] : Cells D :=
  { Z := Unit, V := fun _ => D, get := (Equiv.funUnique _ _).symm }
/-- The cells of each entry of a family. -/
def pi (c : (i : I) → Cells (E i)) : Cells ((i : I) → E i) :=
  { Z := (i : I) × (c i).Z, V := fun z => (c z.1).V z.2
    get := (Equiv.piCongrRight fun i => (c i).get).trans (Equiv.piCurry fun i => (c i).V).symm }
def table (I : Type) (c : Cells D) : Cells (I → D) := pi fun _ => c
/-- The cells of both parts of a pair. -/
def prod (a : Cells D) (b : Cells D') : Cells (D × D') :=
  { Z := a.Z ⊕ b.Z, V := Two a.V b.V
    get := (a.get.prodCongr b.get).trans (Equiv.sumPiEquivProdPi (Two a.V b.V)).symm
    finite := fun | .inl z => a.finite z | .inr z => b.finite z
    nonempty := fun | .inl z => a.nonempty z | .inr z => b.nonempty z }
def of (e : D ≃ D') (c : Cells D') : Cells D := { Z := c.Z, V := c.V, get := e.trans c.get }
/-- The uniform distribution on a cell. -/
def law (c : Cells D) (z : c.Z) : PMF (c.V z) := @unif _ (.ofFinite _) _
end Cells

/-! ## Local and lazy reductions -/
variable {D Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (cells : Cells D)
/-- Programs that call the outside or read a cell. -/
abbrev Reader (Q' : Type) (R' : Q' → Type) := Prog (Q' ⊕ cells.Z) (Two R' cells.V)
/-- The program with its cells read from d. -/
def onTable (d : D) (t : Reader cells Q' R' β) : Prog Q' R' β :=
  t.via fun | .inl y => call y | .inr z => pure (cells.get d z)
/-- The program draws nothing, and makes at most c calls, reads of cells among them. -/
def Brief (c : ℕ) (t : Prog Q' R' β) : Prop := NoDraw t ∧ t.Calls (fun _ => true) c
/-- One brief program, fixed before d, gives g d on the cells of d. -/
def Reads (c : ℕ) (g : D → Prog Q' R' β) : Prop := ∃ t, Brief c t ∧ ∀ d, g d = onTable cells d t

/-- B is the program that draws d and then serves the adversary by a host, unless its first step gives the result. The
first and the last step read e cells at most, and an answer to x reads c x cells, on the states I that are reached. -/
def Local (draw : Prog Q' R' D) (c : Q → ℕ) (e : ℕ) (B : Prog Q R α → Prog Q' R' β) : Prop :=
  ∃ (σ : Type) (first : D → Prog Q' R' (σ ⊕ β)) (h : D → (x : Q) → σ → Prog Q' R' (R x × σ))
    (last : D → α × σ → Prog Q' R' β) (I : σ → Prop),
    (∀ 𝒜, B 𝒜 = draw >>= fun d => first d >>= Sum.elim (fun s => 𝒜.serve (h d) s >>= last d) pure) ∧ (∃ s, I s) ∧
    (∀ d, Leaves (Sum.elim I fun _ => True) (first d)) ∧ (∀ d x s, I s → Leaves (fun r => I r.2) (h d x s)) ∧
    Reads cells e first ∧ (∀ x s, I s → Reads cells (c x) (h · x s)) ∧ ∀ r, Reads cells e (last · r)

/-- A host that reads cells by calls. -/
structure Lazy (Q : Type) (R : Q → Type) (Q' : Type) (R' : Q' → Type) (α β : Type) where
  σ : Type
  first : Reader cells Q' R' (σ ⊕ β)
  host : (x : Q) → σ → Reader cells Q' R' (R x × σ)
  last : α × σ → Reader cells Q' R' β
variable {cells}
/-- The reduction before its cells are drawn. -/
def Lazy.reader (L : Lazy cells Q R Q' R' α β) (𝒜 : Prog Q R α) : Reader cells Q' R' β :=
  L.first >>= Sum.elim (fun s => 𝒜.serve L.host s >>= L.last) pure
/-- The lazy reduction: a cell is drawn when it is first read. -/
def Lazy.run (L : Lazy cells Q R Q' R' α β) (𝒜 : Prog Q R α) : Prog Q' R' β := aside cells.law (L.reader 𝒜)
def Lazy.Brief (L : Lazy cells Q R Q' R' α β) (c : Q → ℕ) (e : ℕ) : Prop :=
  Seed.Brief e L.first ∧ (∀ x s, Seed.Brief (c x) (L.host x s)) ∧ ∀ r, Seed.Brief e (L.last r)
/-- One uniform draw, and two draws in turn. -/
abbrev whole (D : Type) [Fintype D] [Nonempty D] : Prog Q' R' D := sample (unif D)
def both {D' : Type} (a : Prog Q' R' D) (b : Prog Q' R' D') : Prog Q' R' (D × D') := do pure (← a, ← b)
/-- The cost a on the calls that o marks, and b on the others. -/
def cost (o : Q → Bool) (a b : ℕ) (x : Q) : ℕ := if o x then a else b

/-- The general claims. A table drawn whole and one drawn as it is read give the same program. A local reduction is,
draw by draw, one brief program on the cells, and so the same as its lazy form. On q calls of the adversary, n of them
marked, the lazy form makes a n + b q + 2 e calls and reads at most. Lazy reductions compose, since they send the same
adversaries to the same programs, and these have the same odds in each game. -/
def LazyRules : Prop :=
  ∀ (D Q Q' α β : Type) (R : Q → Type) (R' : Q' → Type) [Fintype D] [Nonempty D] (cells : Cells D),
  (∀ t : Reader cells Q' R' β, (whole D >>= fun d => onTable cells d t).Same (aside cells.law t)) ∧
  (∀ draw c e (B : Prog Q R α → Prog Q' R' β), Local cells draw c e B → ∃ L : Lazy cells Q R Q' R' α β, L.Brief c e ∧
    ∀ 𝒜, B 𝒜 = (draw >>= fun d => onTable cells d (L.reader 𝒜)) ∧ (draw.Same (whole D) → (B 𝒜).Same (L.run 𝒜))) ∧
  (∀ (D' : Type) [Fintype D'] [Nonempty D'] [Fintype (D × D')],
    (both (whole D) (whole D') : Prog Q' R' _).Same (whole (D × D'))) ∧
  (∀ (L : Lazy cells Q R Q' R' α β) o a b e n q 𝒜, L.Brief (cost o a b) e → 𝒜.Calls o n →
    𝒜.Calls (fun _ => true) q → (L.reader 𝒜).Calls (fun _ => true) (a * n + b * q + 2 * e) ∧
      (L.run 𝒜).Calls (fun _ => true) (a * n + b * q + 2 * e)) ∧
  (∀ (L : Lazy cells Q R Q' R' α β) 𝒜 𝒜', 𝒜.Same 𝒜' → (L.run 𝒜).Same (L.run 𝒜')) ∧
  ∀ (O : D → (x : Q) → R x) (B B' : D → Prog Q R α) E, (∀ d, (B d).Same (B' d)) → odds O B E = odds O B' E

/-! ## The cells of each reduction's draw -/
open Cells Keys Timelock Setup
variable {F S U V P K Y Lb C Sd Cn EK DK L : Type} [Field F] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype Lb] [Fintype C] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] [Fintype L] [Nonempty L]
/-- One cell for each input of H(tag; ·), H(mask; ·) and H(reject; ·). -/
def tablesCells (Lb C : Type) : Cells (Tables Lb C) :=
  (table _ (one Word)).prod <| (table _ (one Word)).prod (table _ (one Word))
def freshCells (Lb C : Type) : Cells (Fresh Lb C) :=
  (one _).prod <| (one _).prod <| (one _).prod <| (one _).prod (tablesCells Lb C)
def keyCells (S V Lb C : Type) : Cells (KeyDraws S V Lb C) :=
  (table S (table V (one _))).prod <| (one _).prod <| (one _).prod (tablesCells Lb C)
variable (K Y) in
/-- One cell for each secret, each dealer's part of the coin and its coefficients, each input of H(key; ·), H(pad; ·)
and H(seed; ·), and each value that stands in for a seed or a tail. -/
def gameCells (p : Setup F S U V P) : Cells (p.Draws K Y) :=
  .of ⟨fun ω => (ω.secret, ω.part, ω.coef, ω.key, ω.pad, ω.seed, ω.freshSeed, ω.freshTail),
      fun (a, b, c, d, e, f, g, h) => ⟨a, b, c, d, e, f, g, h⟩, fun _ => rfl, fun _ => rfl⟩ <|
    (table _ (one K)).prod <| (table S (table F (one _))).prod <| (pi fun _ => table F (one _)).prod <|
    (table S (table V (table F (table F (table K (one K)))))).prod <|
    (table S (pi fun _ => table F (table F (table K (one _))))).prod <|
    (table S (table U (table _ (one Y)))).prod <| (table S (table U (one Y))).prod (table S (pi fun _ => one _))
/-- An answer of the seed's game reads keys and pads at the addresses of one session, and a few cells more. -/
def gameReads (V : Type) [Fintype V] (N : ℕ) : ℕ := 3 * (Fintype.card V + 1) * (N + 1) ^ 2

/-- The calls of the seed's three hashes. -/
def isHash {p : Setup F S U V P} (x : p.Call K) : Bool := x matches .hashKey .. | .hashPad .. | .hashSeed ..

/-! ## The claims -/
variable (Lb) in
/-- The reductions for one key. Those to IND-CCA security ask for one decapsulation a verdict at most. -/
def TimelockLazy (k : Timelock.Kem C) : Prop :=
  (∀ ek x, Local (freshCells Lb C) (whole _) (fun _ => 8) 1 (Timelock.toCca (Lb := Lb) k · ek x) ∧
    Local (freshCells Lb C) (whole _) (fun _ => 8) 1 (toFind (Lb := Lb) k · ek x)) ∧
  (∀ r b, Local (freshCells Lb C) (whole _) (fun _ => 9) 1 (onKey (Lb := Lb) k · r b)) ∧
  ∀ (𝒜 : Timelock.Adversary Lb C) n ek x, 𝒜.Calls (· matches .verdict ..) n →
    (Timelock.toCca k 𝒜 ek x).Calls (fun _ => true) n ∧ (toFind k 𝒜 ek x).Calls (fun _ => true) n

variable (K Y Lb) in
/-- The reductions between the lock's games, for committees of at most N parties. A cell of fromBatch is one batch. -/
def LockLazy (p : Setup Zp S U V P) (k : Timelock.Kem C) (keyed : V → Prop) (N : ℕ) : Prop :=
  Local (keyCells S V Lb C) (whole _) (fun _ => 8) 1 (toGame (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed) ∧
  ((∀ s, (p.committee s).card ≤ N) →
    Local ((gameCells K Y p).prod ((keyCells S V Lb C).prod (one (Fin 205 → Zp)))) (whole _)
      (cost (fun | .game y => !isHash y | x => x matches .keys ..) (gameReads V N + 2) 1) 0
      (toTimelock (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed)) ∧
  (∀ (R : Type) [Fintype R] (L : p.Layout R), Local (pi fun s => table V (one (Batch.Coins (L.plan s))))
    (whole (Batches L)) (fun _ => 2) 0 (fromBatch (K := K) (Y := Y) (Lb := Lb) (L := L) k keyed)) ∧
  ∀ [Nonempty (KeyedRow S keyed)], Local (one (KeyedRow S keyed × Bool)) (whole _) (fun _ => 3) 1
      (toLock (p := p) (K := K) (Y := Y) (Lb := Lb) (C := C) keyed) ∧
    ∀ (Q : ℕ) [NeZero Q], Local ((one ((Fin Q × KeyedRow S keyed) × Bool)).prod <| (table (Fin Q) (one Word)).prod <|
        (table S (table U (table p.Head (one Y)))).prod (table S (table V (table (Fin 205 → Zp) (one Word)))))
      (both (whole _) (whole _)) (fun _ => 6) 1 (toOne (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed Q)

variable (Y L) in
/-- The reductions for real capsules and long-term secrets. The one to IND-CCA security asks for 2f + 1 decapsulations
a vote at most, and toFresh reads each party's secret once, at its start. -/
def CapsulesLazy (p : Setup F S U V P) (kem : Seed.Kem Sd Cn EK DK C K) (N : ℕ) : Prop := ∀ (α : Type) rule,
  ((∀ s, (p.committee s).card ≤ N) → ∀ real c ek x,
    Local ((gameCells K Y p).prod <| (table P (one Sd)).prod (table S (table F (table F (one Cn))))) (whole _)
      (cost (fun | .game y => !isHash y | x => x matches .fix ..) (3 * gameReads V N) 2) 0
      (fun 𝒜 : p.RAdversary K Y Sd Cn EK C α => Setup.toCca (kem := kem) rule real 𝒜 c ek x)) ∧
  (∀ (𝒜 : p.RAdversary K Y Sd Cn EK C α) n M real c ek x, (∀ s, 2 * p.f s + 1 ≤ M) →
    𝒜.Calls (· matches .game (.vote ..)) n →
      (Setup.toCca (kem := kem) rule real 𝒜 c ek x).Calls (fun _ => true) (M * n)) ∧
  Local ((table P (one L)).prod (table L (one (Sd × K)))) (whole _) (fun _ => 3) (Fintype.card P)
    (toFresh (p := p) (K := K) (Y := Y) (Sd := Sd) (Cn := Cn) (EK := EK) (C := C) (L := L) (α := α) rule)
end Seed
