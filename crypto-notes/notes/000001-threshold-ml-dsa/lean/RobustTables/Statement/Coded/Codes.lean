import RobustTables.Statement.Coded.Forms
import RobustTables.Statement.Sworn.Game
import Cost.Statement.Machine

/-! # Robust Frazil on finite data: codes

Each value that a call holds, and each key of a table, gets a code: a finite tree of numbers, as in `Cost/Statement/Machine`. The profile numbers the elements of its rings, its slots,
digests and signatures (`Letters`). These maps, their inverses, the test of their ranges and the operations of the rings on these numbers must be cheap, and the numbers must be short. No
claim bounds their length. All other codes are written here, part by part, so lengths add up. A vector on a finite index set of the profile, such as the pairs of holders or the sets of `f`
holders, lists its entries in one fixed order. This order is a choice of Lean (`univ.toList`) and no map of the profile.

Three parts of a move of `Parties` have no code: real moves of centres in named points, the named points on all items beside a call, and the ideal Commit. A *bare* move holds
none of them. This takes nothing from the adversary: `Parties` refuses the ideal Commit and never reads the points beside a call (`Witness/Coded/Bare`), and by reading no honest step
reads the moves. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Cost (Data Val)
open Cost.Data (code)
open RobustTools (Mask)
variable {p : Profile}

/-- One-to-one numbers for the elements of the rings and for slots. -/
class Firm.Letters (X : Firm p) where
  (K : X.R.K → ℕ) (L : X.R.L → ℕ) (R₁ : X.R.R₁ → ℕ) (R₂ : X.R.R₂ → ℕ) (slot : X.R.Slot → ℕ) (F : X.F → ℕ)
  inj : Injective K ∧ Injective L ∧ Injective R₁ ∧ Injective R₂ ∧ Injective slot ∧ Injective F
/-- The same for the ring of words, digests and signatures. -/
class Firm.Ledger.Letters {X : Firm p} (Y : X.Ledger) where
  (Λ : Y.Λ → ℕ) (Dg : Y.Dg → ℕ) (Sm : Y.Sm → ℕ) (Sig : Y.Γ.Sig → ℕ)
  inj : Injective Λ ∧ Injective Dg ∧ Injective Sm ∧ Injective Sig
/-- A bare move. -/
def Firm.Bare {X : Firm p} : X.Move → Prop
  | .name _ m _ => m.move₁ = 0 ∧ m.move₂ = 0
  | .late (.call x n) => (n = fun _ => {}) ∧ ∀ a s, x ≠ .commit a s
  | _ => True

namespace Coded
open Firm
/-- A tree as one number, with at most two bits for each bit of the tree and one more. -/
def number (v : Val) : ℕ := Nat.ofDigits 2 (v.path.map Bool.toNat ++ [1])
/-- The order of wires. -/
def rank {W : Type} [Data W] (y : W) : ℕ := number (code y)

/-! ## Vectors, sets and forms -/
section General
variable {α ι W K : Type}
scoped instance (priority := low) [Fintype ι] [Data α] : Data (ι → α) := ⟨fun g => code (univ.toList.map g)⟩
scoped instance [LinearOrder α] [Data α] : Data (Finset α) := ⟨fun s => code (s.sort (· ≤ ·))⟩
scoped instance {n : ℕ} : Data (Sym2 (Fin n)) := ⟨fun e => code ({j | j ∈ e} : Finset (Fin n))⟩
scoped instance {β : Ring → Type} [∀ c, Data (β c)] : Data ((c : Ring) → β c) := ⟨fun g => code (g .key, g .wide, g .lane, g .word)⟩
scoped instance : Data Mask := ⟨fun | .input i => code (0, i) | .level l m => code (1, l, m) | .last => code (2, ())⟩
variable [Data W] [Data K]
scoped instance : Data (Lin W K) := ⟨fun a => code (a.const, a.terms)⟩
scoped instance : Data (Row W K) := ⟨fun q => code (q.prods, q.rest)⟩
scoped instance : Data (Sheet W K) := ⟨fun x => code (x.inner, x.small, x.rows, x.blocks)⟩
end General

/-! ## Items, views and labels -/
scoped instance : Data Item := ⟨fun | .attempt a => code (0, a) | .kit a => code (1, a) | .coin a => code (2, a)⟩
scoped instance : Data Position := ⟨fun x => code (x.attempt, x.commit, x.kit)⟩
scoped instance : Data (Listing p) := ⟨fun l => code (l.signers, l.msg, l.coin, l.positions)⟩
scoped instance : Data (View p) := ⟨fun v => code (v.list, v.toss, v.steps)⟩
scoped instance : Data (Label p) := ⟨fun | .commit a => code (0, a) | .list l => code (1, l) | .step v => code (2, v)⟩
/-- The ideal Commit has no code of its own. -/
scoped instance : Data (Call p) := ⟨fun
  | .key => code (0, ()) | .nonce a k => code (1, a, k) | .kit κ k => code (2, κ, k) | .coin n => code (3, n) | .commit a _ => code (4, a)
  | .plus κ l i => code (5, κ, l, i) | .hold j y => code (6, j, y) | .take j a w => code (7, j, a, w) | .list j l => code (8, j, l)
  | .step j n t r m => code (9, j, n, t, r, m) | .ask n => code (10, n) | .reclaim j n i => code (11, j, n, i) | .close j n => code (12, j, n)
  | .spend j y => code (13, j, y) | .restart j => code (14, j)⟩

/-! ## Oracles and moves of `Parties` -/
variable {X : Firm p} [X.Letters]
scoped instance : Data X.R.K := ⟨fun x => .num (Letters.K x)⟩
scoped instance : Data X.R.L := ⟨fun x => .num (Letters.L x)⟩
scoped instance : Data X.R.R₁ := ⟨fun x => .num (Letters.R₁ x)⟩
scoped instance : Data X.R.R₂ := ⟨fun x => .num (Letters.R₂ x)⟩
scoped instance : Data X.R.Slot := ⟨fun x => .num (Letters.slot x)⟩
scoped instance : Data X.F := ⟨fun x => .num (Letters.F x)⟩
set_option synthInstance.maxSize 2048
/-- The moves of centres are left out. -/
scoped instance : Data (Named X.R) :=
  ⟨fun m => code (m.slot, m.s₁, m.gram, m.x₁, m.x₂, m.μ₀, m.μ, m.second, m.mask, m.bit, m.seed, m.guard, m.toss, m.gate)⟩
scoped instance : Data (Wire.Hash X.R) := ⟨fun | .body v i j k => code (0, v, i, j, k) | .lock v i j k => code (1, v, i, j, k)⟩
scoped instance : Data (Table X.R) := ⟨fun | .hash z => code (0, z) | .pads l => code (1, l) | .coinKeys n => code (2, n) | .kitKeys κ => code (3, κ)⟩
scoped instance : Data X.Early := ⟨fun
  | .noise a j η c => code (0, a, j, η, c) | .pad a e k => code (1, a, e, k) | .leaf a j s m => code (2, a, j, s, m) | .root b j l => code (3, b, j, l)
  | .blend a K s => code (4, a, K, s)⟩
scoped instance : Data X.Keyed := ⟨fun | .chain k => code (0, k) | .seed b k => code (1, b, k)⟩
scoped instance : Data X.Dispute := ⟨fun d => code (d.view, d.chals, d.height, d.dl)⟩
scoped instance : Data X.Late := ⟨fun
  | .tag v i j k => code (0, v, i, j, k) | .lanes v i s => code (1, v, i, s) | .weights d => code (2, d) | .known l => code (3, l)⟩
scoped instance : Data X.Fore := ⟨fun | .sums a K s y => code (0, a, K, s, y) | .keys a y => code (1, a, y)⟩
scoped instance : Data X.Aft := ⟨fun | .lanes v i c s y => code (0, v, i, c, s, y) | .row d mine ψ => code (1, d, mine, ψ)⟩
scoped instance : Data X.Step := ⟨fun
  | .hash z => code (0, z) | .ask z => code (1, z) | .masks d => code (2, d) | .pads l e => code (3, l, e) | .probe v i j k => code (4, v, i, j, k)
  | .call x _ => code (5, x) | .show j n i k => code (6, j, n, i, k) | .dispute j n h dl ch => code (7, j, n, h, dl, ch) | .sign j n l => code (8, j, n, l)
  | .pair j l d ψ ψ' => code (9, j, l, d, ψ, ψ') | .lanes j n i k s => code (10, j, n, i, k, s) | .places j n i k => code (11, j, n, i, k)
  | .dismiss j n => code (12, j, n) | .judge j c => code (13, j, c)⟩
scoped instance : Data X.Move := ⟨fun
  | .ask z => code (0, z) | .keys a => code (1, a) | .name y m n => code (2, y, m, n) | .spoil b => code (3, b) | .shown y => code (4, y)
  | .lock j b => code (5, j, b) | .ready j b => code (6, j, b) | .pass j b K => code (7, j, b, K) | .hold j y => code (8, j, y)
  | .commit j a => code (9, j, a) | .audit j a => code (10, j, a) | .sums j a s => code (11, j, a, s) | .single j a => code (12, j, a)
  | .dismiss j b => code (13, j, b) | .judge j c => code (14, j, c) | .late x => code (15, x)⟩
scoped instance : Data X.Sources := ⟨fun s => code (s.items, s.disputes)⟩

/-! ## Wires -/
scoped instance : Data X.KeyWire := ⟨fun
  | .toss n b => code (0, n, b) | .gate n g => code (1, n, g) | .blind n g b => code (2, n, g, b) | .seed κ g b => code (3, κ, g, b)
  | .bit κ c => code (4, κ, c) | .owner a o => code (5, a, o) | .pair e => code (6, e) | .mask d e j => code (7, d, e, j)⟩
scoped instance : Data X.WideWire := ⟨fun
  | .second a i => code (0, a, i) | .gram i => code (1, i) | .sum κ => code (2, κ) | .guard κ g => code (3, κ, g) | .shade κ g => code (4, κ, g)
  | .mask d e j => code (5, d, e, j)⟩
scoped instance : Data (LaneWire p) := ⟨fun | .zero a i => code (0, a, i) | .lane a i => code (1, a, i) | .key s i => code (2, s, i)⟩
scoped instance : Data WordWire := ⟨fun | .first a i => code (0, a, i) | .second a i => code (1, a, i)⟩
scoped instance (c : Ring) : Data (X.WireOf c) := match c with | .key | .wide | .lane | .word => inferInstance
variable {Y : X.Ledger} [Y.Letters]
scoped instance : Data Y.Λ := ⟨fun x => .num (Ledger.Letters.Λ x)⟩
scoped instance : Data Y.Dg := ⟨fun x => .num (Ledger.Letters.Dg x)⟩
scoped instance : Data Y.Sm := ⟨fun x => .num (Ledger.Letters.Sm x)⟩
scoped instance : Data Y.Γ.Sig := ⟨fun x => .num (Ledger.Letters.Sig x)⟩
scoped instance (c : Ring) : Data (Y.carrier c) := match c with | .key | .wide | .lane | .word => inferInstance

/-! ## Rules for free wires -/
variable (X) in
/-- A number that the key, the pair keys, the secrets of an item or the masks of sketches in a dispute hold. An element of a ring is read as its number. -/
inductive Cell
  | key₁ (i : Fin (5 * 256)) | key₂ (i : Fin (6 * 256)) | nonce₁ (a : Name) (i : Fin (5 * 256)) | nonce₂ (a : Name) (i : Fin (6 * 256))
  | cover (a : Name) (i : Fin 256) | mask (a : Name) (i : Fin (5 * 256)) | kit (κ : Name) (i : Fin 4) | coin (n : Name) (i : Fin 64)
  | coinKey (n : Name) (g : p.Party) (i : Fin 3) | kitKey (κ : Name) (g : p.Party) (i : Fin 4) | owner (a : Name) (o : Owner p) | pair (e : Sym2 p.Party)
  | sketch (d : X.Dispute) (e : Sym2 p.Party) (b : Bool)
def Cell.read (W : X.World) : Cell X → ℤ
  | key₁ i => (W.key.map (·.2.1 i)).getD 0 | key₂ i => (W.key.map (·.2.2 i)).getD 0 | nonce₁ a i => (W.nonce a).1 i | nonce₂ a i => (W.nonce a).2 i
  | cover a i => ((W.vault.nonces a).hidden i).val | mask a i => ((W.vault.nonces a).mask i).val
  | kit κ i => let k := W.vault.kits κ; (![k.hidden.1.val, k.hidden.2.val, k.coin.1, k.coin.2] i : ℕ) | coin n i => (W.vault.coins n i).val
  | coinKey n g i => let k := W.coin n g; Letters.K (![k.1, k.2.1, k.2.2] i)
  | kitKey κ g i => let k := W.kit κ g; (![Letters.K k.1.1, Letters.K k.1.2, Letters.L k.2.1, Letters.L k.2.2] i : ℕ)
  | owner a o => Letters.K (W.keys a o) | pair e => Letters.K (W.pair e)
  | sketch d e b => (if b then Letters.L (W.masks d e).2 else Letters.K (W.masks d e).1 : ℕ)
scoped instance : Data (Cell X) := ⟨fun
  | .key₁ i => code (0, i) | .key₂ i => code (1, i) | .nonce₁ a i => code (2, a, i) | .nonce₂ a i => code (3, a, i) | .cover a i => code (4, a, i)
  | .mask a i => code (5, a, i) | .kit κ i => code (6, κ, i) | .coin n i => code (7, n, i) | .coinKey n g i => code (8, n, g, i)
  | .kitKey κ g i => code (9, κ, g, i) | .owner a o => code (10, a, o) | .pair e => code (11, e) | .sketch d e b => code (12, d, e, b)⟩
/-- A rule: a term in whole numbers and cells, written out as a tree. It has no loop and no power. -/
inductive Rule (α : Type) | num (n : ℤ) | cell (y : α) | add (a b : Rule α) | mul (a b : Rule α) | div (a b : Rule α) | mod (a b : Rule α)
namespace Rule
variable {α : Type}
def eval (u : α → ℤ) : Rule α → ℤ
  | num n => n | cell y => u y | add a b => a.eval u + b.eval u | mul a b => a.eval u * b.eval u | div a b => a.eval u / b.eval u | mod a b => a.eval u % b.eval u
def cells : Rule α → List α | num _ => [] | cell y => [y] | add a b | mul a b | div a b | mod a b => a.cells ++ b.cells
def tree [Data α] : Rule α → Val
  | num n => code (0, n) | cell y => code (1, y) | add a b => .pair (.num 2) (.pair a.tree b.tree) | mul a b => .pair (.num 3) (.pair a.tree b.tree)
  | div a b => .pair (.num 4) (.pair a.tree b.tree) | mod a b => .pair (.num 5) (.pair a.tree b.tree)
end Rule
scoped instance {α : Type} [Data α] : Data (Rule α) := ⟨Rule.tree⟩
/-- The code is one to one. -/
abbrev OneToOne (α : Type) [Data α] : Prop := Injective (code : α → Val)
end Coded
open Coded Firm

/-- **These keys of tables below accounts have one-to-one codes:** the inputs of the oracles of `Parties` beside `H`, the statements that parties have told, labels, views, items, places of tags,
inputs of the oracle for shifts and bare moves. So do wires, and their order is strict. The keys of other records, such as signed sketches, are built from these parts and are not listed. -/
def CodedKeys : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters],
  OneToOne (Table X.R) ∧ OneToOne X.After ∧ OneToOne X.Ahead ∧ OneToOne (X.Fore ⊕ X.Aft) ∧ OneToOne (Label p) ∧ OneToOne (View p) ∧ OneToOne Item ∧
  OneToOne (Firm.Spot p) ∧ OneToOne (Toss × Listing p × ℕ) ∧ (∀ x y : X.Move, Bare x → Bare y → code x = code y → x = y) ∧
  (∀ c, Injective (rank (W := X.WireOf c))) ∧ ∀ v, (number v).size ≤ 2 * v.size + 1
/-- **A rule reads its cells alone,** it has no more cells than its code has bits, and its value is no longer than its code times the longest cell. -/
def CodedRules : Prop := ∀ (α : Type) [Data α] (r : Rule α) (u u' : α → ℤ), ((∀ y ∈ r.cells, u y = u' y) → r.eval u = r.eval u') ∧
  r.cells.length ≤ (code r).size ∧ ∀ b, 1 ≤ b → (∀ y ∈ r.cells, (u y).natAbs.size ≤ b) → (r.eval u).natAbs.size ≤ (code r).size * b

end RobustTables
