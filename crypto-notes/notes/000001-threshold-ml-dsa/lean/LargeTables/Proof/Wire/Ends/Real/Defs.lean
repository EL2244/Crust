import LargeTables.Proof.Wire.Ends.Kept
import MoulinCores.Proof.Cells

/-! # From the game to the caller beside the real board: cells, hosts and the relation -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares)
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-- The cells of the board, and the noise of a party at an attempt, named with its shares. -/
abbrev X := Cell R ⊕ Name × p.Party × Shares
abbrev XVal : X R → Type := Two Cell.Val fun _ => Pair
variable {R} in
def xlaw (ν : Shares → PMF Pair) : (x : X R) → PMF (XVal R x) | .inl c => c.law | .inr y => ν y.2.2
abbrev OnX := Prog (X R) (XVal R)
variable {R} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
def up {α : Type} (c : OnCells R α) : OnX R α := c.via fun z => call (R := XVal R) (.inl z)
def noiseCell (a : Name) (j : p.Party) (h : Shares) : OnX R Pair := call (R := XVal R) (.inr (a, j, h))
/-- Code of the game on cells, under g. -/
def toCells {α : Type} (q : With R Bytes (fun _ => Out) α) : OnCells R α := q.via fun | .inl z => pure (g z) | .inr z => cell (.table z)
/-- The values of the first pass, from cells. -/
def drawnAt : Item → OnCells R (Named.Drawn R)
  | .attempt a => (·, 0) <$> cell (.blind a) | .kit κ => (0, ·) <$> cell (.cover κ) | .coin _ => pure 0
/-- The shares of l at an attempt, from its wires. -/
def sharesAt (s : Stock R) (a : Name) (l : p.Party) : Shares := ((s.wires (.attempt a)).map fun w => (w l {}).shares l a).getD (fun _ => none, fun _ => none)
/-- The game on cells. If early holds, the first Commit on an attempt reads the noise of all honest parties. -/
def onX (early : Bool) : (x : Bytes ⊕ Turn R) → Stock R → OnX R (Two (fun _ => Out) Turn.Reply x × Stock R)
  | .inl z, s => pure (g z, s)
  | .inr (.hold j y), s => let y := y.fixed
    if Tested C s.desk.book s.shared (s.wires y.item = none) j y then do
      let w ← (s.wires y.item).elim (y.learn C' key.2 s.vault <$> up (drawnAt y.item)) pure
      pure ((), { s with
        wires := update s.wires y.item (some w)
        desk := { s.desk with book := still C Q s.desk.book (.hold j y.item), mine := update s.desk.mine j (w j (s.desk.mine j)) } })
    else pure ((), s)
  | .inr (.move (.commit j a)), s => if s.desk.Waits Q j a then do
      let _ : p.Party → Pair ← if early ∧ a ∉ s.desk.book.committed then each p.N fun l => if l ∈ C then pure 0 else noiseCell a l (sharesAt s a l) else pure 0
      let y ← noiseCell a j ((s.desk.mine j).shares j a)
      (fun u => (some u, { s with desk := s.desk.commits j a })) <$> up (toCells g ((s.desk.mine j).send C j [] s.desk.matrix y (.commit a)))
    else pure (none, s)
  | .inr x, s => up (toCells g (turn C Q C' ν key x s))
/-- A caller of the operations under the first host. -/
def runOps {α : Type} (q : Ops R α) : OnCells R α := q.via fun x => Prod.fst <$> first C C' x {}
/-- The caller beside the real board. If early holds, the first pass on an item reads its cell. -/
def besideReal (early : Bool) (x : Bytes ⊕ Turn R) (u : State R × Rec R × Mem R) : OnCells R (Two (fun _ => Out) Turn.Reply x × State R × Rec R × Mem R) := do
  match x with
    | .inr (.hold j y) => if early ∧ Tested C u.1.desk.book u.1.shared (u.1.named y.fixed.item = none) j y.fixed ∧ u.1.named y.fixed.item = none then
        (fun _ => ()) <$> drawnAt y.fixed.item else pure ()
    | _ => pure ()
  (fun r => (r.1.1, r.1.2, r.2)) <$> runOps C C' ((outerHost g C C' Q ν key x u.1).serve (realO C C') u.2)

/-- The vault as the first pass on an item saw it. -/
def cutVault (seen : Set Item) (V : Vault p) : Vault p := { V with nonces := cutNonces seen V.nonces, kits := cutKits seen V.kits }
/-- The points of one item. -/
def item (y : Item) (m : Mine R) : Mine R := only (· = y) { m with key := {} }
/-- The table holds the values d of the item. -/
def Holds (T : Cells R) : Item → Named.Drawn R → Prop
  | .attempt a, d => T (.blind a) = some d.1 | .kit κ, d => T (.cover κ) = some d.2 | .coin _, _ => True
/-- The points of the game, against the state of the caller and the cells. -/
structure Points (t : Stock R) (s : State R) (T : Cells R) : Prop where
  unnamed : ∀ y, s.named y = none → t.wires y = none ∧ (∀ a, y = .attempt a → T (.blind a) = none) ∧ ∀ κ, y = .kit κ → T (.cover κ) = none
  named : ∀ y m seen, s.named y = some (m, seen) → ∃ d, Holds T y d ∧ t.wires y = some (m.learn C' key.2 (cutVault seen s.vault) d) ∧
    ∀ j, s.desk.book.mark j y ≠ none → item y (t.desk.mine j) = item y (m.learn C' key.2 (cutVault seen s.vault) d j {})
  key : s.shared → ∃ y, ∀ j, (t.desk.mine j).key = keyPoints C' key.2 y j ∧ (s.desk.mine j).key = keyPoints C' 0 y j
/-- The relation between the game on cells and the caller. -/
structure Rel (l : Stock R × Tab (XVal R)) (r : (State R × Rec R × Mem R) × Cells R) : Prop where
  inv : Inv g C C' key r.1.1 r.1.2.1
  set : r.1.2.2.set = fun _ => none
  (book : l.1.desk.book = r.1.1.desk.book) (committed : l.1.desk.committed = r.1.1.desk.committed) (shifts : l.1.desk.shifts = r.1.1.desk.shifts)
  (vault : l.1.vault = r.1.1.vault) (shared : l.1.shared = r.1.1.shared)
  cells : ∀ c, l.2 (.inl c) = r.2 c
  points : Points C' key l.1 r.1.1 r.2
  noise : ∀ a l', (a ∈ l.1.desk.book.committed → l' ∉ C → l.2 (.inr (a, l', sharesAt l.1 a l')) = some (r.1.1.noise a l')) ∧
    (a ∉ l.1.desk.book.committed → ∀ h, l.2 (.inr (a, l', h)) = none)

/-! ## Equal laws on tables that hold known cells -/
def Grows (T T' : Cells R) : Prop := ∀ c v, T c = some v → T' c = some v
def Same {α : Type} (T : Cells R) (c c' : OnCells R α) : Prop := ∀ T', Grows T T' → lawWith (ro Cell.law) c T' = lawWith (ro Cell.law) c' T'

/-- **The messages of the game are those of the real board,** and so are tests and shares. -/
structure Messages : Prop where
  shares : ∀ (t : Stock R) s T, Kept g C C' key s → Points C' key t s T → t.vault = s.vault → ∀ a m seen, s.named (.attempt a) = some (m, seen) →
    ∃ u, Named.split C C' (m, seen) = some u ∧ (∀ l, sharesAt t a l = u.shares a s.vault.nonces l) ∧
      ∀ j, s.desk.book.mark j (.attempt a) ≠ none → (t.desk.mine j).shares j a = sharesAt t a j
  commit : ∀ (t : Stock R) s T (y : p.Party → Pair) B M j a, Kept g C C' key s → Points C' key t s T → s.desk.book.mark j (.attempt a) ≠ none →
    Same T ((·, M) <$> toCells g ((t.desk.mine j).send C j [] s.desk.matrix (y j) (.commit a)))
      ((fun u => (⟨.commit a, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j (.commit a) (s.commitJob y a) [] B M))
  send : ∀ (t : Stock R) s T B M j (l : Label p) (L : Listing p) chals, Kept g C C' key s → Points C' key t s T → (∀ y ∈ L.all, s.desk.book.mark j y ≠ none) →
    (l = .list L ∨ ∃ v, v.list = L ∧ L.positions ≠ [] ∧ L.positions.length ≤ 16 ∧ (l = .number v ∨ l = .release v ∧ v.sent ≤ L.positions.length)) →
    Same T ((·, M) <$> toCells g ((t.desk.mine j).send C j chals s.desk.matrix 0 l))
      ((fun u => (⟨l, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j l (s.listJob key L) chals B M))
  test : ∀ (t : Stock R) s T j (v : View p) π chals, Kept g C C' key s → Points C' key t s T → (∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) →
    Same T (toCells g (π.holds C v j ((t.desk.mine j).numbers chals v))) (Probe.check C C' (.keeper j v π (s.listJob key v.list) chals))
def PartMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) g key, Fine (R := R) C C' → Messages (R := R) g C C' key

end LargeTables.Wire.Ends.Real
