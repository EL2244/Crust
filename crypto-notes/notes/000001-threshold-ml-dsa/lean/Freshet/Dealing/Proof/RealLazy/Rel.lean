import Freshet.Dealing.Proof.Plan
import Freshet.Dealing.Proof.RealLazy.Tools
/-! # The relation between the real run and the lazy run

The real game reads all of an honest dealer's values at its deal. The lazy game draws them at first use. Between them
stands the *eager* game (`RealLazy.Games`): the lazy game, whose honest deal reads the dealer's hidden points at once. This
file writes the relation that a coupling of the real and the eager game keeps until the eager run is *bad*.

* The oracles that both games read from their tables (*shared* points) hold the same values.
* For each honest deal there is a record (`Rec`) of the dealer's coins, lots, salts and what it sent: the real table holds
  the dealer's reads (`RealHas`), and the eager table holds its hidden values, of which the eager game has drawn some
  (`EagerHas`).
* The points that the lazy game serves from its own table hold the real table's values, except the *pending* ones: the
  points named by a hidden value that the eager game has not yet written, and the roots of honest links at their salts.
* The eager run is bad once it wrote over a value, or read a pending point.
* The two states of the preparation differ only in what honest parties hold from honest dealers (`State.reHold`). -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-! ## Kinds of points -/
/-- The coins of a dealer. -/
def Point.isCoins : Point G → Bool | .coins .. => true | _ => false
/-- The root of a link between two honest parties. -/
def Point.isLink : Point G → Bool | .root _ i l .. => decide (i ∉ G.C ∧ l ∉ G.C) | _ => false
/-- The points that the two games do not read from one table: coins and the lazy game's own points. -/
def Point.unshared (z : Point G) : Bool := z.isCoins || decide z.Own

/-! ## States that differ in honest holdings -/
/-- The process with its holding from each honest dealer `i` replaced by `h i`. -/
def Process.reHold (p : Process G) (h : Party G → Holding G) : Process G :=
  { p with got := fun i => if i ∉ G.C then (p.got i).map fun t => (t.1, t.2.1, h i, t.2.2.2) else p.got i }
/-- The state with each holding of party `l` from honest dealer `i` in session `κ` replaced by `H κ l i`. -/
def State.reHold (s : State G) (H : Fin G.U → Party G → Party G → Holding G) : State G :=
  { s with proc := fun κ l => (s.proc κ l).reHold (H κ l) }

namespace RealLazy
/-- The table of the oracles. -/
abbrev Tb (G : Setting) := Tab (Point.Ans (G := G))
/-- The oracles, drawn as they are read. -/
abbrev orc : (z : Point G) → Tb G → PMF (z.Ans × Tb G) := ro Point.law
/-- A state of the lazy game with its table of oracles. -/
abbrev ET (G : Setting) := LState G × Tb G
/-- A program of the lazy game, run on a state and a table. -/
def run {α : Type} (m : LM G α) (t : ET G) : PMF (α × ET G) :=
  (lawWith orc (m t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## The record of an honest deal -/
/-- An honest dealer's coins, the bits and openings of its lots, the salts of its links, and what it sent. -/
structure Rec (G : Setting) where
  (c : Coins G) (y : Lot G → G.Bits × Op) (salt : Party G → Fin 32 → Fin 256) (snt : Sent G)
/-- Party `l`'s holding from an honest dealer with coins `c` and lots `y`. -/
def fullHold (c : Coins G) (y : Lot G → G.Bits × Op) (l : Party G) : Holding G :=
  ⟨fun a => poly (c.seed a).1 (c.seed a).2 l, fun a => if a.val < G.ks then poly (y a).2 (c.opCoef a) l else 0,
    poly c.master.1 c.master.2 l, fun v k => Locks.evalRow (c.rows v k) (G.x l),
    fun a => Packed.share (modq (G.shape a (y a).1).1) (c.extra a) l, []⟩
/-- The real table holds every read of dealer `i`'s deal in session `κ`, and they give what it sent. -/
structure RealHas (A : Mat) (T : Tb G) (κ : Fin G.U) (i : Party G) (ρ : Rec G) : Prop where
  coins : T (.coins κ i) = some ρ.c
  draw : ∀ b, T (.draw (κ, i, b) (ρ.c.seed b).1) = some (ρ.y b)
  commit : ∀ b, T (.commit (κ, i, b) (ρ.y b).2) =
    some (ρ.snt.cm b, ρ.snt.bodies b - RangeKeys.content (G := G.toSetting) A b (G.shape b (ρ.y b).1))
  list : ∀ b : Lot G, ¬ b.val < G.ks → T (.list κ i ρ.c.master.1 b) = some (ρ.snt.listed b - (ρ.y b).2)
  unlisted : ∀ b : Lot G, b.val < G.ks → ρ.snt.listed b = 0
  salt : ∀ j, T (.salt κ i j) = some (ρ.salt j)
  root : ∀ j, T (.root κ i j (ρ.salt j) (fullHold ρ.c ρ.y j) (ρ.c.maskAt j)) = some (ρ.snt.roots j)
  header : T (.header κ i ρ.snt.cm ρ.snt.bodies (ρ.snt.listed, []) ρ.snt.roots) = some ρ.snt.hd
  weights : T (.weights κ i ρ.snt.hd) = some ρ.snt.w
  held : ∀ j : G.C, ρ.snt.held j = fullHold ρ.c ρ.y j
  masks : ∀ j : G.C, ρ.snt.masks j = ρ.c.maskAt j
  scores : ∀ j, ρ.snt.scores j = (fullHold ρ.c ρ.y j).scores ρ.snt.w (ρ.c.maskAt j)
/-- The eager table holds dealer `i`'s hidden values at their points, and what the eager game drew of them is theirs. -/
structure EagerHas (t : ET G) (κ : Fin G.U) (i : Party G) (ρ : Rec G) : Prop where
  lot : ∀ b, t.2 (.draw (κ, i, b) 0) = some (ρ.y b)
  seed : ∀ b, t.2 (.list κ i 0 b) = some (ρ.c.seed b).1
  master : ∀ h : 0 < G.Λ, t.2 (.list κ i 1 ⟨0, h⟩) = some ρ.c.master.1
  rows : ∃ c', t.2 (.coins κ i) = some c' ∧ ∀ v k, c'.rows v k 0 = ρ.c.rows v k 0
  lots : ∀ b y, t.1.lots κ i b = some y → y = ρ.y b
  seeds : ∀ b σ, t.1.seeds κ i b = some σ → σ = (ρ.c.seed b).1
  masters : ∀ m, t.1.masters κ i = some m → m = ρ.c.master.1
  drawnRows : ∀ r, t.1.rows κ i = some r → r = ρ.c.rows
/-- Before its deal, a dealer's coins and hidden points are unread, and nothing of it is drawn. -/
structure Unused (T : Tb G) (t : ET G) (κ : Fin G.U) (i : Party G) : Prop where
  coins : T (.coins κ i) = none
  lot : ∀ b, t.2 (.draw (κ, i, b) 0) = none
  seed : ∀ b, t.2 (.list κ i 0 b) = none
  master : ∀ b, t.2 (.list κ i 1 b) = none
  rows : t.2 (.coins κ i) = none
  lots : ∀ b, t.1.lots κ i b = none
  seeds : ∀ b, t.1.seeds κ i b = none
  masters : t.1.masters κ i = none
  drawnRows : t.1.rows κ i = none

/-! ## Pending points and the bad state -/
/-- The points of the own table that an honest deal fixes in the real table and that the eager game has not written: a
lot's commitment at its opening, `G_draw` at its seed and `G(master, a)` at the master, until the value is drawn, and the
roots of a link between honest parties at the link's salt. -/
def Pending (t : ET G) : Point G → Prop
  | .commit (κ, i, b) op => i ∉ G.C ∧ t.1.sent κ i ≠ none ∧ t.1.lots κ i b = none ∧
      ∃ y, t.2 (.draw (κ, i, b) 0) = some y ∧ op = y.2
  | .draw (κ, i, b) σ => i ∉ G.C ∧ t.1.sent κ i ≠ none ∧ t.1.seeds κ i b = none ∧ t.2 (.list κ i 0 b) = some σ
  | .list κ i m b => i ∉ G.C ∧ t.1.sent κ i ≠ none ∧ ¬ b.val < G.ks ∧ t.1.masters κ i = none ∧
      ∃ h : 0 < G.Λ, t.2 (.list κ i 1 ⟨0, h⟩) = some m
  | .root κ i l s _ _ => i ∉ G.C ∧ l ∉ G.C ∧ t.1.sent κ i ≠ none ∧ t.2 (.salt κ i l) = some s
  | _ => False
/-- **The bad state**: a write met a value, or a pending point was read. (No value is given ahead in these runs.) -/
def Bad (t : ET G) : Prop :=
  (t.1.pre = fun _ => none) ∧ (t.1.clash = true ∨ ∃ z, Pending t z ∧ t.1.own z ≠ none)

/-- **The relation of the tables**, for the records `W` of honest deals. -/
structure RelE (A : Mat) (W : Fin G.U → Party G → Rec G) (T : Tb G) (t : ET G) : Prop where
  pre : t.1.pre = fun _ => none
  shared : ∀ z : Point G, z.unshared = false → T z = t.2 z
  own : ∀ z : Point G, z.Own → ¬ Pending t z → T z = t.1.own z
  dealt : ∀ κ i snt, t.1.sent κ i = some snt →
    i ∉ G.C ∧ snt = (W κ i).snt ∧ RealHas A T κ i (W κ i) ∧ EagerHas t κ i (W κ i)
  unused : ∀ κ i, i ∉ G.C → t.1.sent κ i = none → Unused T t κ i

/-! ## The states of the preparation -/
/-- What the preparation's steps keep: a deal that a party echoed counts dealers that it took, and a table is set under a
held plan whose supply its entries respect. -/
structure SInv (s : State G) : Prop where
  took : ∀ κ l d, (s.proc κ l).deal = some d → ∀ i ∈ d.counted, (s.proc κ l).got i ≠ none
  table : ∀ κ l tab entries, (s.proc κ l).table = some (tab, entries) →
    ∃ π, s.HoldsPlan κ l π ∧ Plan.Entries π entries
/-- In the real game, what a party took from an honest dealer is the dealer's full holding, after its deal. -/
def Got (W : Fin G.U → Party G → Rec G) (s : State G) : Prop :=
  ∀ κ l i x, i ∉ G.C → (s.proc κ l).got i = some x → s.dealt κ i ∧ x.2.2.1 = fullHold (W κ i).c (W κ i).y l
/-- The relation with its records. -/
structure RelW (A : Mat) (W : Fin G.U → Party G → Rec G) (u : State G × Tb G) (t : ET G) : Prop where
  tabs : RelE A W u.2 t
  state : ∃ H, t.1.s = u.1.reHold H
  dealt : ∀ κ i, u.1.dealt κ i ↔ t.1.sent κ i ≠ none
  inv : SInv u.1
  got : Got W u.1
/-- **The relation** between a state of the real game and a state of the eager game, with their tables. -/
def Rel (A : Mat) (u : State G × Tb G) (t : ET G) : Prop := ∃ W, RelW A W u t

/-! ## What a step of the lazy game keeps -/
/-- Two states of the lazy game that differ in the own table and the late hit alone. -/
structure Same (st st' : LState G) : Prop where
  (s : st'.s = st.s) (sent : st'.sent = st.sent) (lots : st'.lots = st.lots) (masters : st'.masters = st.masters)
  (rows : st'.rows = st.rows) (seeds : st'.seeds = st.seeds) (clash : st'.clash = st.clash) (pre : st'.pre = st.pre)
/-- What every step of the lazy game but a deal and an adversary's call keeps, on any run. -/
structure Ext (t t' : ET G) : Prop where
  grows : Grows t.2 t'.2
  pre : t'.1.pre = t.1.pre
  sent : t'.1.sent = t.1.sent
  dealt : t'.1.s.dealt = t.1.s.dealt
  links : ∀ z : Point G, z.isLink = true → t'.1.own z = t.1.own z
  bad : Bad t → Bad t'
/-- Each run of `m` ends in a state that extends its first. -/
def Steps {α : Type} (m : LM G α) : Prop := ∀ t, ∀ r ∈ (run m t).support, Ext t r.2

/-! ## What a step reads is drawn -/
def LotIn (st : LState G) (κ : Fin G.U) (e : Party G × Lot G) : Prop := st.sent κ e.1 ≠ none → st.lots κ e.1 e.2 ≠ none
def MasterIn (st : LState G) (κ : Fin G.U) (i : Party G) : Prop := st.sent κ i ≠ none → st.masters κ i ≠ none
def RowsIn (st : LState G) (κ : Fin G.U) : Prop := ∀ i, st.sent κ i ≠ none → st.rows κ i ≠ none
/-- The hidden values that request `x` to party `l` reads are drawn. -/
def Ready (st : LState G) (κ : Fin G.U) (l : Party G) : Ask G → Prop
  | .openKeys => ∀ π, st.s.HoldsPlan κ l π → ∀ k i, LotIn st κ (π.place (.inl k) i)
  | .openMasters => ∀ π, st.s.HoldsPlan κ l π → ∀ i ∈ π.deal.counted, MasterIn st κ i
  | .columns _ | .decode .. | .notarize .. => ∀ d, st.s.HoldsDeal κ l d → RowsIn st κ
  | .finalize v .. => (∀ d, st.s.HoldsDeal κ l d → RowsIn st κ) ∧ ∀ π, st.s.HoldsPlan κ l π →
      (∀ i, LotIn st κ (π.place (.inl (keyOf v)) i)) ∧ ∀ n : Fin G.V, n.val < π.size → ∀ i, LotIn st κ (π.place (.inr n) i)
  | _ => True
/-- The draws that the lazy game makes before it runs request `x` of the preparation's game. -/
def prep (κ : Fin G.U) (a : Rho × Mat) (l : Party G) : Ask G → LM G Unit
  | .openKeys | .key .. => do ensureSession κ; ensureKeysAll κ a
  | .openMasters => do
    ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a
    let st ← get
    match (st.s.proc κ l).plan with
    | some π =>
      if st.s.HoldsPlan κ l π then
        (List.finRange G.N).forM fun i => if i ∈ π.deal.counted ∧ i ∉ G.C then ensureMaster κ a.2 i else pure ()
      else pure ()
    | none => pure ()
  | .table .. | .finalize .. => do ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a
  | .columns _ | .decode .. | .notarize .. => ensureSession κ
  | _ => pure ()
/-- The requests that the lazy game runs by the preparation's own step: all but a deal, spares and the take of an honest
dealer. -/
def ByAct : Ask G → Prop | .deal | .spares => False | .take i => i ∈ G.C | _ => True
end RealLazy
end Freshet.Dealing
