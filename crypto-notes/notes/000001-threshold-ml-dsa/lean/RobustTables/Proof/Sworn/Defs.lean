import RobustTables.Statement.Sworn.Game
import RobustTables.Proof.Ahead.Pairs
import RobustTables.Proof.After.Eval
import RobustTables.Proof.After.TablesTurn

/-! # Accounts, signatures and pair keys: both games as code over all oracles, and under fixed functions -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-! ## Oracles -/
/-- The laws of the values of `H` and of the noise. -/
abbrev Laws := (Bytes → PMF Out) × (Shares → PMF Pair)
variable (Y C) in
/-- The laws of all oracles. -/
def laws (ν : Laws) : (z : Y.Oracle C) → PMF (Oracle.Val z)
  | .inl (.inl (.inl (.inl z))) => ν.1 z | .inl (.inl (.inl (.inr z))) => z.law | .inl (.inl (.inr z)) => z.law | .inl (.inr z) => z.law ν.2 | .inr z => z.law
/-- The law of a result under random oracles. -/
def drawn {α : Type} (ν : Laws) (c : Y.Code C α) : PMF α := lazy (laws Y C ν) c fun _ => none
variable (Y C) in
/-- Fixed functions in place of all oracles. -/
abbrev Fns := (z : Y.Oracle C) → Oracle.Val z
abbrev PairKeys (X : Firm p) := Sym2 p.Party → X.R.K
/-- The functions of the game below, the further ones, and the pair keys. -/
def low (g : Fns Y C) : All X := fun z => g (.inl z)
def more (g : Fns Y C) (z : Y.More C) : z.Val := g (.inr (.inl z))
def keysIn (g : Fns Y C) : PairKeys X := g (.inr (.inr ()))
/-- The pair keys `t` in place of the oracle. -/
def plant (t : PairKeys X) : (z : Y.Oracle C) → Y.Code C (Oracle.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => extra (.inl z)
  | .inl z => call (R := Oracle.Val) (.inl z)
/-- The oracles for the pads of the game below. -/
def IsPad (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) : Prop := ∃ l, z = .inl (.inl (.inr (.pads l))) ∨ z = .inl (.inr (.inl (.known l)))
/-- The functions of the real game and of the simulation agree, and the pads under the true pair keys are those of the game below. -/
structure Linked (g g' : Fns Y C) : Prop where
  base : ∀ z, ¬ IsPad z → low g z = low g' z
  keys : keysIn g = keysIn g'
  rest : ∀ z, (∀ l e k, z ≠ .pad l e k) → more g z = more g' z
  pad : ∀ l e k, more g (.pad l e k) = if k = keysIn g' e then After.pad C (wiresOf (low g')) (latesOf (low g')) l e else more g' (.pad l e k)

/-! ## The record of calls, and the bad events -/
variable (Y C) in
abbrev Note := List ((z : Y.More C) × z.Val)
/-- Steps of chains are not recorded. -/
def noted : (z : Y.More C) → z.Val → Note Y C → Note Y C
  | .step .., _, N => N
  | .name j c, v, N => ⟨.name j c, v⟩ :: N
  | .summary s, v, N => ⟨.summary s, v⟩ :: N
  | .sketch e d, v, N => ⟨.sketch e d, v⟩ :: N
  | .pad l e k, v, N => ⟨.pad l e k, v⟩ :: N
def noting : (z : Y.Inner C) → Note Y C → Prog (Y.Inner C) Inner.Val (Inner.Val z × Note Y C)
  | .inl z, N => (·, N) <$> call (R := Inner.Val) (.inl z)
  | .inr (.inl z), N => (fun v => (v, noted z v N)) <$> call (R := Inner.Val) (.inr (.inl z))
  | .inr (.inr u), N => (·, N) <$> call (R := Inner.Val) (.inr (.inr u))
def digestOf : (z : Y.More C) × z.Val → Option Y.Dg | ⟨.name .., v⟩ => some v | ⟨.sketch .., v⟩ => some v | _ => none
def summaryOf : (z : Y.More C) × z.Val → Option Y.Sm | ⟨.summary _, v⟩ => some v | _ => none
/-- Two inputs have one digest. -/
def Clash {D : Type} (f : (z : Y.More C) × z.Val → Option D) (N : Note Y C) : Prop := ∃ x ∈ N, ∃ y ∈ N, x.1 ≠ y.1 ∧ f x ≠ none ∧ f x = f y
/-- A call holds the key of an honest pair. -/
def Guess (t : PairKeys X) (N : Note Y C) : Prop := ∃ l e v, ⟨.pad l e (t e), v⟩ ∈ N ∧ ¬ Meets C e
def Bad (t : PairKeys X) (N : Note Y C) : Prop := Clash digestOf N ∨ Clash summaryOf N ∨ Guess t N
def Asked (g : Fns Y C) (N : Note Y C) (z : Y.More C) : Prop := ⟨z, more g z⟩ ∈ N

/-! ## The games as code -/
variable (Y C) in
abbrev Log := (Y.accounting C).Log
abbrev Keys (Y : X.Ledger) := Y.Γ.Book p.N
section Tower
variable {Q τ α : Type} {A : Q → Type} (ex : (z : Y.Extra C) → Prog Q A z.Val)
/-- The service that refuses forgeries. -/
def logged : (x : Q ⊕ Y.Γ.Call p.N) → Keys Y → Prog Q A (Two A (Scheme.Call.Reply Y.Γ p.N) x × Keys Y)
  | .inl z, b => (·, b) <$> call z
  | .inr x, b => Scheme.serve True x b
/-- The simulation of accounts, whose chains call `ex`. -/
abbrev feignedActs := Accounting.ideal (G := Y.accounting C) (Q := Q ⊕ Y.Γ.Call p.N) (R := Two A (Scheme.Call.Reply Y.Γ p.N))
  fun r g e => lift (ex (.inl (.step r g e)))
/-- Code with signatures and accounts, as code without them. -/
def lowered (c : Y.Over C Q A α) (L : Log Y C) (b : Keys Y) : Prog Q A ((α × Log Y C) × Keys Y) := (c.serve (feignedActs ex) L).serve logged b
/-- The same as a host over the host `H`. -/
def tower (H : (z : Q) → τ → PMF (A z × τ)) := under (under H (logged (Y := Y))) (feignedActs ex)
end Tower
variable (C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The real game with logged signatures and simulated accounts. A foul counts as a win. -/
def realRun {α : Type} (A : Y.Player C α) (test : X.Look α) : Y.Code C Prop := do
  let b ← sample (Y.Γ.start p.N)
  let r ← lowered extra (A.serve (host C' Q key) (({}, {}, {}), {})) .start b
  (r.1.2.foul ∨ ·) <$> routed (test r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2.1.toCore r.1.1.2.1.2.2)
/-- The simulator before its own oracles are closed. -/
def core {α : Type} (A : Y.Player C α) : Prog (Y.Inner C) Inner.Val α := do
  let b ← sample (Y.Γ.start p.N)
  let r ← lowered (own (V := Extra.Val)) (A.serve (feigned' C') (({}, ∅, False), {})) .start b
  pure r.1.1.1
/-- The game below, beside the further oracles. -/
def playing : (z : Y.Inner C) → X.State → Y.Code C (Inner.Val z × X.State)
  | .inl (.inl z), s => (·, s) <$> call (R := Oracle.Val) (.inl (.inl (.inl (.inl z))))
  | .inl (.inr x), s => lift (move C C' Q key x s)
  | .inr z, s => (·, s) <$> extra z
/-- The simulator in the game below, with the record of its calls. -/
def simRun {α : Type} (A : Y.Player C α) (test : X.Look α) : Y.Code C (Prop × Note Y C) := do
  let r ← ((core C' A).serve noting []).serve (playing C' Q key) ({}, {}, {})
  (·, r.1.2) <$> lift (test r.1.1 r.2.1 r.2.2.1.toCore r.2.2.2)

/-! ## The games under fixed functions -/
variable (Y C) in
abbrev Left := (X.State × Y.Oath C) × Log Y C × Keys Y × Unit
variable (Y C) in
abbrev Right := ((X.Front × Set Item × Prop) × Y.Oath C) × Log Y C × Keys Y × Note Y C × X.State × Unit
variable (g : Fns Y C)
def left : (x : Bytes ⊕ Y.Deed C) → Left Y C → PMF (Two (fun _ => Out) Deed.Reply x × Left Y C) := under (tower extra (byFun g)) (host C' Q key)
/-- The host of the calls of the simulator. -/
def inner : (z : Y.Inner C) → Note Y C × X.State × Unit → PMF (Inner.Val z × Note Y C × X.State × Unit) :=
  under (under (byFun g) (playing C' Q key)) noting
def right : (x : Bytes ⊕ Y.Deed C) → Right Y C → PMF (Two (fun _ => Out) Deed.Reply x × Right Y C) :=
  under (tower (own (V := Extra.Val)) (inner C' Q key g)) (feigned' C')

/-! ## Values -/
variable (a : All X) (t : PairKeys X)
/-- The true values of the wires of the sources. -/
def worldOf (F : X.Front) (V : Vault p) (src : X.Sources) (side : X.Side) : X.World :=
  let o : Values X.R := values key V
  { named F src side with
    values :=
      { s₁ := o.s₁, gram := o.gram, μ n := if .attempt n ∈ src.items then o.μ n else 0, toss n := if .coin n ∈ src.items then o.toss n else 0
        second n := if .attempt n ∈ src.items then o.second n else 0, mask n := if .kit n ∈ src.items then o.mask n else 0
        bit n := if .kit n ∈ src.items then o.bit n else 0 }
    nonce n := if .attempt n ∈ src.items then (V.nonces n).x else 0
    coin n := if .coin n ∈ src.items then wiresOf a (.coinKeys n) else 0
    kit n := if .kit n ∈ src.items then wiresOf a (.kitKeys n) else 0
    keys n := if .attempt n ∈ src.items then a (.inr (.inr n)) else 0
    pair := t
    masks d := if d ∈ src.disputes then latesOf a (.inr d) else 0
    key := some key
    vault :=
      { nonces n := if .attempt n ∈ src.items then V.nonces n else ({} : Vault p).nonces n
        kits n := if .kit n ∈ src.items then V.kits n else ({} : Vault p).kits n, coins n := if .coin n ∈ src.items then V.coins n else 0 } }
/-- What the simulator holds of them. -/
def falseOf (C : Finset p.Party) (F : X.Front) (src : X.Sources) (side : X.Side) : X.World :=
  { named F src side with
    pair e := if Meets C e then t e else 0
    masks d := if d ∈ src.disputes then fun e => if Meets C e then latesOf a (.inr d) e else 0 else 0 }
variable (Y) in
/-- The statement for a claim. -/
def statementOf (F : X.Front) (j : p.Party) : X.Fore ⊕ X.Aft → Y.Statement
  | .inl (.sums n K s y) => onSums n (a (.inr (.inl (.blend n K s)))) y
  | .inl (.keys n y) => onKeys n y
  | .inr (.lanes v i c s y) => onLanes (position v i).attempt c (latesOf a (.inl (.lanes v i s))) y
  | .inr (.row d mine ψ) => onRow (fun κ => (F.at' (some (.kit κ))).slot) j d (latesOf a (.inl (.weights d))) mine ψ
variable (Y) in
/-- The points of holder `l`. -/
abbrev handOf (W : X.World) (l : p.Party) := W.hand C' Y.away Y.toWords l
/-- The party has sent the values of the claim. -/
def Told (s : X.State) (j : p.Party) (c : X.Fore ⊕ X.Aft) : Prop := c.elim (· ∈ s.1.told j) (· ∈ s.2.1.told j)
/-- The key and the items of the sources are named. -/
def Named (F : X.Front) (src : X.Sources) : Prop := F.names none ≠ none ∧ ∀ y ∈ src.items, F.names (some y) ≠ none

/-! ## Invariants -/
/-- The state without the record of ideal signatures. -/
def unsign (s : X.State) : X.State := (s.1, { s.2.1 with signed := ∅ }, s.2.2)
variable (C) in
/-- What holds of the game below. -/
structure Kept (s : X.State) : Prop where
  whole : Pairs.Whole C C' key a s
  first : ∀ j b, s.1.stage j b = .fresh ∨ s.1.stage j b = .gone ∨ s.1.names none ≠ none
  desk : ∀ y m, s.2.1.desk.named y = some m → s.1.names y = some m
  trim : ∀ y m, s.1.names y = some m → Residues m
  fore : ∀ j, ∀ c ∈ s.1.told j, s.1.names none ≠ none
  seen : ∀ j n o, s.2.1.seen j n = some o → Regular o.view
  rows : ∀ j d mine ψ, .row d mine ψ ∈ s.2.1.told j → Regular d.view ∧ s.2.1.answered j d.view.list.coin = some (d, ψ)
/-- Named sources keep their wires. -/
def Stays (s s' : X.State) : Prop :=
  ∀ src, Named s.1 src → Named s'.1 src ∧ ∀ t side, worldOf key a t s'.1 s'.2.2 src side = worldOf key a t s.1 s.2.2 src side
/-- The simulator follows names, points, made items and the key. -/
def Tracks (u : X.Front × Set Item × Prop) (s : X.State) : Prop :=
  u.1.names = s.1.names ∧ u.1.points = s.1.points ∧ u.2.1 = s.2.1.desk.book.made ∧ (u.2.2 ↔ s.2.1.desk.book.key ≠ none)
/-- What holds of signatures and accounts. -/
structure Books (s : X.State) (O : Y.Oath C) (L : Log Y C) (b : Keys Y) (N : Note Y C) : Prop where
  fair : ¬ L.foul
  shown : ∀ j ∈ b.shown, j ∈ C
  signed : ∀ j m, (j, m) ∈ b.signed →
    (∃ src st S t k, let z : Y.Summary C := ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩
      m = Y.code (.summary j (more g (.summary z))) ∧ Asked g N (.summary z) ∧ O.fixed = some k ∧ Named s.1 src ∧
      L.proved j st = some (S, fun l => withKnown k.2 j st S l (handOf Y C' (worldOf key (low g) (keysIn g) s.1 s.2.2 src k.1) l), some t)) ∨
    ∃ l d, m = Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d s(j, l))) ∧ Asked g N (.sketch s(j, l) d)
  proved : ∀ j st, L.proved j st ≠ none → ∃ c, O.proved j c ≠ none ∧ Asked g N (.name j c) ∧ more g (.name j c) = st
  first : ∀ j sm y, L.first j sm = some y → ∃ z k, z.prover = j ∧ Asked g N (.summary z) ∧ more g (.summary z) = sm ∧ O.fixed = some k ∧
    Named s.1 z.sources ∧ y = z.points C' k.2 (worldOf key (low g) (keysIn g) s.1 s.2.2 z.sources k.1) sm
/-- The two games hold one record. Here `g` gives the functions of the simulation. -/
structure Tied (l : Left Y C) (r : Right Y C) : Prop where
  state : l.1.1 = unsign r.2.2.2.2.1
  oath : l.1.2 = r.1.2
  said : l.2.1.said = r.2.1.said
  book : l.2.2.1 = r.2.2.1
  tracks : Tracks r.1.1 r.2.2.2.2.1
  kept : Kept C C' key (low g) r.2.2.2.2.1
  books : Books C' key g r.2.2.2.2.1 r.1.2 l.2.1 r.2.2.1 r.2.2.2.1
/-- On this call both games give one reply, unless a bad event has come. -/
def Matches (g g' : Fns Y C) (x : Bytes ⊕ Y.Deed C) : Prop := ∀ l r, Tied C' key g' l r →
  Coupled (fun u v => Bad (keysIn g') v.2.2.2.2.1 ∨ u.1 = v.1 ∧ Tied C' key g' u.2 v.2) 1 0 (left C' Q key g x l) (right C' Q key g' x r)

theorem oracles_eq (ν : Laws) : Y.oraclesBy C ν.1 ν.2 = Env.random (laws Y C ν) := by
  unfold Ledger.oraclesBy
  congr 1
/-- The test for a forgery. -/
def forgery : X.Look (Bytes × Sig) := fun y _ W _ => lift (lift (lift (forged key W.desk.book y)))
theorem sworn_eq (A : KeyShown → Y.Player C (Bytes × Sig)) :
    sworn C' Q A = (do let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); tested C' Q key (A w) (forgery key)) := by
  simp only [sworn, tested, forgery, Ledger.routed, lift, via_via, via_call]
theorem unsworn_eq {α : Type} (A : Y.Player C α) : unsworn C' A = aside Extra.law (core C' A) := by
  unfold unsworn core lowered
  congr 2
  funext b
  congr 2
  funext x b
  cases x <;> rfl

end RobustTables.Sworn
