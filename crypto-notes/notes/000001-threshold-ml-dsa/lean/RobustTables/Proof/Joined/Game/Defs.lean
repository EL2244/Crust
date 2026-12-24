import RobustTables.Proof.Joined.Game.Uncut
import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Run.Plan

/-! # Joined accounts beside the run: both games as code over all oracles, and under fixed functions -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-! ## Oracles -/
variable (J C) in
/-- The laws of all oracles. -/
def laws (ν : Laws) : (z : J.Oracle C) → PMF (Oracle.Val z)
  | .inl (.inl (.inl (.inl (.inl z)))) => ν.1 z | .inl (.inl (.inl (.inl (.inr z)))) => z.law | .inl (.inl (.inl (.inr z))) => z.law
  | .inl (.inl (.inr z)) => z.law ν.2 | .inl (.inr z) => z.law | .inr z => z.law
/-- The law of a result under random oracles. -/
def drawn {α : Type} (ν : Laws) (c : J.Code C α) : PMF α := lazy (laws J C ν) c fun _ => none
variable (J C) in
/-- Fixed functions in place of all oracles. -/
abbrev Fns := (z : J.Oracle C) → Oracle.Val z
variable (J C) in
/-- Fixed functions in place of the oracles of the game below. -/
abbrev Under := (z : Course.Oracle X ⊕ J.R.Extra C) → Two Course.Oracle.Val Course.Extra.Val z
variable (J C) in
/-- Fixed functions in place of the oracles of the run. -/
abbrev Links := (z : J.R.Extra C) → z.Val
/-- The functions of the game below, their two parts, the further functions, and the pair keys. -/
def mid (g : Fns J C) : Under J C := fun z => g (.inl z)
def Under.low (a : Under J C) : All X := fun z => a (.inl z)
def Under.links (a : Under J C) : Links J C := fun z => a (.inr z)
abbrev low (g : Fns J C) : All X := (mid g).low
def more (g : Fns J C) (z : J.More C) : z.Val := g (.inr (.inl z))
def keysIn (g : Fns J C) : PairKeys X := g (.inr (.inr ()))
/-- The pair keys `t` in place of the oracle. -/
def plant (t : PairKeys X) : (z : J.Oracle C) → J.Code C (Oracle.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => extra (.inl z)
  | .inl z => call (R := Oracle.Val) (.inl z)
/-- The functions of the real game and of the simulation agree, and the pads under the true pair keys are those of the game below. -/
structure Linked (g g' : Fns J C) : Prop where
  base : ∀ z, ¬ IsPad z → low g z = low g' z
  links : (mid g).links = (mid g').links
  keys : keysIn g = keysIn g'
  rest : ∀ z, (∀ l e k, z ≠ .pad l e k) → more g z = more g' z
  pad : ∀ l e k, more g (.pad l e k) = if k = keysIn g' e then After.pad C (wiresOf (low g')) (latesOf (low g')) l e else more g' (.pad l e k)

/-! ## The record of calls, and the bad events -/
variable (J C) in
abbrev Note := List ((z : J.More C) × z.Val)
/-- Steps of chains are not recorded. -/
def noted : (z : J.More C) → z.Val → Note J C → Note J C
  | .step .., _, N => N
  | .name j c, v, N => ⟨.name j c, v⟩ :: N
  | .summary s, v, N => ⟨.summary s, v⟩ :: N
  | .sketch e d, v, N => ⟨.sketch e d, v⟩ :: N
  | .pad l e k, v, N => ⟨.pad l e k, v⟩ :: N
def noting : (z : J.Inner C) → Note J C → Prog (J.Inner C) Inner.Val (Inner.Val z × Note J C)
  | .inl z, N => (·, N) <$> call (R := Inner.Val) (.inl z)
  | .inr (.inl z), N => (fun v => (v, noted z v N)) <$> call (R := Inner.Val) (.inr (.inl z))
  | .inr (.inr u), N => (·, N) <$> call (R := Inner.Val) (.inr (.inr u))
def digestOf : (z : J.More C) × z.Val → Option J.Y.Dg | ⟨.name .., v⟩ => some v | ⟨.sketch .., v⟩ => some v | _ => none
def summaryOf : (z : J.More C) × z.Val → Option J.Y.Sm | ⟨.summary _, v⟩ => some v | _ => none
/-- Two inputs have one digest. -/
def Clash {D : Type} (f : (z : J.More C) × z.Val → Option D) (N : Note J C) : Prop := ∃ x ∈ N, ∃ y ∈ N, x.1 ≠ y.1 ∧ f x ≠ none ∧ f x = f y
/-- A call holds the key of an honest pair. -/
def Guess (t : PairKeys X) (N : Note J C) : Prop := ∃ l e v, ⟨.pad l e (t e), v⟩ ∈ N ∧ ¬ Meets C e
def Bad (t : PairKeys X) (N : Note J C) : Prop := Clash digestOf N ∨ Clash summaryOf N ∨ Guess t N
def Asked (g : Fns J C) (N : Note J C) (z : J.More C) : Prop := ⟨z, more g z⟩ ∈ N

/-! ## The games as code -/
variable (J C) in
abbrev Log := Groups.Log (J.accounting C)
variable (J C) in
/-- The hidden streams of words and of tallies. -/
abbrev Hid := (J.R.words C).Table × (J.R.tallying C).Table
variable (J) in
/-- What each party keeps of its runs. -/
abbrev Records := p.Party → Name → Option J.Record
section Tower
variable {Q τ α : Type} {A : Q → Type} (ex : (z : J.Extra C) → Prog Q A z.Val)
/-- The simulation of accounts, whose chains call `ex`. -/
abbrev feignedActs := Groups.ideal (G := J.accounting C) (Q := Q ⊕ J.Y.Γ.Call p.N) (R := Two A (Scheme.Call.Reply J.Y.Γ p.N))
  fun r g e => lift (ex (.inl (.step r g e)))
/-- Code with signatures and accounts, as code without them. -/
def lowered (c : J.Over C Q A α) (L : Log J C) (b : Keys J.Y) : Prog Q A ((α × Log J C) × Keys J.Y) := (c.serve (feignedActs ex) L).serve logged b
/-- The same as a host over the host `H`. -/
def tower (H : (z : Q) → τ → PMF (A z × τ)) := under (under H (logged (Y := J.Y))) (feignedActs ex)
end Tower
/-- Code that calls `H` alone. -/
def hashing {α : Type} (c : P α) : J.Code C α := c.via fun z => call (R := Oracle.Val) (.inl (.inl (.inl (.inl (.inl z)))))
variable (J C) in
/-- The first state of the game below. -/
def first : J.Inside C := ((({}, {}, {}), {}, False), .start _, ())
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
/-- The real game with logged signatures and simulated accounts. A foul counts as a win. -/
def realRun {α : Type} (A : J.Player C α) (test : X.Test α) : J.Code C Prop := do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← lowered extra (A.serve (host U w.1 w.2 Q key) (first J C, fun _ _ => none, {})) .start b
  (fun y => r.1.2.foul ∨ y ∨ r.1.1.2.1.1.2.2) <$> hashing (test r.1.1.1 r.1.1.2.1.1.1.2.1.toCore r.1.1.2.1.1.1.2.2)
/-- The simulator before its own oracles are closed. -/
def core {α : Type} (A : J.Player C α) : Prog (J.Inner C) Inner.Val α := do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← lowered (own (V := Extra.Val)) (A.serve (feigned U) (({}, ∅, False), {})) .start b
  pure r.1.1.1
/-- One call of the game below, with its own pads. -/
def below (x : J.R.Calls C) (s : J.Inside C) : J.R.Below C (Course.Oracle X) Course.Oracle.Val (x.Reply × J.Inside C) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (plainHost U Q key x s.1).serve
    (fun | .inl z, s => (·, s) <$> call (R := Two Course.Oracle.Val Course.Extra.Val) z | .inr z, s => Course.trueTools w.1 w.2 z s) s.2
/-- The game below, beside the further oracles. -/
def playing : (z : J.Inner C) → J.Inside C → J.Code C (Inner.Val z × J.Inside C)
  | .inl x, s => lift (below U w Q key x s)
  | .inr z, s => (·, s) <$> extra z
/-- The simulator in the game below, with the record of its calls. -/
def simRun {α : Type} (A : J.Player C α) (test : X.Test α) : J.Code C (Prop × Note J C) := do
  let r ← ((core U A).serve noting []).serve (playing U w Q key) (first J C)
  (fun y => (y ∨ r.2.1.2.2, r.1.2)) <$> hashing (test r.1.1 r.2.1.1.2.1.toCore r.2.1.1.2.2)

/-! ## The games under fixed functions -/
variable (J C) in
abbrev Left := (J.Inside C × Records J × J.Oath C) × Log J C × Keys J.Y × Unit
variable (J C) in
abbrev Right := ((J.Board × Set Item × Prop) × J.Oath C) × Log J C × Keys J.Y × Note J C × J.Inside C × Unit
variable (g : Fns J C)
def left : (x : Bytes ⊕ J.Deed C) → Left J C → PMF (Two (fun _ => Out) Deed.Reply x × Left J C) := under (tower extra (byFun g)) (host U w.1 w.2 Q key)
/-- The host of the calls of the simulator. -/
def inner : (z : J.Inner C) → Note J C × J.Inside C × Unit → PMF (Inner.Val z × Note J C × J.Inside C × Unit) :=
  under (under (byFun g) (playing U w Q key)) noting
def right : (x : Bytes ⊕ J.Deed C) → Right J C → PMF (Two (fun _ => Out) Deed.Reply x × Right J C) :=
  under (tower (own (V := Extra.Val)) (inner U w Q key g)) (feigned U)

/-! ## Values -/
variable (a : All X) (t : PairKeys X)
/-- The true values of the wires of the sources and runs. -/
def worldOf (s : J.Inside C) (src : X.Sources) (runs : List Name) (side : X.Side) : J.World C :=
  let W := Sworn.worldOf key a t s.1.1.1 s.1.1.2.2 src side
  (W, { under := Course.trueUnder key W.vault, known := s.1.2.1.known, offers := fun b => if b ∈ runs then s.1.2.1.offers b else none
        words := w.1, tally := w.2 })
variable (C) in
/-- What the simulator holds of them. -/
def falseOf (B : J.Board) (src : X.Sources) (runs : List Name) (side : X.Side) : J.World C :=
  (Sworn.falseOf a t C B.front src side, { known := B.known, offers := fun b => if b ∈ runs then (B.offers b).map (·, 0) else none })
/-- The public record of a state. -/
def boardOf (s : J.Inside C) (K : Records J) : J.Board := ⟨s.1.1.1, s.1.2.1.known, fun b => (s.1.2.1.offers b).map (·.1), K⟩
/-- The statement for a matter, if the party has sent its values. -/
def statedOf (s : J.Inside C) (K : Records J) (j : p.Party) : J.Matter → Option J.Statement
  | .inl c => if Told s.1.1 j c then some fun r => Groups.lone (wider (Sworn.statementOf J.Y a s.1.1.1 j c) r) else none
  | .inr y => if K j y.1 = some y.2 then some (J.account y.1 j y.2) else none
/-- The records after a step of a run, under the functions `c`. -/
def recordOf (c : Links J C) (K : Records J) : (x : J.R.Turn C) → x.Reply → Records J :=
  let put (j : p.Party) (b : Name) (r : J.Record) := update K j (update (K j) b (some r))
  fun
  | .start j b x, some m => let g : J.R.Dg := c (.inl (.name (b, x))); put j b ⟨⟨g, g, []⟩, [(⟨g, g, []⟩, m)], none⟩
  | .reply j b y, some r => (K j b).elim K fun t =>
      let a : J.R.Dg × J.R.Coins := c (.inl (.step (t.now.said.length + 1) t.now.last y))
      let u : J.R.Sight := { t.now with last := a.1, said := t.now.said ++ [(y, a.2)] }
      put j b ⟨u, t.said ++ r.elim (fun m => [(u, m)]) fun _ => [], none⟩
  | .root j b _, some e => (K j b).elim K fun t => put j b { t with entry := some (e.1 ()) }
  | _, _ => K
/-- The items of the sources are named, and the values of the runs stand. -/
def Named (s : J.Inside C) (src : X.Sources) (runs : List Name) : Prop :=
  Sworn.Named s.1.1.1 src ∧ s.1.2.1.known ≠ none ∧ ∀ b ∈ runs, s.1.2.1.offers b ≠ none
/-- What the steps of a run on the batch `b` read, once it stands. -/
def groundOf (s : J.Inside C) (b : Name) : Option J.R.Ground := s.1.2.1.known.bind fun k => (s.1.2.1.offers b).map fun o =>
  ⟨Course.trueUnder key s.1.1.2.2, k, o.1, o.2, fun a => s.1.1.1.at' (some (.attempt a))⟩
/-- The entry of `j` in the tally on the view `u`. -/
def entryOf (G : J.R.Ground) (b : Name) (j : p.Party) (u : J.R.Sight) : (J.R.tallying C).Entry :=
  Tallying.real w.2 (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U))

/-! ## Invariants -/
/-- The state without the record of ideal signatures. -/
def wiped (s : J.Inside C) : J.Inside C := ((unsign s.1.1, s.1.2), s.2)
/-- What holds of the game below and of the records. -/
structure Kept (s : J.Inside C) (K : Records J) : Prop where
  old : Sworn.Kept C U.1 key a s.1.1
  run : Run.Kept C key s.1.1
  slots : ∀ n m, s.1.1.1.names (some (.attempt n)) = some m → m.slot = J.R.slotOf n
  offers : ∀ b, s.1.2.1.offers b ≠ none → s.1.2.1.known ≠ none ∧ ∀ n ∈ X.attempts b, s.1.1.1.names (some (.attempt n)) ≠ none
  seats : ∀ j b u, s.1.2.1.runs j b = some (u, .committed) → ∃ G ∈ groundOf key s b, ∃ x, s.2.1.seat u.last j = some x ∧ x.m = entryOf U w G b j u
  records : ∀ j b r, K j b = some r → j ∈ X.crew b ∧ s.1.1.1.names none ≠ none ∧ (∃ u ph, s.1.2.1.runs j b = some (u, ph) ∧ (ph ≠ .over → u = r.now)) ∧
    ∃ G ∈ groundOf key s b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = entryOf U w G b j r.now ()
/-- Named sources and runs keep their wires. -/
def Stays (s s' : J.Inside C) : Prop :=
  ∀ src runs, Named s src runs → Named s' src runs ∧ ∀ t side, worldOf w key a t s' src runs side = worldOf w key a t s src runs side
/-- The simulator follows names, points, made items, the key, the known streams and the offers. -/
def Tracks (u : J.Board × Set Item × Prop) (s : J.Inside C) : Prop :=
  Sworn.Tracks (u.1.front, u.2) s.1.1 ∧ u.1.known = s.1.2.1.known ∧ u.1.offers = fun b => (s.1.2.1.offers b).map (·.1)
/-- What holds of signatures and accounts. -/
structure Books (s : J.Inside C) (O : J.Oath C) (L : Log J C) (b : Keys J.Y) (N : Note J C) : Prop where
  fair : ¬ L.foul
  shown : ∀ j ∈ b.shown, j ∈ C
  signed : ∀ j m, (j, m) ∈ b.signed →
    (∃ src runs st S t k, let z : J.Summary C := ⟨j, src, runs, st, S, t, fun _ => [], fun _ => (0, 0)⟩
      m = J.Y.code (.summary j (more g (.summary z))) ∧ Asked g N (.summary z) ∧ O.fixed = some k ∧ Named s src runs ∧
      L.proved j st = some (S, fun l => withKnown k.2 j st S l (hand U (worldOf w key (low g) (keysIn g) s src runs k.1) l), some t)) ∨
    ∃ l d, m = J.Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d s(j, l))) ∧ Asked g N (.sketch s(j, l) d)
  proved : ∀ j st, L.proved j st ≠ none → ∃ c, O.proved j c ≠ none ∧ Asked g N (.name j c) ∧ more g (.name j c) = st
  first : ∀ j sm y, L.first j sm = some y → ∃ z k, z.prover = j ∧ Asked g N (.summary z) ∧ more g (.summary z) = sm ∧ O.fixed = some k ∧
    Named s z.sources z.runs ∧ y = z.points U k.2 (worldOf w key (low g) (keysIn g) s z.sources z.runs k.1) sm
/-- The two games hold one record. Here `g` gives the functions of the simulation. -/
structure Tied (l : Left J C) (r : Right J C) : Prop where
  state : l.1.1 = wiped r.2.2.2.2.1
  records : l.1.2.1 = r.1.1.1.records
  oath : l.1.2.2 = r.1.2
  said : l.2.1.said = r.2.1.said
  book : l.2.2.1 = r.2.2.1
  tracks : Tracks r.1.1 r.2.2.2.2.1
  kept : Kept U w key (low g) r.2.2.2.2.1 r.1.1.1.records
  books : Books U w key g r.2.2.2.2.1 r.1.2 l.2.1 r.2.2.1 r.2.2.2.1
/-- On this call both games give one reply, unless a bad event has come. -/
def Matches (g g' : Fns J C) (x : Bytes ⊕ J.Deed C) : Prop := ∀ l r, Tied U w key g' l r →
  Coupled (fun u v => Bad (keysIn g') v.2.2.2.2.1 ∨ u.1 = v.1 ∧ Tied U w key g' u.2 v.2) 1 0 (left U w Q key g x l) (right U w Q key g' x r)

theorem oracles_eq (ν : Laws) : J.oracles C ν.1 ν.2 = Env.random (laws J C ν) := by
  unfold Knit.oracles
  congr 1
theorem inside_eq (x : J.R.Calls C) (s : J.Inside C) : inside U w.1 w.2 Q key x s = routed (below U w Q key x s) := by
  rw [inside, uncut_eq, below, Knit.routed, Knit.routed, via_map]; rfl
theorem unsworn_eq {α : Type} (A : J.Player C α) : unsworn U A = (aside Extra.law (core U A)).via Course.unpassed := by
  unfold unsworn core lowered
  congr 3
  funext b
  congr 2
  funext x b
  cases x <;> rfl
/-- The premises of accounts hold on the larger hands. -/
theorem fine_of (ok : J.Ok C) : (J.accounting C).Fine :=
  ⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), (ok.ledger.fine.1 c).2⟩, ok.ledger.fine.2⟩

end RobustTables.Knitting
