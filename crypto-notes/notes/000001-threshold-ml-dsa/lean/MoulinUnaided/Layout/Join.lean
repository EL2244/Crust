import Moulin.Engine.Reductions
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Layout.Script
import MoulinUnaided.Whole.KeyWhole
/-! # From the engine's accounts and outputs to the names of the black box

These maps number places, read rows from a party's outputs and write the script that an account names. -/
open Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
open Moulin.Engine (Task Face After Tossed Low)
open Moulin.Proof.Box (Ora X)

/-- The engine's setup, built from `G`. Its cap R equals `G.coins`, and this cap bounds the number of tosses that the game
answers. -/
abbrev eng (G : Box.Setup) : Moulin.Engine.Setup := ⟨G.n, G.coins, G.B, G.N, 0, G.C, G.home, G.point, G.t⟩
/-- The values that the parties hold at the final check of a run, in the engine's setup for `G`. -/
abbrev Entered (G : Box.Setup) := Outputs (eng G)
/-- A toss, indexed by the engine's numbering of places. -/
abbrev CoinE := Coin
/-- The points that a request for a toss names, in the engine's numbering of places. -/
abbrev Named4 (G : Box.Setup) := Moulin.Engine.Points (eng G)
variable {G : Box.Setup} {α S : Type}

/-- Reads a vector `v`, indexed by the engine's places, at a place `p` of the game. It converts the place through
`spotNo`. -/
def upPlaces (v : Moulin.Engine.Place → S) (p : Box.Place) : S := v (p.map spotNo id)
/-- Splits a vector `v` of low coefficients into the pair that the game uses. The first part starts at index 0, and the
second part starts at index 1280. -/
def upMv (v : Low → S) : Mv S := (fun i => v ⟨i, by omega⟩, fun l => v ⟨1280 + l, by omega⟩)
/-- Converts a toss `g` from the engine's numbering of places to the game's numbering. -/
def upCoin (g : CoinE) : Toss := fun l p => g l (spotNo p)
/-- Converts a toss `g` from the game's numbering of places to the engine's numbering. -/
def downCoin (g : Toss) : CoinE := fun l i => g l (spotAt i)
/-- Converts the points `v` of a toss request to the game's numbering, place by place. -/
def upPoints (v : Named4 G) : Box.Points G := fun o => upPlaces (v o).1
instance : Countable StoredShare := (show Injective fun k : StoredShare => (k.run, k.of, k.home, k.rho, k.T, k.d, k.dq) from
  fun _ _ e => by cases ‹StoredShare›; cases ‹StoredShare›; simp only [Prod.mk.injEq] at e; simp only [StoredShare.mk.injEq]; exact e).countable
instance : Nonempty StoredShare := ⟨⟨0, 0, 0, fun _ => Classical.arbitrary _, 0, 0, 0⟩⟩
/-- A fixed map from the natural numbers onto the stored shares. Every stored share has a number. -/
def recOf : ℕ → StoredShare := (exists_surjective_nat StoredShare).choose

/-- Reads what key generation produced at the final check. For each party, it returns its dealt point plus the opened difference Δ, the rows for share
conversion, and the rows for the two test bits and for the image of the key. -/
def madeOf (e : Entered G) : (Box.Party G → Auth Moulin.Fp) × (Box.Party G → Conversion Moulin.Fp × Image Moulin.Fp) := let sh : Lab → Moulin.Fp := unlisted e.told
  (fun j p => upPlaces (e.given j).1 (.inl p) + sh (.Δ p),
    fun j => (moveFrom sh (unlisted (e.shares j)), teeFrom sh (unlisted (e.shares j))))
/-- Reads party `j`'s batch of `nb` blocks from the opened values and from `j`'s shares at the final check. -/
def batchOf (nb : ℕ) (e : Entered G) (j : Box.Party G) : Batch Moulin.Fp := batchFrom (unlisted e.told) (unlisted (e.shares j)) nb
/-- Reads what resharing produced at the final check. For each party, it returns its dealt point, the rows of the entry and
the rows for share conversion. -/
def reshareOf (e : Entered G) : (Box.Party G → Auth Moulin.Fp) × (Box.Party G → Loading Moulin.Fp × Conversion Moulin.Fp) := let sh : Lab → Moulin.Fp := unlisted e.told
  (fun j p => upPlaces (e.given j).1 (.inl p),
    fun j => (entryFrom sh (unlisted (e.shares j)), moveFrom sh (unlisted (e.shares j))))
/-- The conditions under which `enter` accepts task `t` in state `s`. Each kind of task is subject to its cap. A batch or
a resharing must also name a stored share whose owner matches the task and that the committee `P` may use. A batch
requires a committee no larger than the largest size that the owner's parameter row allows, and it requires 1 to 8
blocks. A resharing requires a new owner that differs from the old one and has the same parameter row. -/
def Takes (t : Moulin.Engine.Task (eng G)) (s : State G) : Prop := match t.kind with
  | .make _ => s.made < G.R
  | .batch P home no K => let key := recOf no
    key.home = home ∧ s.batches < G.B ∧ s.Takes P key ∧ #P ≤ most (G.cls home) ∧ 1 ≤ K / 4 ∧ K / 4 ≤ 8
  | .hand P home no ρ => let key := recOf no
    key.home = home ∧ s.reshares < G.Rh ∧ s.Takes P key ∧ ρ ≠ home ∧ G.cls ρ = G.cls home
/-- The step of the game at the final check of a real run, with session identifier sid. If `Takes` holds, it adds the key
generation, batch or resharing to the state from the values that the parties hold. It draws fresh streams for the pads,
queries the random oracle for the matrix of a batch and draws dithers for that batch. Otherwise the step returns none
and leaves the state unchanged. -/
def enter (rid : Dig) (e : Entered G) (s : State G) : X (Firsts G × State G) := if Takes e.t s then match e.t.kind with
  | .make ρ => let m := madeOf e
    pure (s.addKeygen ρ rid True (fun j => (m.1 j, upMv (e.given j).2)) m.2
      fun j => (m.2 j).1.sent (Least (G.on ρ) j) (upMv (e.wide j)))
  | .batch P home no K => do
    let key := recOf no; let row := (G.cls home).row
    let A ← call (Ora.a key.rho); let (π, π') ← sample (unif _); let dth ← sample (dithers G row)
    pure (s.addBatch P key A π π' (batchOf (K / 4) e) fun j i y => y.third row A (dth j i))
  | .hand P _ no ρ => do
    let m := reshareOf e; let π ← sample (unif _)
    pure (s.addReshare P (recOf no) ρ rid True π (fun j => (m.1 j, upMv (e.given j).2)) m.2
      fun j => (m.2 j).2.sent (Least P j) (upMv (e.wide j)))
  else pure (none, s)

variable (a : Account (eng G)) (u : Secrets) (out : Results)
/-- Packs the data that the game's request for key generation or resharing names, taken from the engine's past `a`. The
data are the target `ρ`, the script `x`, each party's loose values and offsets, the last toss, the last value y and
the session identifier sid. -/
def named (ρ : ℕ) (rid : Dig) (x : Script G) : Named G :=
  ⟨ρ, x, ⟨fun j => upMv (a.loose u (some j)).2.2, fun j e => upMv ((a.loose u (some j)).2.1 e)⟩, upCoin a.last.g,
    fun j => upPlaces (a.off j).1, fun j => upMv (a.off j).2, a.last.y, rid⟩
variable (P : Placing)
/-- The view of a run. It holds the run's kind, the parameter row of its committee, the opened squares of the sources of signs at their cells in the
placing `P`, the last toss and the values that `out` opened. -/
def seen : View := let k := kindOf a.t
  ⟨k, (G.cls (homeOf a.t)).row, fun s => uncurry a.cells (P.at k (.sign s)), upCoin a.last.g, unlisted out.told⟩
/-- The share of the linear formula `f` held by the party or coordinator `o`. It adds `o`'s share of the named value to
`o`'s loose values at the loose terms of `f`. -/
def portion (f : Lin) (o : Option (Box.Party G)) : Moulin.Fp := let v := a.name u (P.form (kindOf a.t) f)
  o.elim (v.1 none) (Moulin.Engine.share a.t.old · v) +
    Lin.lift (fun | .loose e p => (a.loose u o).1 e (p.map spotNo id) | _ => 0) 0 f
/-- The script of a run. The tape of each party and of the coordinator lists its shares of the formulas that the run's
trail takes. The script also lists the values that the trail shows. -/
def script : Script G := let t := Trail.of (seen a out P) (G.t (homeOf a.t))
  ⟨fun o k => portion a u P (t.took.getD k 0) o, (t.shown.getD · 0)⟩

/-- The calls of the game that do not go to the ideal preprocessing F_prep. These are all calls except tosses, key
generation, batches and resharing. -/
def Outer : Call G → Prop | .toss .. | .keygen _ | .batch .. | .reshare .. => False | _ => True
/-- The calls of the game after the final check. A call is an outer call, a request for a toss, or the final check of a
run. -/
inductive Ask (G : Box.Setup)
  | up (x : {x : Call G // Outer x}) | coin (ρ : ℕ) (v : Named4 G) | gate (rid : Dig) (a : Account (eng G)) (u : Secrets) (out : Results)
/-- The type of the reply to each call. -/
abbrev Ask.Reply : Ask G → Type | up x => x.1.Reply | coin .. => Option CoinE | gate .. => Firsts G
/-- Holds for an outer call that queries the random oracle, and fails for every other call. -/
def Ask.isOra : Ask G → Bool | up x => x.1.isOra | _ => false
/-- Translates each call into a program of the game. A toss request becomes the game's toss call, converted between
numberings. The final check becomes the game's request for key generation, a batch or resharing, on a script built
from the run's past. It returns none when the stored share's owner does not match the task. -/
def translate : (x : Ask G) → Prog (Call G) Call.Reply x.Reply
  | .up x => call x.1
  | .coin ρ v => Option.map downCoin <$> call (Call.toss ρ (upPoints v))
  | .gate rid a u out => match a.t.kind with
    | .make ρ => call (Call.keygen (named a u ρ rid (script a u out (placing (kindOf a.t)))))
    | .batch P home no K => if (recOf no).home = home then
        call (Call.batch P (recOf no) (K / 4) (script a u out (placing (kindOf a.t)))) else pure none
    | .hand P home no ρ => if (recOf no).home = home then
        call (Call.reshare P (recOf no) (named a u ρ rid (script a u out (placing (kindOf a.t))))) else pure none
abbrev face (G : Box.Setup) : Face (eng G) where
  Q := Ask G
  W := Dig
  I := Unit
  T := Box.Party G → Option First
  R := Ask.Reply
  outer x := ∃ y, x = .up y
  box | _, .toss ρ v => .ask (Ask.coin ρ v) .ret
      | some rid, .final a u out => .ask (Ask.gate rid a u out) .ret
      | none, .final .. => pure none
/-- The game's state, with its tosses replaced by the list kept beside it in the game's numbering. -/
def synced (w : State G × Tossed (eng G)) : State G :=
  { w.1 with tosses := w.2.map fun x => (x.1, upPoints x.2.1, upCoin x.2.2) }
/-- Answers each call on the game's state and the list of tosses. Outer calls go to the game. A toss request draws a
uniform toss and stores it while the list is below the cap. The final check serves the translated call on the synced
state and keeps the state's previous tosses. -/
def answer : (x : Ask G) → State G × Tossed (eng G) → X (x.Reply × State G × Tossed (eng G))
  | .up x, w => (fun r => (r.1, r.2, w.2)) <$> Box.answer x.1 w.1
  | .coin ρ v, w => if w.2.length < (eng G).R then
      (fun g => (some (downCoin g), w.1, (ρ, v, downCoin g) :: w.2)) <$> sample (unif Toss) else pure (none, w)
  | .gate rid a u out, w => (fun r => (r.1, { r.2 with tosses := w.1.tosses }, w.2)) <$>
      (translate (.gate rid a u out)).serve Box.answer (synced w)
def after (last : α → State G → X Bool) : After (face G) α :=
  ⟨State G × Tossed (eng G), Ora, Ora.Ans, Ora.law, pure ((), .init, []), answer,
    fun rid e w => (fun r => (r.1, r.2, w.2)) <$> enter rid e w.1, fun b w => last b w.1⟩

def Lawful : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → State G → X Bool), G.Ok →
  (∀ t : Moulin.Engine.Task (eng G), t.Ok → (placing (kindOf t)).Ok (kindOf t)) → (after last).IdealRules (layoutOf placing G.cls)
def Blind (last : α → State G → X Bool) : Prop := ∀ b s c, last b { s with tosses := c } = last b s
def Boxed : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → State G → X Bool) (A : Unit → Prog (Ask G) Ask.Reply α), Blind last →
  (after last).ideal.chance A = (game last).chance fun i => (A i).via translate
def Serves : Prop := ∀ G : Box.Setup, Blind (verdict (G := G) Unmet) ∧ Blind (verdict (G := G) Unsigned) ∧
  Blind (broken (G := G)) ∧ (G.Ok → (eng G).Ok)
end MoulinUnaided.Join
