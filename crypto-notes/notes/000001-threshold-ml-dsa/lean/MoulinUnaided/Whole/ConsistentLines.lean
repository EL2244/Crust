import Moulin.Proof.Majority.Roster.FourPlan
import MoulinUnaided.Proof.Whole.Flat.KeySplit
/-! # The flat game, split by two places
This module splits the flat game into one game for each pair of places (x, z). The game for (x, z) holds the keys
whose committee has its first honest party at place x and no corrupt party at place z, so one key lies in many such
games. The layer `watch` lists the passes of the final check on key generations whose last honest party to open toss 4
stands at a place other than z. The last step of the game spares those passes. The claims state that a win in the flat
game is a win in the game for the key's own two places, and they bound the calls that the two layers make. -/
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Marking MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (Layer Nothing)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Setup} {F : Face G}

/-- The place of the party that opened last on toss 4 of a key generation on committee `ρ` that ended with `d`, where `l`
lists the openings, newest first. An opening matches when its digest agrees with the first part of `d` and with the
last two entries of the rest of `d`. Only the newest match counts, and the search does not go on to older openings. If
there is no match, or the newest match is a party at a corrupt place of `ρ`, the value is the place of the first
honest party of `ρ`. If `ρ` has no honest party, the value is 0. -/
def shut (l : List (Party G × Digest G)) (ρ : ℕ) (d : Digest G) : Fin 128 :=
  (((l.find? (·.2 = (d.1, d.2.drop (d.2.length - 2)))).map (rank ·.1)).filter (·.castLE (by decide) ∉ pattern G ρ)).getD
    ((honest (G.on ρ)).head?.elim 0 rank)
/-- The state of `watch`: the openings of toss 4 in key generations, newest first, the count of passes of the final check,
and the list of spared passes. -/
abbrev Watched (G : Setup) := List (Party G × Digest G) × ℕ × List ℕ
/-- Updates the state `τ` after a reply that showed the opening `o`, where `y` is what the `look` call showed for the run.
If `o` is not empty and `y` shows a party at toss 4 of a key generation, the party and the digest join the front of
the openings. -/
def Watched.heard (τ : Watched G) (o : List ℕ) : Option (Party G × Digest G × Option Echo) → Watched G
  | some (j, (⟨.make ρ⟩, l), some .four) => if o = [] then τ else ((j, ⟨.make ρ⟩, l) :: τ.1, τ.2)
  | _ => τ
/-- Updates the state `τ` after a run passes the final check, where `y` is what the `look` call showed for the run. The
count of passes grows by one, and its old value joins the list if `y` shows a key generation on a committee `ρ` whose
place by `shut` differs from `z`. -/
def Watched.passed (τ : Watched G) (z : Fin 128) (y : Option (Party G × Digest G × Option Echo)) : Watched G :=
  (τ.1, τ.2.1 + 1, if ∃ a ∈ y, ∃ ρ, a.2.1.1 = ⟨.make ρ⟩ ∧ shut τ.1 ρ a.2.1 ≠ z then τ.2.1 :: τ.2.2 else τ.2.2)
/-- A layer that passes each call on to the level below and adds the list of spared passes to the output. After each reply
it reads the session with the `look` call and records openings of toss 4 by `Watched.heard`. Before each final check
it reads the session, and after a pass it updates its state by `Watched.passed` with the place `z`. -/
def watch (F : Face G) (z : Fin 128) : Layer F.I (Reply (F := upper F)) Unit F.I (Reply (F := upper F)) (Unit × List ℕ) :=
  let up (y : Act (upper F)) : Prog (Act (upper F) ⊕ Empty) (Two Reply Nothing) (Reply y) := call (Sum.inl y)
  { σ := Watched G, Z := Empty, V := Nothing, ν := fun e => e.elim, first := fun i => pure (i, [], 0, [])
    host := fun
      | .move (.reply c r held off), τ => do
        let o ← up (.move (.reply c r held off)); let l ← up (.move .look)
        pure (o, τ.heard o.2 l.1[c]?)
      | .move (.pass c v), τ => do
        let l ← up (.move .look); let o ← up (.move (.pass c v))
        pure (o, if o.1.isSome then τ.passed z l.1[c]? else τ)
      | y, τ => (·, τ) <$> up y
    last := fun a τ => pure (a, τ.2.2) }
end MoulinUnaided.Whole.CrsLayer

namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Act Move)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.CrsLayer (upper marks watch)
open MoulinUnaided.Whole.Marking (Marks)
open MoulinUnaided.Whole.Committees.OneWorld (spot)
open MoulinUnaided.Whole.Lines.Key (pattern)
open _root_.Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}

/-- Committee `ρ` has its first honest party at place `x`, and `z` equals `x` or is a place with no corrupt party of `ρ`. -/
def Takes (G : Box.Setup) (x z : Fin 128) (ρ : ℕ) : Prop := Committees.OneWorld.spot G ρ = x ∧ (z = x ∨ z.castLE (by decide) ∉ pattern (eng G) ρ)
/-- Gives the side of the task `t` and the task as that side reads it, where true is the game for (`x`, `z`). A key
generation on committee `ρ` goes unchanged to that game exactly when `Takes G x z ρ` holds, and other tasks go as in
`Lines.aim`. -/
def aim (m : Marks G) (x z : Fin 128) (t : Moulin.Engine.Task (eng G)) : Bool × Moulin.Engine.Task (eng G) := match t.kind with
  | .make ρ => (Takes G x z ρ, t)
  | _ => Lines.aim m x t
variable (l : Places) (nb : ℕ) (last : Unit → State G → X Bool) (idle : Box.Party G × Moulin.Engine.Task (eng G)) (x z : Fin 128)
/-- Routes a call `y` under the marks `m`. A start is sent to the side that `aim` gives under two conditions. The task
must be admitted. When `j` is the first honest party of the task, the count of recorded runs with this property must
stay below `G.coins`. If either condition fails, the start gets no answer and `m` does not change. If the side refuses
the start, its reply is passed back and `m` does not change. If the side accepts the start, the idle start `idle` goes
to the other side, and `m` records the run with its side. Other calls go as in `Lines.route`. -/
def route : (y : Ask G) → Marks G → Both G (Reply y × Marks G)
  | .move (.start j t), m => let a := aim m x z t
    if Admits l m t ∧ (isFirstHonest j t → m.runs.countP (fun y => isFirstHonest y.2.1 y.2.2) < G.coins) then do
      let o ← send a.1 (.move (.start j a.2))
      if o.1.isSome then (fun _ => (o, { m with runs := m.runs ++ [(a.1, j, t)] })) <$> send (!a.1) (.move (.start idle.1 idle.2))
      else pure (o, m)
    else pure ((none, []), m)
  | y, m => Lines.route l idle x y m
/-- The adversary of the game for (`x`, `z`), run above `watch`. It routes each call `y` by `route`. It passes calls for
the side of (`x`, `z`) to the oracle. It runs the other side itself with the flat game and `ask`. -/
def apart : Layer Unit (Reply (F := upper (ProtocolLayer.face G))) Unit Unit (Reply (F := upper (ProtocolLayer.face G))) Unit :=
  { Lines.apart l nb last idle x (fun _ => id) with
    host := fun y s => (fun r => (r.1.1, r.1.2, r.2)) <$> (route l idle x z y s.1).serve (fun
      | (true, q), t => (·, t) <$> call (Sum.inl q)
      | (false, q), t => ((flat l nb last false).host q t).via fun
        | .inl e => e.elim
        | .inr z => (ask l nb last z).via fun q => call (Sum.inl q)) s.2 }
/-- The last step of the game for (x, z). It applies `last` to the state `s` in which every run of a stored share counts
as fair except the runs in the list `b.2`. -/
def spare (b : Unit × List ℕ) (s : State G) : X Bool := last b.1 (s.but b.2)

def Costs (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) : Prop := ∀ B, (flat l nb last true).chance B ≤
  ∑ x ∈ lines l, ∑ z, (line nb (spare last) x).chance ((watch (ProtocolLayer.face G) z).run ((apart l nb last (idle x) x z).run B))
def Splits : Prop := ∀ (G : Box.Setup) l nb idle, G.Ok → (∀ x ∈ lines l, Idle x (idle x)) →
  Costs l nb (brokenAt (G := G)) idle ∧ Costs l nb (unfitAt (G := G)) idle
def Passing : Prop := ∀ (G : Box.Setup) l nb (last : Unit → State G → X Bool) idle x z,
  let L := apart l nb last idle x z; let W := watch (ProtocolLayer.face G) z; let o := marks (F := ProtocolLayer.face G) Join.Ask.isOra
  ((∃ ans, L.Reads o o (fun _ => ()) ans id) ∧ L.Steps o (Sum.elim o fun _ => true) (fun _ => True) 4096 ∧
    L.Steps o (onBelow (!o ·)) (fun _ => True) 2) ∧
  (∃ ans, W.Reads o o (fun _ => ()) ans id) ∧ W.Steps o (Sum.elim o fun _ => true) (fun _ => True) 0 ∧
    W.Steps o (onBelow (!o ·)) (fun _ => True) 2
end MoulinUnaided.Whole.Lines.KeyPairs
