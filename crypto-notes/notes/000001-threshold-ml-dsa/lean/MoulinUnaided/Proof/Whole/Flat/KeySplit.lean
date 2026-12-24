import MoulinUnaided.Whole.Lines
open Moulin.Engine MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Marking MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Act Move)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.CrsLayer (upper marks)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.Marking (Marks)
open MoulinUnaided.Whole.Committees.OneWorld (spot)
open _root_.Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type}

def pattern (E : Moulin.Engine.Setup) (ρ : ℕ) : Finset (Fin 256) := (E.on ρ ∩ E.C).image (place false)
def patterns (x : Fin 128) (ts : List (Moulin.Engine.Task (eng G))) : List (Finset (Fin 256)) := (ts.filterMap fun t => match t.kind with
  | .make ρ => if Committees.OneWorld.spot G ρ = x then some (pattern (eng G) ρ) else none
  | _ => none).reverse.dedup.reverse
abbrev Lane := Option (Fin 128 × Finset (Fin 256))
def lane (G : Box.Setup) (ρ : ℕ) : Lane := some (Committees.OneWorld.spot G ρ, pattern (eng G) ρ)
def chosen (x : Fin 128) (i : ℕ) (ts : List (Moulin.Engine.Task (eng G))) : Lane := (patterns x ts)[i]?.map (x, ·)

def aim (m : Marks G) (c : Lane) (t : Moulin.Engine.Task (eng G)) : Bool × Moulin.Engine.Task (eng G) := match t.kind with
  | .make ρ => (lane G ρ = c, t)
  | .batch P home no K => (m.sides.getD (recOf no).run false, ⟨.batch P home (m.number no) K⟩)
  | .hand P home no ρ => (m.sides.getD (recOf no).run false, ⟨.hand P home (m.number no) ρ⟩)
variable (l : Places) (nb : ℕ) (last : α → State G → X Bool) (idle : Box.Party G × Moulin.Engine.Task (eng G)) (x : Fin 128) (i : ℕ)
def route : (y : Ask G) → Marks G → Both G (LatticeCommit.Reply y × Marks G)
  | .move (.start j t), m => let a := aim m (chosen x i (m.runs.map (·.2.2) ++ [t])) t
    if Admits l m t ∧ (isFirstHonest j t → m.runs.countP (fun y => isFirstHonest y.2.1 y.2.2) < G.coins) then do
      let o ← send a.1 (.move (.start j a.2))
      if o.1.isSome then (fun _ => (o, { m with runs := m.runs ++ [(a.1, j, t)] })) <$> send (!a.1) (.move (.start idle.1 idle.2))
      else pure (o, m)
    else pure ((none, []), m)
  | y, m => Lines.route l idle x y m
def apart : Layer Unit (LatticeCommit.Reply (F := upper (ProtocolLayer.face G))) α Unit (LatticeCommit.Reply (F := upper (ProtocolLayer.face G))) α :=
  { Lines.apart l nb last idle x (fun _ => id) with
    host := fun y s => (fun r => (r.1.1, r.1.2, r.2)) <$> (route l idle x i y s.1).serve (fun
      | (true, q), t => (·, t) <$> call (Sum.inl q)
      | (false, q), t => ((flat l nb last false).host q t).via fun
        | .inl e => e.elim
        | .inr z => (ask l nb last z).via fun q => call (Sum.inl q)) s.2 }
def crowd (n : ℕ) : Game Unit (LatticeCommit.Reply (F := upper (ProtocolLayer.face G))) α :=
  { flat l nb last true with last := fun _ s => pure (decide (∃ x, n < (patterns x (s.1.2.1.runs.map (·.dg.1))).length)) }

def Costs (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (n : ℕ) : Prop := ∀ B, (flat l nb last true).chance B ≤ (crowd l nb last n).chance B +
  ∑ x ∈ lines l, ∑ i ∈ range n, (line nb last x).chance ((apart l nb last (idle x) x i).run B)
def Splits : Prop := ∀ (G : Box.Setup) l nb idle n, G.Ok → (∀ x ∈ lines l, Idle x (idle x)) →
  Costs l nb (brokenAt (G := G)) idle n ∧ Costs l nb (unfitAt (G := G)) idle n
def Passing : Prop := ∀ (G : Box.Setup) (α : Type) l nb (last : α → State G → X Bool) idle x i,
  let L := apart l nb last idle x i; let o := marks (F := ProtocolLayer.face G) Join.Ask.isOra
  (∃ ans, L.Reads o o (fun _ => ()) ans id) ∧ L.Steps o (Sum.elim o fun _ => true) (fun _ => True) 4096 ∧
  L.Steps o (onBelow (!o ·)) (fun _ => True) 2
end MoulinUnaided.Whole.Lines.Key
