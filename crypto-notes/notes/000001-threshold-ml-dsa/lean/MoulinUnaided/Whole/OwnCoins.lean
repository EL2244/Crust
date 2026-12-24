import MoulinUnaided.Proof.Whole.Committees.Mark
import MoulinUnaided.Whole.Game
/-! # An assignment of the engine's draws and the dithers to two keys

Each run draws under a key of its own before the final check and under a second key at it. -/
open Moulin.Engine Moulin.Proof.Mark MoulinUnaided.Whole.Committees MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Marking MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Act Top Move World Piece)
open MoulinUnaided.Engine.Shared (answer real noStr)
open MoulinUnaided.Whole.CrsLayer (upper oracles pledges Cell2 Written Supply)
open MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans Val)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (keyed)
open MoulinUnaided.Whole.DigestLayer.OnKeys (idle)
open Moulin.Proof.Mark (plain coined enter outside Dithers)
open MoulinUnaided.Whole.Parts.Mark (Face around)
open MoulinUnaided.Whole.Committees.Mark (members)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (raise)
open Common.ExpandA (expandA)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α : Type}

variable (l : Places) (k : Kit G) (last : α → State G → X Bool)
abbrev Name := Fin k.nb × Bool
def keyOf (c : ℕ) (second : Bool) : Option (Name k) := if h : c < k.nb then some (⟨c, h⟩, second) else none
def own : Move (Mark.Face G) → World (eng G) → Option (Name k)
  | .start .., w => keyOf k w.runs.length false | .reply c .., _ => keyOf k c false | _, _ => none
def second : Move (Mark.Face G) → World (eng G) → Box.Party G → Option (Name k)
  | .pass c _, w, j => w.runs[c]?.bind fun a => (w.runs.findIdx? fun b => b.party = j ∧ b.dg = a.dg).bind (keyOf k · true)
  | _, _, _ => none
def move (u : Crs (eng G)) (y : Move (Mark.Face G)) (w : World (eng G) × (ProtocolLayer.bound true last).σ) :=
  coined (own k y w.1) (fun z => Mark.around last (own k y w.1) (members (second k y w.1) z) z)
    (Engine.Shared.answer (rules G k.nb) (fun _ => u) (Engine.Shared.real (rules G k.nb)) y w.1) w.2

abbrev steps := layered true sidOf (fun no => (recOf no).run) Marking.Whole (Early l G)
  (ProtocolLayer.bound true last) (rules G k.nb) 0 fun _ : Unit => pure none
def overK : Layer Unit (Committees.Reply G) α Unit (Cell2 (eng G)) Bool :=
  let V := Two (Cell2 (eng G)) (Two (fun _ : Draw (Name k) Unit => ℕ) Ora.Ans)
  let side {γ : Type} (p : Prog _ (Two (Cell2 (eng G)) Ora.Ans) γ) : Prog _ V γ :=
    p.via fun | .inl x => call (Sum.inl x) | .inr z => call (Sum.inr (Sum.inr z))
  let read (u : Option Piece) (T : CrsLayer.Written) : Prog _ V CrsLayer.Block :=
    (T.1 u).elim (call (R := V) (Sum.inl (Sum.inr u))) pure
  let step (u : Crs (eng G)) (y : Move (Mark.Face G)) (w : World (eng G) × (ProtocolLayer.bound true last).σ × Option (Supply ∅ (eng G)) × CrsLayer.Written) :=
    (fun r : (y.Reply × World (eng G)) × _ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
      (move k last u y (w.1, w.2.1)).via fun z => call (R := V) (Sum.inr z)
  { σ := (steps l k last).σ, Z := Draw (Name k) Unit ⊕ Ora, V := Two (fun _ => ℕ) Ora.Ans, ν := laws (·.2.2) Ora.law
    first := fun i => side ((steps l k last).first i), last := fun a t => side ((steps l k last).last a t)
    host := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (CrsLayer.Any.layer (X := Unit) true sidOf (fun no => (recOf no).run) Marking.Whole (Early l G)
        k.nb pledges y t.1).serve (fun
        | .move y, w => step noStr y w
        | .start j t u, w => do
          let c ← read none w.2.2.2
          let b ← match u with | .fixed _ => pure c | .string u _ => read (some u) w.2.2.2
          step (c.str b) (.start j t) w
        | .ask p, w => (·, w) <$> call (R := V) (Sum.inl (Sum.inl p))
        | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
        | .last .., w => pure ((), w)
        | .block u, w => (·, w) <$> read u w.2.2.2
        | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read none w.2.2.2
        | .ring (.string u _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read (some u) w.2.2.2
        | .lead m, w => pure (m.y, w)) t.2 }
abbrev belowK := (overK l k last).comp (oracles (eng G) Unit)
def lineK (x : Fin 1) (q : Act (upper (ProtocolLayer.face G))) (z : (family l k last).Λ.σ x) :
    Prog (Empty ⊕ (belowK l k last).Z) (Two Nothing (belowK l k last).V) (Committees.Reply G q × (family l k last).Λ.σ x) :=
  (belowK l k last).host q z
abbrev digestsK : Layer (Public k.N × Unit) (Low.Reply l k last) α (Public k.N) Nothing Bool where
  σ := (digests l k last).σ
  Z := (belowK l k last).Z
  V := (belowK l k last).V
  ν := (belowK l k last).ν
  first p := pure ((p, ()), p, ⟨[], ∅, fun x => ((.empty, fun _ => []), (family l k last).Λ.init x)⟩)
  host y t := (fun r => (r.1, t.1, r.2)) <$> Handed.host (family l k last).B k.A (family l k last).Y
    k.nb (family l k last).route (family l k last).Λ (lineK l k last) t.1 y t.2
  last _ _ := pure false
def typedK : (z : (digestsK l k last).Z) →
    Prog (Hash ⊕ (digestsK l k last).Z) (Two Ans (digestsK l k last).V) ((digestsK l k last).V z)
  | .inl (.inr (.h y)) => call (Sum.inl (Sum.inl y)) | .inl (.inr (.a rho)) => expandA (fun p => .ask (.inl (.inr p)) .ret) rho
  | z => call (Sum.inr z)
def codeK : Layer (Public k.N × Unit) (Low.Reply l k last) α (Public k.N) Ans Bool :=
  let D := digestsK l k last
  { σ := D.σ, Z := D.Z, V := D.V, ν := D.ν, first := fun p => (raise (D.first p)).via (typedK l k last)
    host := fun x t => if Plain l k last x then (raise (D.host x t)).via (typedK l k last) else pure (idle _ _ x, t)
    last := fun a t => (raise (D.last a t)).via (typedK l k last) }
abbrev linkedK := keyed k.K (codeK l k last) k.nb (through k.base) (seen l k last)
def gameK := (registering l k last).comp (linkedK l k last)
def pull : (z : (gameK l k last).Z) → Draws.Keyed (Name k) Unit (game l k last).V ((gameK l k last).V z)
  | .inl e => e.elim
  | .inr (.inl (.inl h)) => call (Sum.inr (Sum.inr (Sum.inl (Sum.inl h))))
  | .inr (.inl (.inr (.inl (.inl d)))) => call (Sum.inl d)
  | .inr (.inl (.inr (.inl (.inr o)))) => call (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl o)))))
  | .inr (.inl (.inr (.inr p))) => call (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))))
  | .inr (.inr y) => call (Sum.inr (Sum.inr (Sum.inr y)))
def host (y) (t : (game l k last).σ) := (raise ((gameK l k last).host y t)).via (pull l k last)

def Marked : Prop := ∀ (G : Box.Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool), let Γ := game l k last
  ∃ d : Marking (Name k) Unit Γ, d.host = host l k last ∧ d.first = Moulin.Proof.Mark.plain (raise (Γ.first ())) ∧
    d.last = fun a t => Moulin.Proof.Mark.plain (raise (Γ.last a t))
def Keys : Prop := ∀ (G : Box.Setup) (α : Type) (k : Kit G) (last : α → State G → X Bool) u y w,
  Law.Calls (outside {c | c ∈ own k y w.1 ∨ ∃ j, c ∈ second k y w.1 j}) (move k last u y w) 0 ∧
  (∀ j t, y = .start j t → t.Ok → j ∈ (t.old ∪ t.new) \ G.C → w.1.runs.length < k.nb →
    (t.to.isSome → w.1.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.coins) →
    ¬ Law.Calls (outside ∅) (move k last u y w) 0) ∧
  ∀ c v, y = .pass c v → w.1.runs.length ≤ k.nb → ∀ a ∈ w.1.runs[c]?, ∀ j, ∀ b ∈ w.1.run a.dg j,
    ∃ i : Fin k.nb, second k y w.1 j = some (i, true) ∧ w.1.runs[i.val]? = some b
def Counted : Prop := ∀ (G : Box.Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool)
  (d : Marking (Name k) Unit (game l k last)), let Γ := game l k last
  d.host = host l k last → d.first = Moulin.Proof.Mark.plain (raise (Γ.first ())) → (d.last = fun a t => Moulin.Proof.Mark.plain (raise (Γ.last a t))) →
  ∃ Inv, d.layer.Steps (mark l k last) (onBelow fun _ => true) Inv (192 * 16384 + 1)
def Needed : Prop := ∀ (G : Box.Setup) (α : Type) (k : Kit G) (last : α → State G → X Bool) u,
  (∀ d z, 0 < G.n → 0 < k.nb → ∃ y w, ¬ Law.Calls (onBelow fun _ => true) (move k last u y (w, z)) d) ∧
  (∀ j t w, t.Ok → j ∈ (t.old ∪ t.new) \ G.C → w.1.runs.length < k.nb →
    (t.to.isSome → w.1.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.coins) →
    ¬ Law.Calls (onBelow fun _ => true) (move k last u (.start j t) w) 3044421) ∧
  ∀ (c : Box.Party G → Option (Name k)) v (e : Entered G) z, (e.t.kind matches .batch ..) → Takes e.t z → (∀ j ∈ e.t.old, (c j).isSome) →
    ∀ d < #e.t.old, ¬ Law.Calls (onBelow fun _ => true) (Moulin.Proof.Mark.enter (members c (.enter v e)) v.1 e z) d
def Claims : Prop := Marked ∧ Keys ∧ Dithers ∧ Counted ∧ Needed
end MoulinUnaided.Whole.Real.Mark
