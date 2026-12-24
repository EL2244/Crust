import MoulinUnaided.Proof.Shared.RowSpec
import MoulinUnaided.Proof.Whole.Channels.LateRowSpec
import MoulinUnaided.Whole.Parts.Family
open Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Committees.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Move Code)
open MoulinUnaided.Engine.Shared (simulator solving)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Up toKem toTable toPair)
open MoulinUnaided.Whole.DigestLayer.OnHosts (In coded asked)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply Values Unset Strings Points Sparse marks text naming)
open Common (Layer Nothing onBelow)
open Common.Hop (Solver)
open Moulin.Proof.Late (Shape Bytewise)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (s : Split G) (k : Kit G) (last : α → Box.State G → X Bool)
abbrev toCoins (x : Fin (s.n + 1)) :=
  CrsLayer.plain (F := ProtocolLayer.face G) (α := α) (s.D x) DigestLayer.sidOf (fun no => (recOf no).run) k.nb
abbrev own (x : Fin (s.n + 1)) (out : α → Sim G → Box.Boxed Output) := CheckKeys.own (G := G) Store.ring (KeyStore.withTrapdoors (s.D x)) out
def All (p : ∀ {G : Setup} {α : Type}, Split G → Kit G → (α → Box.State G → X Bool) → Prop) : Prop :=
  ∀ (G : Setup) (s : Split G) (k : Kit G) (α : Type) (last : α → Box.State G → X Bool), p s k last

def Profiles : Prop := All fun {G α} s k last => ∀ x,
  let Φ := world s k last; let acts := marks (F := ProtocolLayer.face G) Ask.isOra; let moves := Move.isOra (hubs G (s.D x))
  Shape (taking (β := α) k Φ) (isOra k Φ) Up.isOra (fun _ => ()) id 0 1 ∧
  Shape (toKeys k Φ) Up.isOra (net k Φ).free (fun _ => ()) id 1024 2 ∧
  Shape (toLine k Φ x) (net k Φ).free acts (fun _ => ()) id 12288 6 ∧
  Shape (toCoins (α := α) s k x) acts moves (·.2.2) (max · 1) 1 5 ∧
  Shape (simulator (F := coordinator (Keyed G (s.D x))) (α := α) (naming (s.D x) (eng G)) (rules G k.nb)) moves (hubs G (s.D x))
    (fun _ => ()) id 0 1 ∧
  Shape (keeping (Keyed G (s.D x)) α) (hubs G (s.D x)) (Ask.isOra ·.1) (fun _ => ()) id 0 1 ∧
  ∀ out : α → Sim G → Box.Boxed Output, (∀ c b m, Law.Calls c (out b m) 1) →
    Shape (own s x out) (Ask.isOra ·.1) Moulin.Proof.Box.Call.isOra (fun _ => ()) id (131 * 1024) (131 * 32)

abbrev Chained (G : Setup) := In (eng G) (Item G) Long (Vec 5 Fq) Long
def coding (ι : Type) : Layer Unit (fun y : ι × Public k.N × Chained G => y.2.2.Val) Bool Unit (Bytewise ι) Bool :=
  ⟨Unit, Empty, Nothing, fun z => z.elim, fun i => pure (i, ()),
    fun y u => (·, u) <$> (DigestLayer.OnHosts.ask k.A y).via fun z => call (Sum.inl z), fun b _ => pure b⟩
def searching (ι : Type) : Layer Unit (fun y : ι × Public k.N × Chained G => y.2.2.Val) Bool Unit Nothing
    (List (Public k.N × Chained G)) :=
  ⟨List (Public k.N × Chained G), _, Bytewise ι, fun _ => unif _, fun i => pure (i, []),
    fun y l => Hop.lower ((·, y.2 :: l) <$> DigestLayer.OnHosts.ask k.A y), fun _ l => pure l⟩
variable {s k} in
def points {x : Fin (s.n + 1)} (t : (toCoins (α := α) s k x).σ) : CrsLayer.Points (eng G) :=
  ((t.2.2.1, t.2.1.notes.sent.length), t.2.2.2.1, t.2.1.moments.length)
abbrev Core (α : Type) (x : Fin (s.n + 1)) (ι : Type) := Layer ((Store (s.D x) (eng G) × Unit) × Moulin.Engine.Crs (naming (s.D x) (eng G)).N)
  (Move.Reply (F := coordinator (Keyed G (s.D x)))) α ι Nothing Bool
end MoulinUnaided.Whole.Committees.Solvers
