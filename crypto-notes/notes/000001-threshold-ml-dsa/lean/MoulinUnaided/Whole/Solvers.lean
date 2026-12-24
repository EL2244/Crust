import Moulin.Proof.Chain.SpecUnroll
import Moulin.Proof.Chain.WitSpecRows
import Moulin.Proof.Gauss.Spec.Rows
import MoulinUnaided.Proof.Whole.Committees.OneRowSpec
import MoulinUnaided.Proof.Whole.Committees.WideRowSpec
import MoulinUnaided.Whole.Game
/-! # The solvers make few calls

For each solver of the bounds on forgery and on shares: how many calls it makes for an oracle call and for a message,
which stored values it reads, and that it is a quantum program around a quantum adversary. -/
open Shared.Gauss Moulin.Engine Moulin.Proof Moulin.Proof.Unroll MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Code Task Move)
open MoulinUnaided.Engine.Shared (simulator solving)
open MoulinUnaided.Whole.Pairwise.KemCode (Val)
open MoulinUnaided.Whole.Pairwise.OnHosts (Slot Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (toKem toTable toPair)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded asked)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply Values Points Unset Strings Sparse text naming)
open MoulinUnaided.Whole.Parts.Sizes.Solvers (making work)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open _root_.Common (Layer Sends Nothing onBelow)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
open Moulin.Proof.Unroll (Unrolls Kept)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → Box.X Bool)

def deep (k : Kit G) : ℕ := 4144362 + 1020 * k.c + 2 * making k
def Link {ι Q' β : Type} {R' : Q' → Type} (L : Layer (Input k.base) (Two (Up.Reply (net l k last) k.N) Pairwise.KemCode.Val) α ι R' β)
    (o : Q' → Bool) (F : Player l k last → ι → Prog Q' R' β) (data : L.σ → Values) : Prop :=
  let U := (registering l k last).comp L
  Solver U (mark l k last) o F (data ·.2) Unset 1 (deep k) False ∧
  Unrolls U (mark l k last) o (data ·.2) Unset 2 (deep k)
def Row {ι Q' β D : Type} {R' : Q' → Type} (L : Layer Unit (Told l k last) α ι R' β) (o : Q' → Bool)
    (F : Player l k last → ι → Prog Q' R' β) (data : L.σ → D) (fits : D → Prop) (w : ℕ) : Prop :=
  let U := (ahead l k last).comp ((toMat l k last).comp L)
  Solver U (mark l k last) o F (data ·.2.2) fits 2 (w + 2 * work k) False ∧
  Unrolls U (mark l k last) o (data ·.2.2) fits 3 (w + 2 * work k)

abbrev kem (c : Pairwise.OnHosts.Slot k.N) := toKem k.K (code l k last) k.nb (through k.base) (seen l k last) c
abbrev table := toTable k.K (code l k last) k.nb (through k.base) (seen l k last)
abbrev pair := toPair k.K (code l k last) k.nb (through k.base) (seen l k last)
abbrev hashed := let Φ := family l k last
  DigestLayer.OnKeys.atop Φ.B k.A (telling G) k.nb Φ.route Φ.Λ (fun _ => []) fun p _ t => pure (decide
    ((k.A p).Collides ((k.A p).found ((List.finRange 1).flatMap fun x => (t.lines x).1.1.hashed (k.A p) Φ.B))))
def Seeded : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)),
  Solver m.solver (mark l k last) (fun _ => false) m.solver.run (values ·.1.2.2.2.2.1) Unset 1 (deep k) False ∧
  Unrolls m.solver (mark l k last) (fun _ => false) (values ·.1.2.2.2.2.1) Unset 2 (deep k)
def Links : Prop :=
  (∀ c, Link l k last (kem l k last c) Sum.isRight (forKem · c) (values ·.2.2.2.1)) ∧
  Link l k last ((table l k last).comp (Solvers.coding k.base _)) (fun _ => false)
    (fun A => coded k.A (forTable A)) (values ·.1.2.2.2.1) ∧
  Link l k last ((pair l k last).comp (Solvers.coding k.base _)) (fun _ => false)
    (fun A => coded k.A (forPair A)) (values ·.1.2.2.2.1) ∧
  Link l k last ((table l k last).comp (Solvers.searching k.base _)) (fun _ => false)
    (fun A _ => asked k.A (forTable A)) (values ·.1.2.2.2.1) ∧
  Link l k last ((pair l k last).comp (Solvers.searching k.base _)) (fun _ => false)
    (fun A _ => asked k.A (forPair A)) (values ·.1.2.2.2.1) ∧
  Row l k last (hashed l k last) (fun _ => false) (fun A => (hashed l k last).run (keyless A))
    (fun t => (t.2.lines 0).2.1.2.2.2.2.1) Unset 258783
def Asked : Prop := let n (N : ℕ) := 132096 * (N + 4)
  (∀ c (A : Player l k last) N, Sends (mark l k last) A N → ∀ i, Law.Calls (!Sum.isRight ·) (forKem A c i) (n N)) ∧
  Top.Asks (fun A : Player l k last => coded k.A (forTable A)) (mark l k last) n ∧
  Top.Asks (fun A : Player l k last => coded k.A (forPair A)) (mark l k last) n ∧
  ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) Inv d,
    m.layer.Steps (mark l k last) (onBelow fun _ => true) Inv d → Top.Asks m.solver.run (mark l k last) fun N => d * (N + 2)
def Sent : Prop := ∀ c t, let U := (registering l k last).comp (kem l k last c)
  (∀ p, U.host (.inr (.inr p)) t = .ask (.inl (.inr (.inr p))) fun r => .ret (r, t)) ∧
  (∀ x, U.host (.inr (.inl x)) t = .ask (.inl (.inr (.inl (x.elim List.ofFn List.ofFn)))) fun r => .ret (r, t)) ∧
  ∀ y, U.host (.inl (.act (.ora (ora l k last (.h y))))) t =
    .ask (.inl (.inr (.inl y))) fun r => .ret (some (some (some ((r, none), []), [])), t)
def Named : Prop := ∀ A : Player l k last, Late.Names (Fintype.card (Pairwise.OnHosts.Slot k.N)) (forPair A ()) ∅

variable (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α)
abbrev lower {ι Q' β : Type} {R' : Q' → Type} (x : Fin 128) (L : Layer Unit (Committees.Reply G) α ι R' β) :=
  (toFlat l k last).comp ((apart l k.nb last (idle x) x name).comp L)
def Planters : Prop := ∀ x (ι : Type) n (c : ι → M (Option (Supply (but x) (eng G)))),
  let L := text (but x) DigestLayer.sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G k.nb) n c
  Row l k last (lower l k last idle name x L) (fun _ => false) (fun A => L.run (lined idle name A x)) (·.2.2.1.2.2.2.2.1)
    (CrsLayer.Strings · n) 1479513
omit l last idle name in
def points {k : Kit G} {x : Fin 128} (t : (toCoins (α := α) k x).σ) : CrsLayer.Points (eng G) :=
  ((t.2.2.1, t.2.1.notes.sent.length), t.2.2.2.1, t.2.1.moments.length)
def Engine {ι : Type} (x : Fin 128) (L : Layer ((Store (but x) (eng G) × Unit) × Crs (naming (but x) (eng G)).N)
    (Move.Reply (F := coordinator (Keyed G (but x)))) α ι Nothing Bool) : Prop :=
  Row l k last (lower l k last idle name x ((toCoins k x).comp L)) (fun _ => false) (fun A => L.run (coinless idle name A x))
    (fun t => points t.2.2.1) Sparse 2388386
def Engines : Prop := ∀ x,
  let E := coordinated (pulled (ProtocolLayer.bound false last) Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G)
  (∀ n, Engine l k last idle name x (Engine.Shared.forTrapdoor ν (rules G k.nb) E n)) ∧
  ∀ (ι : Type) i back (pre : ι → M (Crs ν.N × Code (eng G))),
    Engine l k last idle name x (solving ν (rules G k.nb) E i back pre)
def Solved : Prop := Seeded l k last ∧ Links l k last ∧ Asked l k last ∧ Planters l k last idle name ∧ Engines l k last idle name
def Signer {Q' β : Type} {R' : Q' → Type} (x : Fin 128) (r : ℕ) (out : α → Sim G → Box.Boxed Box.Output)
    (L : Layer Mat Chain.Ask.Reply Chain.Claim (Mat × Vec 6 Fq) R' β) (cells : L.σ → Chain.Cover) (o : Q' → Bool) : Prop :=
  let U := (ahead l k last).comp ((Chain.Wide.planted G.caps (above l k last idle name out x r) (Whole l k last)).comp L)
  let w := 29561441658 + work k
  let data (t : U.σ) := ((points t.2.1.1.1.2.2.1, (t.2.1.1.2.1, t.2.1.1.2.2.1), t.2.1.2), cells t.2.2)
  Solver U (mark l k last) o (fun A => L.run ((down l k last idle name out x r).run A)) data
    (fun d => Sparse d.1.1 ∧ Chain.Written G.caps d.2) 1 w False ∧
  Unrolls U (mark l k last) o data (fun d => Sparse d.1.1 ∧ Chain.Written G.caps d.2) 2 w

omit last name in
def Signing : Prop := let C := G.caps
  (∀ New, Solved l k (verdict New) idle onClaim ∧ ∀ x r,
    Signer l k (verdict New) idle onClaim x r forged (Chain.toKey C) (·.set) (fun _ => false) ∧
    Signer l k (verdict New) idle onClaim x r forged (Chain.toSis C) (·.set) fun _ => true) ∧
  Solved l k leaked idle onLeak ∧ ∀ x r, Signer l k leaked idle onLeak x r Sim.leak (Chain.toKey C) (·.set) fun _ => false
omit l k last idle name in
def Rows : Prop := ∀ (G : Box.Setup) l (k : Kit G) idle, k.K.Costs k.c → k.K.Blank → Signing l k idle

def Given (x : Call l k last) (r : Reply l k last x) : Prop := let Γ := game l k last
  ∃ t, ∃ g : ∀ y, Unroll.Kept Γ y, (r, t) ∈ (fixed (fun y => (g y).1) (Γ.host x t)).support
def Housed : Prop := ∀ (I' Q' α' T : Type) (R' : Q' → Type) (L : Layer (Input k.base) (Reply l k last) α I' R' α') o'
    (data : L.σ → T) fits j w, Nonempty α →
  (Unrolls L (mark l k last) o' data fits j w →
    ∃ (A : Machine l k last) (enc : ∀ x, Reply l k last x → A.S.V) (side : ∀ y, Unroll.Kept L y → A.S.V),
      (∀ x, mark l k last x → Set.InjOn (enc x) {r | Given l k last x r}) ∧
      (∀ y, Unroll.Called L (mark l k last) y → Injective (side y)) ∧ A.Usual (mark l k last) enc 1 1 0 ∧
      ¬ A.Usual (mark l k last) enc 0 1 0 ∧ Sends (mark l k last) (fun i => (A.tree i).skel) 0 ∧
      ((∀ y, Nonempty (R' y)) → ∃ host : ∀ y, Unit → PMF (Unroll.Kept L y × Unit), Quantum.Still (Sum.elim o' fun _ => true) host)) ∧
  ¬ Chain.Inside L (mark l k last) o'
omit l k last idle name in
def Shown : Prop := Rows ∧ ∀ (G : Box.Setup) (α : Type) l (k : Kit G) (last : α → State G → Box.X Bool),
  Sent l k last ∧ Named l k last ∧ Housed l k last
end MoulinUnaided.Whole.Real.Solvers
