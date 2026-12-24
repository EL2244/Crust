import Moulin.Proof.Chain.Unroll
import Moulin.Proof.Majority.Roster.Hubs
import MoulinUnaided.Proof.Shared.RowAfter
import MoulinUnaided.Proof.Shared.RowCells
import MoulinUnaided.Proof.Shared.RowMid
import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Committees.AboveTop
import MoulinUnaided.Proof.Whole.Committees.EndsCount
import MoulinUnaided.Proof.Whole.Committees.KeyRows
import MoulinUnaided.Proof.Whole.Committees.WideRowSpec
import MoulinUnaided.Proof.Whole.Committees.WorldShare
open Common.Hop Moulin.Proof.Box Moulin.Proof.Late Moulin.Proof.Unroll MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Shapes
noncomputable section
namespace MoulinUnaided.Whole.Committees.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply Values Unset Strings Sparse naming)
open MoulinUnaided.Whole.Parts.Solvers (Room inOra inCell acts counts open_hub small_bound)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (tools lasts)
open Common.Hop (Solver)
open Shared.Gauss.Top (Owed Credit)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Late (Shape)
open Moulin.Proof.Unroll (Small Unrolls small_zero small_all small_none kept_of)
variable {G : Box.Setup} {α : Type} (s : Split G) (k : Kit G) (last : α → State G → X Bool) (x : Fin (s.n + 1))
abbrev moves := Move.isOra (hubs G (s.D x))
abbrev boxer := Engine.Shared.simulator (F := Relaxed.coordinator (Keyed G (s.D x))) (α := α) (CrsLayer.naming (s.D x) (eng G)) (rules G k.nb)
abbrev free := (net k (world s k last)).free

theorem leads_of {I Q β I' Q' β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {o o' c w m}
    (h : Moulin.Proof.Late.Shape L o o' (fun _ => ()) c w m) : ShapedAbove L o o' (fun _ => ()) (fun _ => True) c w m 2 False :=
  let ⟨⟨_, r⟩, a, b⟩ := h
  ⟨_, _, r, a, b, fun _ _ => trivial, False.elim⟩
theorem plays : Moulin.Proof.Late.Shape (toLine k (world s k last) x) (free s k last) (acts G) (fun _ => ()) id 12288 6 ∧
    (net k (world s k last)).Costs 0 1 :=
  let ⟨b1, b2, b3, b4, b5⟩ := world_counts s k last counts
  let ⟨c1, c2, c3, c4⟩ := DigestLayer.Lines.Ends.passing (eng G) _ _ _ _ _ _ α _ _ s.n _ (world s k last).B k.A k.nb s.route (lines s k last)
    (drawn k) (·.pk) (ask k last) x 2 2048 b1 b2 b3 b4 b5
  ⟨⟨c1, c2, c3⟩, c4⟩
theorem costs : (net k (world s k last)).Costs 0 1 := (plays s k last 0).2
theorem shape_taking : Moulin.Proof.Late.Shape (taking (β := α) k (world s k last)) (isOra k _) Up.isOra (fun _ => ()) id 0 1 :=
  ⟨⟨_, taking_reads k _⟩, taking_calls k _, taking_sends k _⟩
theorem shape_keys : Moulin.Proof.Late.Shape (toKeys k (world s k last)) Up.isOra (free s k last) (fun _ => ()) id 1024 2 :=
  (Pairwise.OnHosts.passing (eng G) _ _ _ α _ k.N k.K ((s.n + 1) * k.nb) (through k)).1 _ 0 1 (costs s k last)
theorem shape_keeping : Moulin.Proof.Late.Shape (keeping (Keyed G (s.D x)) α) (hubs G (s.D x)) (Join.Ask.isOra ·.1) (fun _ => ()) id 0 1 :=
  (Maj.hubs _ _ α (SeedLayer.pulled (ProtocolLayer.bound false fun _ _ => pure false) Store.ring (KeyStore.withTrapdoors (s.D x)))
    (Join.Ask.isOra ·.1)).2.2.2
theorem profiles [coins : Fact CrsLayer.Passing] : Profiles := fun G s k α last x =>
  ⟨shape_taking s k last, shape_keys s k last, (plays s k last x).1, coins.out _ _ _ _ _ _ _ _,
    ⟨⟨_, Shapes.reads _ open_hub _⟩, steps _ open_hub _ _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
      steps _ open_hub _ _ fun _ _ => Bool.toNat_le _⟩, shape_keeping s x, (passing G α _ _ _ _).2.1⟩
theorem leads_coins [coins : Fact CrsLayer.Passing] :
    ShapedAbove (toCoins (α := α) s k x) (acts G) (moves s x) points Sparse (max · 1) 1 5 2 False :=
  Rows.leads_plain _ _ _ _ _ coins.out 2
theorem leads_boxing : ShapedAbove (boxer (α := α) s k x) (moves s x) (hubs G (s.D x)) (fun _ => ()) (fun _ => True) id 0 1 2 False :=
  leads _ open_hub _ 2
theorem leads_keeping : ShapedAbove (keeping (Keyed G (s.D x)) α) (hubs G (s.D x)) (Join.Ask.isOra ·.1) (fun _ => ()) (fun _ => True)
    id 0 1 2 False := leads_of (shape_keeping s x)
theorem leads_own {out : α → Sim G → Box.Boxed Output} (h : ∀ c b m, Law.Calls c (out b m) 1) :
    ShapedAbove (own s x out) (Join.Ask.isOra ·.1) Moulin.Proof.Box.Call.isOra (fun _ => ()) (fun _ => True) id (131 * 1024) (131 * 32) 2 False :=
  leads_of ((passing G α _ _ _ _).2.1 out h)
theorem small_coins [Fact CrsLayer.Passing] : Moulin.Proof.Unroll.Small (toCoins (α := α) s k x) (acts G) (moves s x) (Room G) :=
  small_all ((leads_coins s k x).profile tools) fun z => kept_of (inCell z)
theorem small_boxing : Moulin.Proof.Unroll.Small (boxer (α := α) s k x) (moves s x) (hubs G (s.D x)) (Room G) :=
  Moulin.Proof.Unroll.small_zero ((leads_boxing s k x).profile tools) rfl
theorem small_keeping : Moulin.Proof.Unroll.Small (keeping (Keyed G (s.D x)) α) (hubs G (s.D x)) (Join.Ask.isOra ·.1) (Room G) :=
  Moulin.Proof.Unroll.small_zero ((leads_keeping s x).profile tools) rfl
theorem small_own {out : α → Sim G → Box.Boxed Output} (h : ∀ c b m, Law.Calls c (out b m) 1) :
    Moulin.Proof.Unroll.Small (own s x out) (Join.Ask.isOra ·.1) Moulin.Proof.Box.Call.isOra (Room G) := Moulin.Proof.Unroll.small_zero ((leads_own s x h).profile tools) rfl

end MoulinUnaided.Whole.Committees.Solvers
