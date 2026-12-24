import Graupel.Proof.IdealKeygen.Resharing.Plan
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Strong.Release.MirrorRight
import Graupel.Reshare.Strong.Proof.Picks
import Graupel.Reshare.Strong.Statement.Dealt
import Graupel.Reshare.Strong.Statement.Generated
open Graupel.Proof
/-! # Graupel across resharing, the strong form by points: the games and the hops -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (floods)
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Reshare.Out (Cells cell keeping)
open Graupel.Reshare.Release (Entry)
open Graupel.Reshare.AfterKeygen (Rings)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The last steps -/
abbrev apart (F : Prims E L kem.CT) : Release.Final F := verdict F (Apart F)
abbrev both (F : Prims E L kem.CT) : Release.Final F := verdict F (Both F)
/-- The verdict, and no other message has the μ of the named one. -/
def strictly (F : Prims E L kem.CT) : Release.Final F := fun f g l => do
  let b ← verdict F (Both F) f g l
  let μ (m : Bytes) : Prog Oracles Oracles.Ans Bytes := digest (fun x => call (Sum.inl (Oracle.H x))) g.log.pub.1.pk m
  let own ← μ f.msg
  let others ← (Out.others F f g.log).mapM μ
  pure (b && decide (own ∉ others))
/-- The same, in two forms, on the cells of hidden keys. -/
def last0 (strict : Bool) (f : Forgery (types L kem.EK)) (w : (Players F × Out.Lasting L kem × Flags L) × List (Entry L)) :
    Prog _ (Cells L kem.CT) Bool := (verdict F (Both F) f w.1.1 w.2).via cell >>=
  Out.closing strict (sound · w.1.2.1.2) w.1.1.log.pub.1.pk f.msg (Out.others F f w.1.1.log)

/-! ## The simulation -/
variable {F C} in
/-- The games below the layer toWide at a family of tables, with the last messages and the picked points. -/
def rightList (g : Mirror.Tables F C) (κ : Up.Keys engine) := (g.bare κ).low.listing.under (toWide F C) g.side
open Reshare.Mirror in
/-- The simulation from the start of all runs, for any primitives, any shares x and any stores. The game below stores the
honest shares, and the layer holds x', which is 0 at honest parties. The record is read under the opening key. -/
def Simulated : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (g : Tables F C) (κ : Keys)
  (x x' : Party → RQ) (k : Rings L kem) (q : AfterKeygen.Player F), Fits C → (rosters E C).Short κ.below κ.below.table →
  (∀ i, (0, i) ∉ C → x' i = 0) →
  fixed (g.cells κ.below) (AfterKeygen.run F C cell (Runs.sorting F C) κ k.1 x (k, .start C 6 k.2) q >>= Release.judged F (strictly F)) true ≤
    Hop.val (rightList g κ.below).host (rightList g κ.below).fin q
      ((k, ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ.table x', ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩),
        (g.bare κ.below).low.booked (g.up κ.below ⟨(Mirror.added E C, ⟨0, fun _ => .gone, fun r name i =>
          if r = 0 ∧ name = 0 ∧ (rosters E C).targets.Honest 0 i then some (x i) else none, fun _ => none⟩), []⟩
          (Graupel.Mirror.floor E (L.t 0) (L.n 0) (bad C 0))) ([], []))

/-! ## A dealt key -/
namespace Dealt
/-- The real game, won by a packed list that goes beyond the released attempts. -/
def beyond (B : Adversary F) : ℝ := (course F C (onCiphertexts F)).success Strong.beyond B
def caller (B : Adversary F) := (Release.noting F C (apart F)).run B
def outer (B : Adversary F) : ℝ := collision F ((toCollision F C).run B ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run (caller F C B)) - (kems L kem false).chance ((toKem F C).run (caller F C B))) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run (caller F C B) ())
def sorted : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  .on Cells.law (Release.first0 F C) (Release.noted F (·.1) (Runs.sortedHost F C)) fun a w => Release.judged F (strictly F) (a, w)
def Always (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (_ : Finset (Seat L)), Adversary F → Prop) : Prop :=
  ∀ E L kem F C B, Fits C → p E L kem F C B
/-- Two signatures at one point solve MSIS, and otherwise the valid signatures are packed. -/
def Split : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Moves F)),
  (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forge F C (onCiphertexts F) A ≤ World.rom.msis65 ((solvers F C n).msis.run A) + beyond F C ((front F n).run A)
def Layered : Prop := Always fun _ _ _ F C B => beyond F C B ≤ collision F ((toCollision F C).run B ()) + 1 / 2 ^ 321 +
  Game.chance (real F C fitting) (caller F C B)
def Novel : Prop := Always fun _ _ _ F C B =>
  (Release.staged F C (apart F) 2).chance B ≤ (Release.staged F C (both F) 2).chance B + 1 / 2 ^ 440
def Placed : Prop := Always fun _ _ _ F C B => (Release.staged F C (both F) 2).chance B ≤ (Release.staged F C (both F) 3).chance B
def Mus : Prop := Always fun _ _ _ F C B => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle B → Sends Move.isOracle B M →
  (Release.staged F C (both F) 3).chance B ≤ (Release.staged F C (strictly F) 3).chance B + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Sorted : Prop := Always fun _ _ _ F C B => (Release.staged F C (strictly F) 3).chance B ≤ (sorted F C).chance B
def Mirrors : Prop := Always fun E _ _ F C B => (sorted F C).chance B ≤
  (Graupel.Release.Marks.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run B) + 2 ^ (-1248 : ℝ)
/-- Under exact replies of the hash and of the matrix, the packed list holds valid signatures with distinct commitments. -/
def Sounds : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Moves F)) v M i,
  Gives (trueAsk v i.1.rho M) (Sound v ⟨i.1.rho, M, high i.1.T⟩) ((Reductions.toHanded (rosters E C) (links F C) caps _).run
    ((Reductions.control (rosters E C) (links F C) caps _).run ((toWide F C).run ((front F n).run A))) i)
structure Hops : Prop where
  (split : Split) (layered : Layered) (novel : Novel) (placed : Placed) (mus : Mus) (sorted : Sorted) (mirrors : Mirrors)
  (sounds : Sounds)
end Dealt

/-! ## After the ideal key generation -/
namespace Generated
open Graupel.Tamper (Change any passing)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong (okBelow)
open Graupel.IdealKeygen (Choice relayed blank bare halves)
open Graupel.Release.Marks (Done)
open Graupel.Reshare.AfterKeygen (isOracle worth tail store Seldom Fitting)
abbrev Adversary := AfterKeygen.Adversary F
abbrev staged := AfterKeygen.staged F C
/-- The real game, won by a packed list that goes beyond the released attempts. -/
def beyond (B : Adversary F) : ℝ := (course F C Opens).success Strong.beyond B
def caller (B : Adversary F) := (toStores F C Opens).run B
def outer (B : Adversary F) : ℝ := collision F ((AfterKeygen.toCollision F C).run B ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run (caller F C B)) - (kems L kem false).chance ((toKem F C).run (caller F C B))) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run (caller F C B) ())
def sorted := worth F C (tail F C (fun F => Runs.sorting F C) strictly)
def listing := relayed (D := Choice) (passing (Graupel.Release.Marks.control (rosters E C) (links F C) caps) Wide.Call.isOra any
  ((none, [], []), []) id fun (d : Change) s => pure ((d.below s.1.1, s.1.2), s.2)) (onBelow Wide.Call.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, (IdealKeygen.below b s.2.1.1, s.2.1.2), s.2.2)
def sharing := let L := Graupel.Release.Marks.shares (rosters E C) (links F C) caps (2 ^ 32)
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E C d κ s.1, s.2)
def middle := let L := Graupel.Release.Marks.middle (rosters E C) (links F C) caps (2 ^ 32)
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E C d κ s.1, s.2)
variable (E)
def guard := relayed (D := Choice) (passing (Graupel.Release.Marks.guard (rosters E C)) Up.Held.Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)) (onBelow Up.Held.Ask.isOra) any (Prod.map bare id) halves fun κ s => (s.1, κ, s.2.2)
def holders := let L := Graupel.Release.holders (rosters E C) caps (2 ^ 32) Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Ask.isOra id id fun d κ s => store E C d κ s
def handed := let L := Graupel.Release.handed (rosters E C) caps (2 ^ 32) Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Ask.isOra id id fun d κ s => store E C d κ s
def offsets := relayed (D := Choice) (passing (Graupel.Release.passing (Reductions.toHeld (rosters E C) (Sign.Output × List Done))
    (Up.Keys engine)) Up.Held.Ask.isOra any (none, []) id
  fun (d : Change) s => pure ⟨d.below s.T, d.disks E (L.t 0) (L.n 0) (bad C 0) 0 s.d, s.y⟩) (onBelow Up.Held.Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨IdealKeygen.below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def summed := let L := Graupel.Release.held (rosters E C) caps (2 ^ 32) Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Graupel.Release.asks (rosters E C) caps (2 ^ 32) Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
variable {E}
def Always (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (_ : Finset (Seat L)), Adversary F → Prop) : Prop :=
  ∀ E L kem F C B, Fits C → p E L kem F C B
/-- The split, for the real run and for the run with ideal links. -/
def Split : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Reply F)),
  (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forge F C Opens A ≤ World.rom.msis65 ((onReal F C n).msis.run A) + beyond F C ((front F n).run A)
def IdealSplit : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Reply F)),
  (∀ x, Leaves (·.2.2.length ≤ n) (A x)) → let G := linked F C Opens
  G.success pointGoal A ≤ World.rom.msis65 ((solvers F C G n).msis.run A) + G.success Strong.beyond ((front F n).run A)
/-- The run with ideal links is the reduction to the PRF at level 6 against random functions. -/
def Functional : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (B : Adversary F),
  (linked F C Opens).success Strong.beyond B = (prfs F false).chance ((toPrf F C 6).run (caller F C B))
def Layered : Prop := Always fun _ _ _ F C B => beyond F C B ≤ collision F ((AfterKeygen.toCollision F C).run B ()) + 1 / 2 ^ 321 +
  Game.chance (real F C fitting) (caller F C B)
def Tests : Prop := Always fun _ _ _ F C B => ∀ M : ℕ, Sends (isOracle F) B M →
  ∀ x, Law.Calls (·.2 matches .test ..) (caller F C B x) (256 * (M + 2))
def Flat : Prop := Always fun _ _ _ F C B => Game.chance (named F C 1 sound) (caller F C B) ≤ staged F C apart 1 B
def Coins : Prop := Always fun _ _ _ F C B => staged F C apart 1 B ≤ staged F C apart 2 B + 1 / 2 ^ 255
def New : Prop := Always fun _ _ _ F C B => staged F C apart 2 B ≤ staged F C both 2 B + 1 / 2 ^ 440
def Placed : Prop := Always fun _ _ _ F C B => staged F C both 2 B ≤ staged F C both 3 B
def Mus : Prop := Always fun _ _ _ F C B => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F) B → Sends (isOracle F) B M →
  staged F C both 3 B ≤ staged F C strictly 3 B + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Sorted : Prop := Always fun _ _ _ F C B => staged F C strictly 3 B ≤ sorted F C B
def Mirrors : Prop := Always fun _ _ _ F C B => sorted F C B ≤ (Commit.real (Up.seals caps engine.toEngine)).chance
  ((sharing F C).run ((listing F C).run ((AfterKeygen.toWide F C).run B)))
def Waits : Prop := Fitting fun _ _ _ F C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((sharing F C).run ((listing F C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ C) (links F C))).chance ((middle F C).run ((listing F C).run B))
def Agrees : Prop := Fitting fun E _ _ F C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ C) (links F C))).chance ((middle F C).run ((listing F C).run B)) ≤
    (once Up.Draws.dist false).chance ((holders E C).run ((guard E C).run ((AfterKeygen.toHanded F C).run ((AfterKeygen.control F C).run B))))
def Freshly : Prop := Fitting fun E _ _ _ C => ∀ B, (once Up.Draws.dist true).chance ((holders E C).run B) ≤ Game.chance (handed E C) B
def Relayed : Prop := Fitting fun E _ _ _ C => ∀ B, Game.chance (handed E C) B ≤ Game.chance (summed E C) ((offsets E C).run B)
def Hop5 : Prop := Fitting fun E _ _ _ C => ∀ e, 0 ≤ e → Seldom E C e → ∀ B, Game.chance (summed E C) B ≤
  (floods (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) SumRequest.real).chance ((asks E C).run B) + e
def Sounds : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Reply F)) v M i,
  Gives (okBelow (okBelow (trueAsk v i.1.rho M))) (Sound v ⟨i.1.rho, M, high i.1.T⟩) ((AfterKeygen.toHanded F C).run
    ((AfterKeygen.control F C).run ((AfterKeygen.toWide F C).run ((front F n).run A))) i)
def Known : Prop := Fitting fun E _ _ _ C => ∀ B,
  (∀ v M i, Gives (okBelow (okBelow (trueAsk v i.1.rho M))) (Sound v ⟨i.1.rho, M, high i.1.T⟩) (B i)) →
  (floods (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E C).run ((offsets E C).run ((guard E C).run B))) ≤
    Game.chance IdealKeygen.Strong.sign ((AfterKeygen.toSign E C).run ((AfterKeygen.toHeld E C).run B))
structure Hops : Prop where
  (split : Split) (idealSplit : IdealSplit) (linked : Functional) (layered : Layered) (tests : Tests) (flat : Flat) (coins : Coins)
  (new : New) (placed : Placed) (mus : Mus) (sorted : Sorted) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees)
  (freshly : Freshly) (relayed : Relayed) (hop5 : Hop5) (sounds : Sounds) (known : Known)
end Generated
end Graupel.Reshare.Strong
