import Graupel.Proof.IdealKeygen.Resharing.Base
import Graupel.Proof.Resharing.Release.Mirror
open Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the games and the hops -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (floods)
open Graupel.Reshare.Out (Cells cell keeping)
open Graupel.Tamper (Change any passing)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Choice Correct relayed drawing blank bare halves)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The games above the simulation -/
/-- The chance of the whole game with the tail t, on the cells of hidden keys. -/
def worth (t : Tail F (Cells L kem.CT)) (A : Adversary F) : ℝ := (lazy Out.Cells.law (whole F C cell t A) (fun _ => none) true).toReal
def staged (fin : (F : Prims E L kem.CT) → Release.Final F) (n : ℕ) := worth F C (tail F C (fun F _ => keeping F C n) fin)
abbrev apart (F : Prims E L kem.CT) : Release.Final F := Release.verdict F (Apart F)
abbrev both (F : Prims E L kem.CT) : Release.Final F := Release.verdict F (Both F)
def sorted := worth F C (tail F C (fun F => Runs.sorting F C) Release.strictly)

/-! ## The games below it -/
variable (E) in
abbrev store (d : Change) := d.store E (L.t 0) (L.n 0) (bad C 0)
def listing := relayed (D := Choice) (passing (Graupel.Release.control (rosters E C) (links F C) caps) Wide.Call.isOra any ((none, []), [])
  id fun (d : Change) s => pure ((d.below s.1.1, s.1.2), s.2)) (onBelow Wide.Call.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, (IdealKeygen.below b s.2.1.1, s.2.1.2), s.2.2)
def sharing := let L := Graupel.Release.shares (rosters E C) (links F C) caps (2 ^ 32)
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E C d κ s.1, s.2)
def middle := let L := Graupel.Release.middle (rosters E C) (links F C) caps (2 ^ 32)
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E C d κ s.1, s.2)
variable (E)
def guard := relayed (D := Choice) (passing (Graupel.Release.guard (rosters E C)) Up.Held.Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)) (onBelow Up.Held.Ask.isOra) any (Prod.map bare id) halves fun κ s => (s.1, κ, s.2.2)
def holders := let L := Graupel.Release.holders (rosters E C) caps (2 ^ 32) Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Ask.isOra id id fun d κ s => store E C d κ s
def handed := let L := Graupel.Release.handed (rosters E C) caps (2 ^ 32) Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Ask.isOra id id fun d κ s => store E C d κ s
def offsets := relayed (D := Choice) (passing (Graupel.Release.passing (Reductions.toHeld (rosters E C) (Sign.Output × List Bytes))
    (Up.Keys engine)) Up.Held.Ask.isOra any (none, []) id
  fun (d : Change) s => pure ⟨d.below s.T, d.disks E (L.t 0) (L.n 0) (bad C 0) 0 s.d, s.y⟩) (onBelow Up.Held.Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨IdealKeygen.below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def summed := let L := Graupel.Release.held (rosters E C) caps (2 ^ 32) Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Graupel.Release.asks (rosters E C) caps (2 ^ 32) Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
variable {E}

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (_ : Finset (Seat L)), Adversary F → Prop) : Prop :=
  ∀ E L kem F C A, Fits C → p E L kem F C A
def Layered : Prop := Always fun _ _ _ F C A => forge F C Opens A ≤ collision F ((toCollision F C).run A ()) + 1 / 2 ^ 321 +
  Game.chance (real F C fitting) (caller F C A)
def Tests : Prop := Always fun _ _ _ F C A => ∀ M : ℕ, Sends (isOracle F) A M →
  ∀ x, Law.Calls (·.2 matches .test ..) (caller F C A x) (256 * (M + 2))
def Flat : Prop := Always fun _ _ _ F C A => Game.chance (named F C 1 sound) (caller F C A) ≤ staged F C apart 1 A
def Coins : Prop := Always fun _ _ _ F C A => staged F C apart 1 A ≤ staged F C apart 2 A + 1 / 2 ^ 255
def New : Prop := Always fun _ _ _ F C A => staged F C apart 2 A ≤ staged F C both 2 A + 1 / 2 ^ 440
def Placed : Prop := Always fun _ _ _ F C A => staged F C both 2 A ≤ staged F C both 3 A
def Mus : Prop := Always fun _ _ _ F C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F) A → Sends (isOracle F) A M →
  staged F C both 3 A ≤ staged F C Release.strictly 3 A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Sorted : Prop := Always fun _ _ _ F C A => staged F C Release.strictly 3 A ≤ sorted F C A
def Mirrors : Prop := Always fun _ _ _ F C A => sorted F C A ≤
  (Commit.real (Up.seals caps engine.toEngine)).chance ((sharing F C).run ((listing F C).run ((toWide F C).run A)))
def Fitting (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT) (_ : Finset (Seat L)), Prop) : Prop :=
  ∀ E L kem F C, (rosters E C).Fits → p E L kem F C
def Waits : Prop := Fitting fun _ _ _ F C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((sharing F C).run ((listing F C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ C) (links F C))).chance ((middle F C).run ((listing F C).run B))
def Agrees : Prop := Fitting fun E _ _ F C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ C) (links F C))).chance ((middle F C).run ((listing F C).run B)) ≤
    (once Up.Draws.dist false).chance ((holders E C).run ((guard E C).run ((toHanded F C).run ((control F C).run B))))
def Freshly : Prop := Fitting fun E _ _ _ C => ∀ B, (once Up.Draws.dist true).chance ((holders E C).run B) ≤ Game.chance (handed E C) B
def Relayed : Prop := Fitting fun E _ _ _ C => ∀ B, Game.chance (handed E C) B ≤ Game.chance (summed E C) ((offsets E C).run B)
variable (E) in
/-- The keys for which some draw and change pass the test and miss the bounds on phases have chance at most e. -/
def Seldom (e : ℝ) : Prop := chance (Two.Actual.keys engine) (fun κ => ∃ c : Choice, ∃ κ' ∈ (c.low κ).support, ∃ d : Change,
  d.passes κ' ∧ ¬ (rosters E C).Exact (d.low κ')) ≤ .ofReal e
def Ranged : Prop := ∀ (E : Evaluator) (L : Line) (C : Finset (Seat L)) ε, 0 ≤ ε → Correct E ε → Seldom E C (ε + 2 ^ (-194 : ℝ))
def Hop5 : Prop := Fitting fun E _ _ _ C => ∀ e, 0 ≤ e → Seldom E C e → ∀ B, Game.chance (summed E C) B ≤
  (floods (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) SumRequest.real).chance ((asks E C).run B) + e
def Known : Prop := Fitting fun E _ _ _ C => ∀ B,
  (floods (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E C).run ((offsets E C).run ((guard E C).run B))) ≤
    Game.chance IdealKeygen.sign ((toSign E C).run ((toHeld E C).run B))
/-- The players, the layer for picked keys and the stores are the whole game, with the stores started on the picked keys. -/
def Chain : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (Z β γ : Type) (V : Z → Type)
  (ν : (z : Z) → PMF (V z)) (level : ℕ) (strict : Bool)
  (use : Name L kem.CT → Option (Site L) → (x : PrfIn kem.CT) → Prog (Empty ⊕ Z) (Two Common.Nothing V) x.Ans)
  (fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β) (lost : β)
  (fin' : β → Vault L kem.CT → γ) (ψ : γ → Bool) (A : Adversary F), (∀ v, ψ (fin' lost v) = false) →
  (∀ a v ring, fin' a { v with ring := ring } = fin' a v) →
  Common.odds (ψ <$> (((playing F C fin lost).comp (picking F C β)).comp (stores F C ν level strict use fin')).run A ()) =
    (lazy (Common.laws Oracles.dist ν) (whole F C cell (fun s q => run (s.prims F) C cell (fun _ x (t : Out.Lasting L kem) =>
        (fun y => (y.1, t.1, y.2)) <$> vault (s.prims F) C level strict (means t.1 fun n o x => Out.boxed (use n o x)) x t.2)
      s.κ s.k.1 s.x (s.k, .start C level s.k.2) q >>= fun r => (fun a => ψ (fin' a r.2.1.2.1.2)) <$> (fin _ r.1 r.2.1.1 r.2.2).via cell) A)
      (fun _ => none) true).toReal
/-- The real run after the change, in the game for the primitives of the scene. -/
def played (test : Tamper.Release.Test E) : Tail F Oracles.Ans := fun s q => let F' := s.prims F
  q.serve (fun x (w : Config (scheme F') × List (Release.Entry L) × List Digest) => let core (i : Seat L) := (w.1.state i).1
      (fun r => (r.1, r.2, entries F' test s.κ core x r.1 ++ w.2.1, handles F' core x r.1 ++ w.2.2)) <$> (model F').answer x w.1)
    (⟨⟨(s.κ.table, s.k.1), C.toList.map .corrupt⟩, fun i => (cores F' s.k.1 s.κ.table s.x i, s.k.2 i, s.k.1), ()⟩, [], []) >>= fun r =>
    (fun b => decide ((∀ y ∈ s.handle, y ∉ r.2.2.2) ∧ b)) <$> (model F').forged 4 (Release.Unsigned F' r.2.2.1) r.1 r.2.1
/-- The game is the whole game with this tail. -/
def Moved : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) test (A : Adversary F),
  forge F C test A = (lazy Oracles.dist (whole F C call (played F C test) A) (fun _ => none) true).toReal
/-- No step hashes an input that names a dealt key. -/
def Silent : Prop := ∀ (E : Evaluator) (L : Line) (CT EK : Type) (c : Core E L) (r : ℕ) (x : Command (types L EK) ⊕ Input ⊕ Msg CT),
  Law.Calls (· matches .hash (.inl (.sharing ..))) (c.step r x) 0
open Reshare.Mirror in
/-- The simulation from the start of all runs, for any primitives, any shares x and any stores. The game below stores the
honest shares, and the layer holds x', which is 0 at honest parties. -/
def Simulated : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (g : Tables F C) (κ : Keys)
  (x x' : Party → RQ) (k : Rings L kem) (q : Player F), Fits C → (rosters E C).Short κ.below κ.below.table →
  (∀ i, (0, i) ∉ C → x' i = 0) →
  fixed (g.cells κ.below) (run F C cell (Runs.sorting F C) κ k.1 x (k, .start C 6 k.2) q >>= Release.judged F (Release.strictly F)) true ≤
    Hop.val (g.rightFree κ.below).host (g.rightFree κ.below).fin q
      ((k, ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ.table x', ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩),
        (g.bare κ.below).low.beside (g.up κ.below ⟨(Mirror.added E C, ⟨0, fun _ => .gone, fun r name i =>
          if r = 0 ∧ name = 0 ∧ (rosters E C).targets.Honest 0 i then some (x i) else none, fun _ => none⟩), []⟩
          (Graupel.Mirror.floor E (L.t 0) (L.n 0) (bad C 0))) [])
structure Hops : Prop where
  (layered : Layered) (tests : Tests) (flat : Flat) (coins : Coins) (new : New) (placed : Placed) (mus : Mus) (sorted : Sorted)
  (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (freshly : Freshly) (relayed : Relayed) (ranged : Ranged) (hop5 : Hop5)
  (known : Known)
end Graupel.Reshare.AfterKeygen
