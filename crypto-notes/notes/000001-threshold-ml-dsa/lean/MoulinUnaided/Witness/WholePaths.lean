import MoulinUnaided.Proof.EngineWitness.PathPlan
import MoulinUnaided.Proof.Whole.Channels.LateWitSignSpec
import MoulinUnaided.Proof.Whole.Committees.OnePathSpec
import MoulinUnaided.Proof.Whole.Flat.WitSpec
import MoulinUnaided.Whole.Game
/-! # Paths through the whole game

States that the game can reach: the final check, a stored key and a signature that verifies. The paths use chosen
oracle values, with one stream for all inputs of XOF, leave H free at the points that the encapsulation scheme reads, and have their premises met by a toy scheme. -/
open Common.ExpandA Common.Hop Moulin.Proof MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece)
open MoulinUnaided.Whole.Pairwise (Given Wide)
open MoulinUnaided.Whole.Pairwise.KemCode (Table)
open MoulinUnaided.Whole.Pairwise.OnHosts (Slot Drawn)
open MoulinUnaided.Whole.DigestLayer.Seeded (Turn)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross)
open MoulinUnaided.Whole.Committees.Wit (idle Primed)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut)
open MoulinUnaided.Whole.Committees.Play (Honest Pairs)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool) (t : Table)

variable {l k last} in
def Unflagged (z : (game l k last).σ) : Prop :=
  let p := z.2.2.2.2.1.1; let all := z.2.2.2.2.1.2; let B := (family l k last).B
  z.2.2.2.2.2.lost = false ∧ ¬ Cross B k.A p (all.lines · |>.1.1) ∧ ∀ x, ¬ (all.lines x).1.1.Lost (k.A p) B

def relay (P : Finset (Party G)) : (x : Committees.OneWorld.Call (settled k t) (world l (settled k t) last)) →
    Prog (Call l k last) (Reply l k last) x.Reply
  | .take b => .ask (.inl (.take b)) .ret
  | .act (.go (x, y) e) => .ask (.inl (.act (.go (x, some (turn y)) (cut P e)))) fun r =>
      .ret (r.map fun a => ((a.1.1, a.1.2.1), a.2))
  | .act x => .ret (KemCode.refused x)
def clean : Game (Input k.base) (Reply l k last) Bool :=
  { game l k last with last := fun r z => pure (r && decide (Unflagged z)) }
def Gates : Prop := ∀ (G : Setup) l (k : Kit G) t
  (w : OnHosts.Host k.N → Wide) (v : OnHosts.Slot k.N → Pairwise.Block) b r,
  let d := OnHosts.Drawn.of (k.K.at t) w v; let ρ := k.number (k.index b) (r.shape d.pk)
  k.Ok → Primed (settled k t) d b r → Early l G ρ → ∀ h ∈ lead (G.on ρ), ∃ first script e, script.length = 21 ∧
    0 < (clean l k idle).chance fun _ => (Wit.steers l (settled k t) b first script e h).via (relay l k idle t (G.on ρ))
def Reached : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ ∀ t, ∀ u < 3, ∃ w v b r, let d := OnHosts.Drawn.of (k.K.at t) w v
  Primed (settled k t) d b r ∧ r.t = 3 ∧ r.size = 3 ∧ #(r.shape d.pk).C = u ∧
    ∀ l : Fin 127, u ≤ l.val → Early (.upTo l) G (k.number (k.index b) (r.shape d.pk))

abbrev Spot := (game l k last).σ × Tab (game l k last).V
variable {l k last}
def Moves (z : Spot l k last) (x : Call l k last) (r : Reply l k last x) (z' : Spot l k last) : Prop :=
  ((r, z'.1), z'.2) ∈ (lazyT (game l k last).ν (raise ((game l k last).host x z.1)) z.2).support
abbrev Follows : Spot l k last → Spot l k last → Prop := Relation.ReflTransGen fun z z' => ∃ x r, Moves z x r z'
def Opens (d : OnHosts.Drawn k.N) (b : Bytes) (ρ : ℕ) (z : Spot l k last) : Prop := ∃ i, ∃ z₀ : Spot l k last,
  ((i, z₀.1), z₀.2) ∈ (lazyT (game l k last).ν (raise ((game l k last).first ())) fun _ => none).support ∧
  z₀.1.2.1 = d ∧ Moves z₀ (.inl (.take b)) (some ρ) z
def Likely : Prop := ∀ (G : Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool) d b ρ
  (z z' : Spot l k last) e T, Opens d b ρ z → Follows z z' →
  (true, T) ∈ (lazyT (game l k last).ν (raise (e z'.1)) z'.2).support →
  ∃ A, 0 < Game.chance { game l k last with last := fun _ : Unit => e } A

def plainly (z : (game l k last).σ) : (Wit.whole l (settled k t) last).σ := let all := z.2.2.2.2.1.2
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, (z.2.2.2.2.1.1, ⟨all.born, fun x => ((all.lines x).1.1, (all.lines x).2)⟩),
    z.2.2.2.2.2)
abbrev cell (y : KemCode.Hash) : (game l k last).Z := Sum.inr (Sum.inl (Sum.inl y))
def drawn (T : Tab (game l k last).V) : Tab (Wit.whole l (settled k t) last).V
  | .inl _ => none
  | .inr (.inl (.inl (.h y))) => T (cell (.inl y))
  | .inr (.inl (.inl (.a rho))) => if h : ∀ r c, (T (cell (.inr (rho, r, c)))).isSome then
      some fun r c => ExpandA.intt (rej ((T (cell (.inr (rho, r, c)))).get (h r c))) else none
  | .inr (.inl y) => T (.inr (.inl (.inr y)))
  | .inr (.inr y) => T (.inr (.inr y))
def view (z : Spot l k last) : Wit.Spot l (settled k t) last := (plainly t z.1, drawn t z.2)
abbrev within (z : Spot l k last) : State G := Wit.inner (view t z).1
def Shows (z : Spot l k last) (x : Turn (eng G) (Item G) Empty) (y : (family l k last).B.Out) (z' : Spot l k last) :
    Prop := ∃ e b a, Moves z (.inl (.act (.go (0, some x) e))) (some ((some y, b), a)) z'
def Adds (z : Spot l k last) (x x' : Turn (eng G) (Item G) Empty) (v : List Moulin.Fp) (z' : Spot l k last) : Prop :=
  ∃ z₁, ∃ p p' : Long, Shows z x (.inr (.inr ((.quiet, some p), []))) z₁ ∧ Shows z₁ x' (.inr (.inr ((.quiet, some p'), []))) z' ∧
    p + p' = vec v

def Made (d : OnHosts.Drawn k.N) (b : Bytes) (ρ : ℕ) (z : Spot l k last) (key : StoredShare) (x : Piece) : Prop :=
  (∃ z₀, Opens d b ρ z₀ ∧ Follows z₀ z) ∧ Unflagged z.1 ∧ Wit.Stores (view t z) key ∧ Wit.Strung (view t z) key x ∧
    key.home = ρ
def Signing (ρ n : ℕ) (a b : Party G) (m : Bytes) (z₁ : Spot l k last) (key : StoredShare) (x : Piece) : Prop :=
  let P : Finset (Party G) := {a, b}
  ∃ no, recOf no = key ∧ ∃ z₂ f z₃ d dw, ∃ ts : Finset Tn, (0, 0) ∈ ts ∧ Follows z₁ z₂ ∧ Shows z₂ (.gate n) (.inr (.inl f)) z₃ ∧
    (f a).getD 0 + (f b).getD 0 = vec (PadLayer.opening (G := G) ⟨.batch P ρ no 4⟩ ⟨d, fun i => if i ∈ ts then some (dw i, 0) else none, 0⟩) ∧
  ∃ z₄ tie, Follows z₃ z₄ ∧ Wit.Took (view t z₄) ⟨.batch P ρ no 4⟩ x ∧ (within t z₄).runs[1]? = some (.batch P key) ∧
    (within t z₄).requests = [] ∧
    (∀ j ∈ P, ∃ p, ((within t z₄).place 1 j).stage = .serving d dw p ∧ ∃ y ∈ p.attempts (0, 0), y.rows.test.tie = tie) ∧
  ∃ z₅ z₆ z₇ z₈ W g sm v, Adds z₄ (.net 1 a (.request {(0, 0)} m)) (.net 1 b (.request {(0, 0)} m)) (List.ofFn (Box.flat fun i => Moulin.coords (W i))) z₅ ∧
    Adds z₅ (.turn 0 (.two fun _ => W)) (.turn 1 (.two fun _ => W)) [g] z₆ ∧
    Adds z₆ (.turn 0 (.three fun _ => inF3 g)) (.turn 1 (.three fun _ => inF3 g)) (List.ofFn (Moulin.coords sm)) z₇ ∧
    Adds z₇ (.turn 0 (.four fun _ => sm)) (.turn 1 (.four fun _ => sm)) (List.ofFn v) z₈ ∧
  ∃ z₉, Follows z₈ z₉ ∧ Unflagged z₉.1 ∧ ¬ Unsigned (within t z₉) key m [] ∧ ∀ O : (y : Box.Ora) → y.Ans,
    (∀ y o, (view t z₉).2 (Wit.oracle y) = some o → O y = o) →
      Wit.Signed (G := G) O key m tie W v ∧ Late.Wit.Heavy (G := G) O key m tie W
def Every (claim : ∀ {G : Setup} {α : Type} (_ : Places) {k : Kit G} (_ : α → State G → X Bool),
    OnHosts.Drawn k.N → Bytes → Committees.Committee → ℕ → Prop) : Prop :=
  ∀ (G : Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool)
    (w : OnHosts.Host k.N → Wide) (v : OnHosts.Slot k.N → Pairwise.Block) b r,
    let d := OnHosts.Drawn.of (k.K.at t) w v
    k.Ok → Honest (settled k t) d b r → 0 ∈ lines l → claim l last d b r (k.number (k.index b) (r.shape d.pk))
/-- The table `t` holds the values of `H` at the inputs of the PRF and of J of ML-KEM, and the stream `u` at each input of XOF. -/
def Holds (H : Bytes → Out) (u : ExpandA.Stream) : Prop := (∀ x, t.1 x = H (x.elim List.ofFn List.ofFn)) ∧ ∀ p, t.2 p = u
def Stored : Prop := ∃ u, ∀ H, ∃ t, Holds t H u ∧ Every t fun {_ _} l {k} last d b _ ρ =>
  ∃ (z : Spot l k last) (key : StoredShare) (x : Piece), Made t d b ρ z key x
def Signs : Prop := ∃ u, ∀ H, ∃ t, Holds t H u ∧ Every t fun {G _} l {k} last d b r ρ => Pairs (settled k t) r → ∀ i ∈ G.on ρ, ∀ j ∈ G.on ρ, i < j →
  ∀ m, ∃ (z : Spot l k last) (key : StoredShare) (x : Piece), Made t d b ρ z key x ∧ Signing t ρ r.size i j m z key x
def Paths : Prop := Gates ∧ Reached ∧ Likely ∧ Stored ∧ Signs ∧ Parts.Sizes.Path.Met
end MoulinUnaided.Whole.Real.Path
