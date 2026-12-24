import Refine.MoulinBlock.Statement.Runs
import Refine.MoulinBlock.Statement.Engine
/-! # The engine of a block and the crate's program meet the premises of the claims on a block

The claims on a block hold for any engine and program that meet Box and BlockRuns. Here the engine is the long build of the
lattice engine on the model's layout, and the program is the crate's, held to the model's rounds. Lanes and Handed hold the two
steps that join the engine to the program to the model's party. -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Refine.MoulinUnaided.Wire hiding Form
open Refine.MoulinUnaided.Engine (Expanded)
open _root_.Block.Joined.Layout (Kind placing)
open _root_.MoulinBlock.Engine (Setup Scene Party Cell Form Kept Got Coins)

/-- The places of the opened products, and of those that place i of n is handed, counted from the first product. -/
def shown : List ℕ := (shownSlots .block).map fun x => 16384 * x.1.val + x.2.val
def held (i n : ℕ) : List ℕ := (hidden .block i n).map (· - 16384 * Kind.block.cts)
/-- The final check's combination of what was opened, under the weights of a stream. -/
def read (seen : List (Form × Fp)) (f : Stream) : Form × Fp := ∑ i, filled P seen.length f i • seen[i]
/-- The scene has the model's layout of a block, and the party j has its place among the signers of the seat. -/
structure Sits {G : Setup} (D : Scene G) (j : Party G) (σ : Seat) : Prop where
  layout : ∃ r, D.L = (placing .block).layout .block r none
  signers : σ.signers = (Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (Engine.signers D)[σ.place]? = some j
/-- Each seat of rising indices in [1, 128] has such a scene. -/
def Seats : Prop := ∀ σ : Seat, σ.signers.IsChain (· < ·) → (∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128) → σ.place < σ.signers.length →
  ∃ (G : Setup) (D : Scene G) (j : Party G), Sits D j σ

/-! ## The lanes and the handed products -/
/-- The model's lane under the weights w. -/
def lane {G : Setup} (D : Scene G) (w : Fin 728 × Cell ⊕ Fin 8388608 → Fp) (cells : Fin 728 → Cell → Fp) (seen : List (Form × Fp)) :
    Form × Fp :=
  ∑ x : Fin 728 × Cell with D.L.Shown D.t x.1 x.2, w (.inl x) • (_root_.MoulinBlock.Engine.one (.inr x), cells x.1 x.2) +
    ∑ i : Fin 8388608, w (.inr i) • seen.getD i 0
/-- The model runs its program on the signs of toss 1 and forms these lanes. The code's combination is such a lane, with the
values of the stream as weights: first on the opened products by rising place, and then on what the program opened.
The model shows that the program of a block opens at most 2^23 values from round 4 on (LayoutsFit). -/
def Lanes : Prop := (∀ (G : Setup) (D : Scene G) j σ given lo r, D.middle j σ given lo r = (do
    let (some out, h, seen) ← D.shows j σ given (D.L.run r.body.cells r.g D.c1.2) ⟨r.g, 0, []⟩ [] | failure
    let c : Coins G ← _root_.MoulinBlock.Engine.opening .two (← _root_.MoulinBlock.Engine.toss)
    pure (⟨σ, given, out, h, r.body.cells, seen, lo, D.c1.2⟩, { D with c2 := c.2.1, lane := fun l => lane D (c.2.1.2 l) r.body.cells seen }) :
      _root_.MoulinBlock.Engine.Steps G (Kept G × Scene G))) ∧
  (∀ (G : Setup) (D : Scene G) O t, (Engine.coin1 D (t.stream O)).2 = signsIn O t) ∧
  ∀ (G : Setup) (D : Scene G) j σ cells (seen : List (Form × Fp)) f, Sits D j σ → seen.length ≤ 8388608 →
    let n := (shownSlots .block).length; let w := Moulin.Engine.nth (filled P (n + seen.length) f)
    read (first .block cells ++ seen) f = lane D (Sum.elim (fun x => w ((shownSlots .block).idxOf x)) fun i => w (n + i)) cells seen
/-- A signer's share of a product gains what the model's coordinator returns for it, where y lists the values handed. -/
def Handed : Prop := ∀ (G : Setup) (D : Scene G) j σ {ε ω : Type} (E : Engine ε ω) (ch : Chan) (s s' : Prep ε) l i (r : Got G),
  Sits D j σ → E.held = held → ch.party → ch.place = σ.place → ch.parties.signers = σ.signers →
  let places := held σ.place σ.signers.length; let y := readMod P (l.own.getD i [])
  s.products.length = 16384 * Kind.block.pairs.length → y.length = places.length →
  (∀ p c, r.held p c = y.getD (places.idxOf (16384 * p.val + c.val)) 0) → s.takeProducts E ch l i = .ok s' →
  ∀ (p : Fin 728) (c : Cell), p.val < Kind.block.pairs.length →
    s'.products.getD (16384 * p.val + c.val) 0 = s.products.getD (16384 * p.val + c.val) 0 + D.back j r (p, c)

/-! ## The premises -/
variable [X : moulin_unaided.Ext]
abbrev long := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineLongServes
/-- A setting of the code at the seat meets the premise of the claims on the engine. -/
def Seated : Prop := Wide → ∀ c t, tables.Tables.new eighteen c = ok t → ∀ (G : Setup) (D : Scene G) j (s : engine.Setting),
  s.layout = t.placement.layout → Sits D j ⟨nats s.parties.val, s.place.val, s.seed.map (bytes ·.val)⟩ →
  Engine.InPlace ⟨s, j, shown.length, (List.range D.T).map fun i => (held i D.T).length⟩ D
/-- **The engine meets the box at the seat**, a reference string that is expanded for the task is ready, and the program runs
as the model's at both parameter sets. -/
def Boxed : Prop := Wide → ∀ c t, tables.Tables.new eighteen c = ok t → ∀ (G : Setup) (D : Scene G) j σ, Sits D j σ →
  ∃ B : Box long.EngineInst t.placement.layout (Engine.lattice calls j D shown held) σ,
    (∀ c, Expanded calls c → Stocks c t.placement.layout σ.crs σ.signers → B.Ready c) ∧
    ∀ [Grade], BlockRuns t B (Runs.blockRun G read calls)
/-- The premises can be met together. Under all calls, each number m of signers and each seed of the reference string has
tables, a scene at the seat of the signers 1 to m, a reference string that the code expanded for them, and a reply to each
step of the engine. -/
def Able : Prop := Wide → ∀ (m : ℕ) (seed : Bytes), 0 < m → m ≤ 128 → seed.length = 64 →
  ∃ c₀ t, tables.Tables.new eighteen c₀ = ok t ∧ ∃ (G : Setup) (P : Engine.Signer G) (D : Scene G) (c : crs.Crs),
    P.s.layout = t.placement.layout ∧ Sits D P.j ⟨List.range' 1 m, 0, some seed⟩ ∧ Engine.InPlace P D ∧ Expanded calls c ∧
    Stocks c t.placement.layout (some seed) (List.range' 1 m) ∧ Engine.CrsIs P D c ∧ ∀ e, ∃ L a l, Engine.Came P D e L a l
end Refine.MoulinBlock.Met
