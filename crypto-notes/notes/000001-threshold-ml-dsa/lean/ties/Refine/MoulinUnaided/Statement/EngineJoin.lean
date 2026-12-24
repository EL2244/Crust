import Refine.MoulinUnaided.Statement.Met
/-! # The lanes and the handed products against the model

The final check weighs what the programs opened, and a signer adds what the coordinator hands it to its shares. Both
steps join the engine to the programs, and here they are held to the model's party. -/
noncomputable section
namespace Refine.MoulinUnaided.Met
open Classical Common _root_.Moulin Wire Finset
open _root_.Moulin.Engine (Setup Scene Party Cell Steps Kept Got Coins)
variable {G : Setup}

/-- The model's lane under the weights w. -/
def lane (D : Scene G) (w : Fin 192 × Cell ⊕ Fin 2097152 → Fp) (cells : Fin 192 → Cell → Fp) (seen : List (Engine.Form × Fp)) :
    Engine.Form × Fp :=
  ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, w (.inl x) • (Moulin.Engine.one (.inr x), cells x.1 x.2) +
    ∑ i : Fin 2097152, w (.inr i) • seen.getD i 0
/-- The model forms these lanes. The code's combination is such a lane, with the values of the stream as weights: first on
the opened products by rising place, and then on what the program opened. -/
def Lanes : Prop := (∀ (G : Setup) (D : Scene G) j σ given lo r, D.middle j σ given lo r = (do
    let (some out, h, seen) ← D.shows j σ given (Moulin.Engine.program D.L r.body.cells r.g) ⟨r.g, 0, []⟩ [] | failure
    let c : Coins G ← Moulin.Engine.opening .two (← Moulin.Engine.toss)
    pure (⟨σ, given, out, h, r.body.cells, seen, lo⟩,
      { D with c2 := c.2.1, lane := fun l => lane D (c.2.1.2 l) r.body.cells seen }) : Steps G (Kept G × Scene G))) ∧
  ∀ k (G : Setup) (D : Scene G) j σ cells (seen : List (Engine.Form × Fp)) f, Sits k D j σ → seen.length ≤ 2097152 →
    let n := (shownSlots k).length; let w := Moulin.Engine.nth (filled P (n + seen.length) f)
    read (first k cells ++ seen) f = lane D (Sum.elim (fun x => w ((shownSlots k).idxOf x)) fun i => w (n + i)) cells seen
/-- A signer's share of a product gains what the model's coordinator returns for it, where y lists the values handed. -/
def Handed : Prop := ∀ k (G : Setup) (D : Scene G) j σ {ε ω : Type} (E : Wire.Engine ε ω) (ch : Chan) (s s' : Prep ε) l i (r : Got G),
  Sits k D j σ → E.held = held k → ch.party → ch.place = σ.place → ch.parties.signers = σ.signers →
  let places := held k σ.place σ.signers.length; let y := readMod P (l.own.getD i [])
  s.products.length = 16384 * k.pairs.length → y.length = places.length →
  (∀ p c, r.held p c = y.getD (places.idxOf (16384 * p.val + c.val)) 0) → s.takeProducts E ch l i = .ok s' →
  ∀ (p : Fin 192) (c : Cell), p.val < k.pairs.length →
    s'.products.getD (16384 * p.val + c.val) 0 = s.products.getD (16384 * p.val + c.val) 0 + D.back j r (p, c)
end Refine.MoulinUnaided.Met
