import Graupel.Moves.Proof.SumFit
/-! # Across resharing under adaptive corruption: how the states above and below the box are related -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Nothing)
open Graupel.Proof.Up (still)
open Graupel.Falls.Sums (pickOf signer)
variable {Y Y' : Type} {L : Line}

/-! ## The real sums -/
/-- The table T of the real game, against the table T', the written coins W, the strings K and the vectors l, where P
marks the points that are taken and C the corrupted parties. -/
structure Core (P : Place L → Prop) (C : L.Place → Finset Party) (T T' W : Coins L) (K : Place L → Option Key) (l : List (Given L)) : Prop where
  free : ∀ z, ¬ P z → T z = T' z ∧ W z = none ∧ K z = none ∧ (z.j ∉ C z.c → T z = none)
  given : ∀ a ∈ l, L.t a.y.c ≤ #a.H + #(C a.y.c) ∧ ∀ j ∈ a.H, j ∉ C a.y.c ∧ T (a.y.place j) = some (a.k.coins (a.u j)) ∧ P (a.y.place j)
  noise : ∀ z, P z → z.u ≠ .unlock → (z.j ∈ C z.c ∧ (T z).isSome ∧ W z = T z) ∨ ∃ a ∈ l, z.j ∈ a.H ∧ a.y.place z.j = z
  keys : ∀ c j s x, P ⟨c, j, s, .unlock, x⟩ →
    W ⟨c, j, s, .unlock, x⟩ = none ∧ ∃ k, K ⟨c, j, s, .unlock, x⟩ = some k ∧ T ⟨c, j, s, .unlock, x⟩ = some k
variable (g : (z : Top) → z.Ans engine) (E : Evaluator) (κ : Up.Keys engine) (rel : Bool)
/-- The oracles of the game on sums, with those of the signer fixed. -/
def ground : (y : Empty ⊕ Cell L) → Coins L × Cells L × Unit → PMF (Two Nothing Cell.Ans y × Coins L × Cells L × Unit)
  | .inl e, _ => e.elim
  | .inr z, u => split (still g) z u
/-- The real code at these oracles. -/
abbrev plain := real E (.above κ.table) κ.x' (R := Two Nothing (Cell.Ans (L := L))) (fun z => call (Sum.inr (Sum.inl z)))
  (fun z => call (Sum.inr (Sum.inr (Sum.inl z)))) fun z => call (Sum.inr (Sum.inr (Sum.inr z)))
/-- One request in the real game and over the real box, where the rest of the run keeps the order on related states. -/
def Step (o : Option Table) (x : Call L) : Prop := ∀ t st fr T D W K T' l F F', Sound E (.above κ.table) t →
  Core (· ∈ t.taken) t.deal.fallen T T' W K l →
  (∀ r t st fr T D W K T' l, Sound E (.above κ.table) t → Core (· ∈ t.taken) t.deal.fallen T T' W K l →
    F (r, t, st, fr) (T, D, ()) ≤ F' (r, t, ⟨W, K, fr⟩) (T', (o, t.deal, st), D, l, W)) →
  val (ground g) F ((plain E κ).serve E (.above κ.table) x (t, st, fr)) (T, D, ()) ≤
    val (withCoins (veilHost (ringElement κ.x') (realBox E))) F' ((boxed E g κ).serve E (.above κ.table) x (t, ⟨W, K, fr⟩))
      (T', (o, t.deal, st), D, l, W)

/-! ## The layer over the ideal signer -/
def Kept.put (h : Kept L Y) (y : Y') : Kept L Y' := ⟨h.x, h.mu, h.α, h.name, h.c, y⟩
/-- The same state with the values φ in place of the code's values. -/
def Tries.put (t : Tries L Y) (φ : Name → Y') : Tries L Y' := { t with kept := fun τ => (t.kept τ).map (·.put (φ τ)) }
/-- The state t over the simulator, with its strings K and its list fr, against the layer's values φ and points m, and the
signer's attempts u and strings s. -/
structure Tied (t : Tries L (Vec 5 Fq)) (φ : Name → Falls.Sums.Own) (K : Place L → Option Key) (fr : List Bytes)
    (m : Place L → Option Name) (u : Sign.Tries engine.Block) (s : Signer.Strings) : Prop where
  blocks : u.blocks = t.blocks.map (engine.generate (engine.key κ.x))
  used : u.used = t.used
  mus : u.mus = t.mus
  new : ∀ τ, ¬ t.opened τ → u.stage τ = .new
  held : ∀ τ h, t.kept τ = some h → ∃ j z, u.stage τ = .ready h.name { pickOf κ h.old with pick := j } z ∧
    (φ τ).1 = some (pickOf κ h.old).v ∧ h.y + modq (scale h.c κ.k.s.1) = z + (φ τ).2 ∧ s.record.mu τ = h.mu
  unsealed : ∀ τ, t.sealed τ = none → s.sealed τ = none
  sealed : ∀ τ h keys, t.kept τ = some h → t.sealed τ = some keys → ∃ H sd, s.sealed τ = some (H, sd) ∧ t.honest h.x ⊆ H ∧
    ∀ j ∈ t.honest h.x, K (h.string keys j) = some (sd j)
  strings : ∀ z, (K z = none ∧ m z = none) ∨ ∃ τ H sd h, K z = some (sd z.j) ∧ m z = some τ ∧ z.u = .unlock ∧
    s.sealed τ = some (H, sd) ∧ z.j ∈ H ∧ t.kept τ = some h ∧ t.honest h.x ⊆ H ∧ z.c = h.x.c
  shown : ∀ τ, ∀ j ∈ s.shown τ, ∃ h, t.kept τ = some h ∧ j ∈ t.deal.fallen h.x.c
  locked : s.locked = t.locked
  freed : s.record.freed ⊆ fr
/-- The simulator on shares of 0 with flooded lists. -/
abbrev flooded (key : RQ) := boxHost (L := L) E key 0 (some fun _ _ => Deal.flooding)
/-- One request over the simulator, and in the layer over the signer, where the rest keeps the order on tied states. -/
def Known (x : Call L) : Prop := ∀ t φ K fr st l W m u s T D F F', Sound E (.above κ.table) t → Tied κ t φ K fr m u s →
  (∀ r t φ K fr st l W m u s T D, Sound E (.above κ.table) t → Tied κ t φ K fr m u s →
    F (r, t, ⟨W, K, fr⟩) (T, (t.deal.fallen, l, W), (some (.above κ.table), t.deal, st), D) ≤
      F' (r, t.put φ, ⟨st, l, W, m⟩) (T, D, (κ.k, engine.key κ.x), (u, ()), s)) →
  val (withCoins (flooded E (ringElement κ.x'))) F ((boxed E g κ).serve E (.above κ.table) x (t, ⟨W, K, fr⟩))
      (T, (t.deal.fallen, l, W), (some (.above κ.table), t.deal, st), D) ≤
    val (split (signer g rel)) F' ((calling E (.above κ.table)).serve E (.above κ.table) x (t.put φ, ⟨st, l, W, m⟩))
      (T, D, (κ.k, engine.key κ.x), (u, ()), s)
end Graupel.Reshare.Moves.Sums
