import MoulinHelped.Proof.FlowBase
import MoulinHelped.Witness.Controls.GameSpec
/-! # Controls in the game on a packed batch -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinHelped.Ablation.Game (Member OpensC StopsC)

section Copies
variable {G : Setup} (t : Task G) (i : Party G)

def checkG (fit : Bool) (l : List SlotRelation) (l' : List OpenedRelation) : PreCommit G Unit := do
  let P := plan t; let v := eval t i; let D := t.dealers.toFinset
  let ch (o n) := quad (points t i o true) (rest t true + 2816 + 256 * t.attempts + n)
  let x₀ (o n) := quad (points t i o false) ((count t false).1 - 24 + n)
  let y := (← fitted D t.f (← listing i D ∅ fun o => cat (8, 0) (narrow (ch o 0, 0))
    (narrow (ch o 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2)))) 0
  let r₀ := wide y; let σ := quad y 8
  require (σ ≠ 0)
  let c₁ (o) := packedPart t (v o) (G.point i) r₀.1 σ l; let c₁' (o) := plainPart t (v o) r₀.1 σ l l'; let ρ₂ (o e) := ch o (32 + 8 * e)
  let τ₂ ← foldRound t i 13 P.second σ c₁ c₁' ρ₂
  let (r₁, _) ← openCoin t i fun o => narrow (ch o 16, 0)
  let c₃ (o) := (P.second.folded (c₁ o) 0 0 r₁).cons (x₀ o 0) (x₀ o 8)
  let c₃' (o) := (P.second.folded (c₁' o) (ρ₂ o) τ₂ r₁).cons (ch o (16 * P.k1 + 16)) (ch o (16 * P.k1 + 24))
  let ρ₄ (o e) := ch o (16 * P.k1 + 32 + 8 * e)
  let τ₄ ← foldRound t i 15 P.fourth σ c₃ c₃' ρ₄
  let (r₂, _) ← openCoin t i fun o => narrow (ch o 24, 0)
  require (∀ e ∈ Icc 1 P.k2, r₂ ≠ (e : Check.Kp))
  let e ← listing i t.parties (echo t i) fun o => let x := P.fourth.folded (c₃ o) 0 0 r₂; let x' := P.fourth.folded (c₃' o) (ρ₄ o) τ₄ r₂
    cat (24, 0) (ofP (flatten (nth ![x.x 0, x.y 0, if fit then quad (fitOf t i r₀ false o) 0 else 0])))
      (if i ∈ t.holders then cat (24, 0) (ofP (flatten (nth ![x'.x 0, x'.y 0, x'.z]))) (fitOf t i r₀ true o) else 0)
  let p ← fitted t.parties (deg t) fun j => cut (24, 0) (e j)
  let w := (← fitted t.holders t.f fun j => skip (24, 0) (e j)) 0
  require (∑ s ∈ range t.slots, σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
    quad w 0 * quad w 8 = quad w 16)

def showingC (covered : Bool) (r : Broadcast G) (n : ℕ) (l : List SlotRelation) (o : PartyState G) : Vals := ofP fun j =>
  l[j]?.elim 0 fun x => onPoints (eval t i o) (x.pairs, x.l) - if covered then covers t i o (coverOf t r n j) else 0

def engineG (fit covered : Bool) : PreCommit G (PrepResult G) := do
  let _ ← exchange { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } }
  let (r, _) ← exchange { echo := echo t i, body := fun o =>
    { covered := showingC t i covered {} 3 ((List.range (roots t)).map fun n => ⟨[(plainValue t n, plainValue t n)], 0, 0⟩) o, toCoordinator := t.plan.roundingMessage t i o } }
  require (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates)
  let (ends, l, u) ← openings t i r (program t) 4 ((List.range (roots t)).flatMap fun n => let β := given t false 3 n
    [⟨[(plainValue t n - β, plainValue t n + β)], 0, 0⟩, ⟨[(given t false 3 (roots t + n), β)], -1, 0⟩]) 0
  checkG t i fit l ((crossRelations t r).zipIdx.map fun y => (y.1, (u y.2).1))
  let _ ← exchange { echo := echo t i, step := .commit }
  require (i ∈ t.holders)
  let coin (τ : ℕ) := if τ < t.attempts then (ends (τ % t.slots)).bind (· (τ / t.slots)) else none
  pure ⟨fun τ => (coin τ).map fun _ => 0, fun i o x n => match x with
    | .keyMask => (eval t i o (below 2816 (keptValue t) n), 0)
    | .nonce τ => if (coin τ).isSome ∧ n < 2816 then (eval t i o (nonceCoeffs t r τ n), (points t i o true (2816 * candidateOf t r τ + n)).2) else 0
    | .cross τ => if (coin τ).isSome ∧ n < 256 then (eval t i o (keptValue t (2816 + 256 * τ + n)) + (u (256 * τ + n)).1, 0) else 0
    | .noise τ => (eval t i o ((coin τ).getD 0 n), 0)
    | .macKeys => cut t.macCount (skip ((count t true).1 - 8 - t.macCount.1, 2816 * t.candidates) (points t i o true)) n | _ => 0⟩
end Copies

def memberG (fit covered : Bool) : Member := fun P t i => do
  let _ ← exchange {}
  if t.slots ≠ 0 then engineG t i fit covered else
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  if t.receivers = ∅ then P.engine t i else do
    let _ ← exchange { echo := t.parties ∪ t.receivers, step := .commit }
    pure ⟨fun _ => none, fun i o => fun
      | .keyMask => P.points t i o true | .part => if i ∈ t.parties then P.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩

def Same : Prop := ∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G), memberG true true P t i = P.party t i

def NoPlainFit : Prop := StopsC Setup.Ok (memberG true true) true ∧ ¬ StopsC Setup.Ok (memberG false true) true
def BareSquares : Prop := OpensC Setup.Ok (memberG true true) true ∧ ¬ OpensC Setup.Ok (memberG true false) true
def Controls : Prop := Same ∧ NoPlainFit ∧ BareSquares
end MoulinHelped.Packed.Ablation.Game
