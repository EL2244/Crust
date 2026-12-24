import MoulinHelped.Proof.FlowBase
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {β : Type}

def reach : Program Affine β → (Bool → ℕ) → List OpenedRelation → List (Got G) →
    Option ((β × List OpenedRelation × List (Got G)) ⊕ (List (Relation Affine) × (Bool → ℕ) × List OpenedRelation))
  | .done b, _, seen, γ => some (.inl (b, seen, γ))
  | .fail, _, _, _ => none
  | .step c _, n, seen, [] => some (.inr (c, n, seen))
  | .step c k, n, seen, g :: γ => let y := (List.range c.length).map fun j => (g.1.sum j).1
    reach (k (results c n y)) (assign c n).2 (seen ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y) γ
def squares (P : Plan) (r : Broadcast G) : List OpenedRelation :=
  (List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)
inductive Stage (G : Setup)
  | first | deal | squares
  | shows (r₃ : Broadcast G) (first : Bool) (c : List (Relation Affine)) (cur : Bool → ℕ)
  | c1 (l : List OpenedRelation) | c2 (l : List OpenedRelation) (r₀ : Kp × Kq) | c3 (l : List OpenedRelation) (r₀ : Kp × Kq) (τ₂ : Sums)
  | c4 (l : List OpenedRelation) (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp)
  | c5 (l : List OpenedRelation) (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums)
  | c6 (l : List OpenedRelation) (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
  | lock (echo : Finset (Party G)) (κ : PrepResult G)
variable (P : Plan) (t : Task G)
def Plan.ended (out : Outputs Affine) (r₃ : Broadcast G) : PrepResult G := ⟨out.revealed, fun i o x k => (P.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (P.points t i o true k).2 else 0
    | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
      if k < n.2 then (P.points t i o true (n.1 + k)).2 else 0
    | .tagTest => if t.attempts = 0 ∧ k < 112 then (P.points t i o true (2629 + k)).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (P.points t i o true (2816 * candidateOf t r₃ τ + k)).2 else 0
    | _ => 0)⟩
def Plan.handKept : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .keyMask => P.points t i o true | .part => if i ∈ t.parties then P.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
def Task.coinOf (g : Got G) : Option (Kp × Kq) := (fit G.point t.dealers.toFinset t.f g.2).map fun c => wide (c 0)
def sumsOf (g : Got G) : Sums := fun m => (wide (skip (8 * m, 0) g.1.sum)).1
def Plan.checkStage (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) : List (Got G) → Option (Stage G ⊕ PrepResult G)
  | [] => some (.inl (.c1 l))
  | g₀ :: γ => (t.coinOf g₀).elim none fun r₀ => match γ with
    | [] => some (.inl (.c2 l r₀))
    | g₁ :: γ => match γ with
      | [] => some (.inl (.c3 l r₀ (sumsOf g₁)))
      | g₂ :: γ => (t.coinOf g₂).elim none fun r₁ => match γ with
        | [] => some (.inl (.c4 l r₀ (sumsOf g₁) r₁.1))
        | g₃ :: γ => match γ with
          | [] => some (.inl (.c5 l r₀ (sumsOf g₁) r₁.1 (sumsOf g₃)))
          | g₄ :: γ => (t.coinOf g₄).elim none fun r₂ => if ∀ e ∈ Icc 1 P.k2, r₂.1 ≠ (e : Kp) then match γ with
            | [] => some (.inl (.c6 l r₀ (sumsOf g₁) r₁.1 (sumsOf g₃) r₂.1))
            | g₅ :: γ => (fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j)).elim none fun v =>
              if (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1 ∧
                (fit G.point t.parties t.f fun j => cut (8, 16) (g₅.2 j)).isSome then
                (if γ = [] then some (.inl (.lock t.parties (P.ended t out r₃))) else some (.inr (P.ended t out r₃)))
              else none
            else none
def Plan.Squared (r : Broadcast G) : Prop :=
  (∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts)
def Plan.engineStage : List (Got G) → Option (Stage G ⊕ PrepResult G)
  | [] => some (.inl .squares)
  | g :: γ => if P.Squared t g.1 then
      match reach (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) γ with
      | none => none
      | some (.inr (c, cur, _)) => some (.inl (.shows g.1 (γ = []) c cur))
      | some (.inl (out, seen, γ')) => P.checkStage t out g.1 seen γ'
    else none
def Plan.stage : List (Got G) → Option (Stage G ⊕ PrepResult G)
  | [] => some (.inl .first)
  | [_] => some (.inl .deal)
  | _ :: _ :: γ => if t.receivers = ∅ then P.engineStage t γ else
      if γ = [] then some (.inl (.lock (t.parties ∪ t.receivers) (P.handKept t))) else some (.inr (P.handKept t))

variable (i : Party G)
def Plan.dealt (o : PartyState G) : Dealt := fun b n => (P.points t i o b n).1
def listSent (s echo : Finset (Party G)) (x : PartyState G → Vals) : Outgoing G (PartyState G) :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s }
def Plan.sentAt (n : ℕ) : Stage G → Outgoing G (PartyState G)
  | .first => {}
  | .deal => { body := fun o => { deal := fun b => P.entry t i o b } }
  | .squares => { echo := t.parties, body := fun o =>
      { sum := o.padded t i 3 P.signs fun n => P.eval t i o (cell false n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  | .shows r₃ first c cur => let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1
      { body := fun o => { (if first ∧ t.attempts ≠ 0 then P.audit t i o r₃ else {}) with
          sum := o.padded t i n l.length fun j => l[j]?.elim 0 (onPoints (P.eval t i o)) } }
  | .c1 _ => listSent i t.dealers.toFinset ∅ fun o => narrow (P.coin (P.dealt t i o) 0, (wide (P.points t i o false)).2)
  | .c2 l r₀ => { body := fun o => { sum := o.padded t i n (16 * P.second.len - 16) (flatten (P.field2 (P.dealt t i o) l r₀.1)) } }
  | .c3 .. => listSent i t.dealers.toFinset ∅ fun o => narrow (P.coin (P.dealt t i o) 1, 0)
  | .c4 l r₀ τ₂ r₁ => { body := fun o =>
      { sum := o.padded t i n (16 * P.fourth.len - 16) (flatten (P.field4 (P.dealt t i o) l r₀.1 τ₂ r₁)) } }
  | .c5 .. => listSent i t.dealers.toFinset ∅ fun o => narrow (P.coin (P.dealt t i o) 2, 0)
  | .c6 l r₀ τ₂ r₁ τ₄ r₂ => listSent i t.parties t.parties fun o => let e := P.ends (P.dealt t i o) l r₀.1 τ₂ r₁ τ₄ r₂
      cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true))
        (if i ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![e 0, e 1, e 2,
          (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1]))) else 0)
  | .lock echo _ => { echo := echo, step := .commit }

end MoulinHelped
