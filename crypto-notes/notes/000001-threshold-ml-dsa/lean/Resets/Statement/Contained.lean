import Common.Threshold.Faults
import Resets.Statement.Counts
/-! # A machine that is hit counts as one corrupt machine

Let a fault strike the machines of a set `E` alone. They stay honest in the game, and the adversary never sees their
states. Whatever it then reaches, on the log in which `E` counts as corrupt from the start, a reduction reaches against
the scheme with no fault by corrupting `E`. The claim is made for one general fault, under which a machine runs any
program on its state and on a memory that all failing machines share, and for three faults of
`Common/Threshold/Faults`, each alone: restores, coins from the network, and coins that repeat.

The set is fixed for the whole game, so hits add up over the life of a key, and it must hold each machine whose coins or
state another machine takes. Corruption is static, the model on the right has no caps, and the scheme uses no ideal
resource. The two faults on coins ask for a scheme that draws from its coins alone. The reduction passes on at most the
adversary's steps, and its calls of the oracles are those of the adversary and of the steps of `E`. -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type}

/-- How a scheme `S'` with faults reads as the scheme `S`. -/
structure Fault (S S' : Scheme τ O RO) where
  (first : S.State → S'.State) (core : S'.State → S.State) (start : S'.Shared) (say : S.Out → S'.Out) (hear : S'.Out → Option S.Out)
  /-- The run and input in `S` of an order that is no fault. -/
  down : ℕ → Command τ ⊕ S'.In → Option (ℕ × (Command τ ⊕ S.In))
  /-- The other machine whose coins a fault takes. -/
  source : S'.In → Option τ.Id := fun _ => none
  /-- `S'` drops messages to runs that have not begun, so the game does not deliver them. -/
  strict : Prop := False
variable (S : Scheme τ O RO)
/-- The general fault. On the network's order `y` a machine runs `act` in place of its code. The program reads and
writes the machine's state and a memory `X` that all such runs share, draws coins and calls the oracles. It can keep
snapshots and coins, put them back, move them between failing machines and compute wrong values. -/
def broken {X Y Z : Type} (x₀ : X) (act : τ.Id → Y → X → S.State → Prog O RO (Z × X × S.State)) : Scheme τ O RO := { S with
  In := S.In ⊕ Y
  Out := S.Out ⊕ Z
  Shared := S.Shared × X
  Ask := S.Ask ⊕ (X → X)
  Ans := Two S.Ans fun _ => X
  setup := (fun r => (r.1, r.2.1, r.2.2, x₀)) <$> S.setup
  step := fun i run x c s =>
    let go (x : Command τ ⊕ S.In) := (fun r => ((.inl r.1.1, r.1.2), r.2)) <$> S.lift (S.step i run x c s)
    match x with
    | .inl t => go (.inl t)
    | .inr (.inl y) => go (.inr y)
    | .inr (.inr y) => do
      let r ← onOracles (act i y (← call (R := Two RO (Two S.Ans fun _ => X)) (.inr (.inr id))) s)
      let _ ← call (R := Two RO (Two S.Ans fun _ => X)) (.inr (.inr fun _ => r.2.1))
      pure ((.inr r.1, []), r.2.2)
  ideal := fun
    | bad, c, .inl y, z => (fun r => (r.1, r.2, z.2)) <$> S.ideal bad c y z.1
    | bad, c, .inr g, z => pure (if ∃ i ∈ c, ¬ bad i then (z.2, z.1, g z.2) else (x₀, z)) }
variable [Inhabited S.Shared]
def Fault.broken {X Y Z : Type} (x₀ : X) (act : τ.Id → Y → X → S.State → Prog O RO (Z × X × S.State)) :
    Fault S (broken S x₀ act) where
  first := id; core := id; start := (default, x₀); say := .inl; hear := Sum.getLeft?
  down r | .inl c => some (r, .inl c) | .inr (.inl y) => some (r, .inr y) | .inr (.inr _) => none
def Fault.supplied (t : S.Tossed) : Fault S (S.supplied t) where
  first s := (s, none); core := Prod.fst; start := (default : S.Shared); say := some; hear := id
  down r | .inl c => some (r, .inl c) | .inr (.inl y) => some (r, .inr y) | .inr (.inr _) => none
def Fault.repeating (t : S.Tossed) : Fault S (S.repeating t) where
  first s := (s, none); core := Prod.fst; start := (default, fun _ => []); say := some; hear := id
  down r | .inl c => some (r, .inl c) | .inr (.inl y) => some (r, .inr y) | .inr (.inr _) => none
  source | .inl _ => none | .inr x => some x.1
/-- To start an inner run under a second number is a fault too. -/
def Fault.restoring (f : S.State → S.State) (keeps : S.State → ℕ → Bool) : Fault S (S.restoring f keeps) where
  first s := (s, fun _ => none); core := Prod.fst; start := (default, fun _ => []); say := some; hear := id
  strict := True
  down r x := if r.unpair.2 = 0 then match x with
    | .inl c => some (r.unpair.1, .inl c) | .inr (.inl y) => some (r.unpair.1, .inr y) | .inr (.inr _) => none else none

variable {S} {S' : Scheme τ O RO} (F : Fault S S') (C E : Finset τ.Id)
namespace Fault
/-- Faults strike in `E` and take coins from `E`. -/
def Lets (begun : ℕ → Prop) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S'.In) : Prop :=
  if i ∈ E then ∀ y ∈ x.getRight?, ∀ j ∈ F.source y, j ∈ E
  else (F.down run x).isSome ∧ (F.strict → x.isRight → begun run)
/-- Static corruption, with faults in `E`. -/
def model (f : Committee τ → ℕ) : Model S' :=
  { Model.static f with allows := fun w i => F.Lets E (fun r => ∃ t, w.Started i r t) i }
/-- The log as a goal reads it: the steps of the machines outside `E`, with `C ∪ E` corrupt. -/
def view (w : Log S') : Log S := ⟨w.pub, w.events.filterMap (fun
  | .step i r x o n => if i ∈ E then none else do pure (.step i (← F.down r x).1 (← F.down r x).2 (← F.hear o) n)
  | .corrupt _ => none) ++ (C ∪ E).toList.map .corrupt⟩
/-- What the reduction keeps: the machines that it runs, the environment's store, and the runs that have begun. -/
structure Held (S' : Scheme τ O RO) where
  (state : τ.Id → Option S'.State) (shared : S'.Shared) (begun : List (τ.Id × ℕ))
/-- A program on the oracles, as moves of the game. -/
def moves (p : Prog O RO α) : Prog (Move S) Move.Reply α := p.via fun o => call (R := Move.Reply) (Move.oracle o)
/-- The reduction runs the machines of `E` with their faults, and passes the other steps on. -/
def host : (x : Move S') → Held S' → Prog (Move S) Move.Reply (x.Reply × Held S')
  | .oracle o, k => (·, k) <$> call (R := Move.Reply) (Move.oracle o)
  | .corrupt _, k => pure (none, k)
  | .ideal c x, k => if ∀ i ∈ c, i ∈ C then
      (fun r => (some r.1, { k with shared := r.2 })) <$> moves (S'.ideal (· ∈ C) c x k.shared) else pure (none, k)
  | .step i run x, k =>
    let begun := if x.isLeft then (i, run) :: k.begun else k.begun
    if i ∉ C ∧ F.Lets E (fun r => (i, r) ∈ k.begun) i run x ∧ (x.isLeft → (i, run) ∉ k.begun) then
      if i ∈ E then (k.state i).elim (pure (none, k)) fun s =>
        (fun r => (some r.1.1, ⟨update k.state i (some r.1.2), r.2, begun⟩)) <$>
          moves (do (S'.step i run x (← sample S'.coins) s).serve (S'.link (· ∈ C) i) k.shared)
      else (F.down run x).elim (pure (none, k)) fun y =>
        (fun r => (r.map fun a => (F.say a.1, a.2), { k with begun := begun })) <$>
          call (R := Move.Reply) (Move.step i y.1 y.2)
    else pure (none, k)
def reduction (A : Adversary S' α) : Adversary S α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => if i ∈ C then (st i).map F.first else none)).serve (F.host C E)
    ⟨fun i => (st i).map F.first, F.start, []⟩
/-- The claim for one kind of fault. A goal reads the adversary's output, the log and the states of the machines outside
`E`. -/
def Contained : Prop := ∀ (α : Type) (f : Committee τ → ℕ) (env : Env O RO) (C E : Finset τ.Id)
  (win : α → Log S → ({i // i ∉ E} → S.State) → Prog O RO Prop) (A : Adversary S' α),
  (F.model E f).adv env C (fun a g => win a (F.view C E g.log) fun i => F.core (g.state i)) A ≤
    (Model.static f).adv env (C ∪ E) (fun a g => win a g.log fun i => g.state i) (F.reduction C E A)
end Fault

/-- Under each of the four faults, a fixed set of machines that are hit costs no more than its corruption. The reduction
starts no more steps than the adversary. -/
def Containment : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Inhabited S.Shared]
  [IsEmpty S.Ask], (∀ (X Y Z : Type) (x₀ : X) act, (Fault.broken (Y := Y) (Z := Z) S x₀ act).Contained) ∧
  (∀ f keeps, (Fault.restoring S f keeps).Contained) ∧
  (∀ t : S.Tossed, (Fault.supplied S t).Contained ∧ (Fault.repeating S t).Contained) ∧
  ∀ (S' : Scheme τ O RO) (F : Fault S S') (α : Type) (C E : Finset τ.Id) (A : Adversary S' α) (n : ℕ),
    (∀ x, (A x).Calls isStep n) → ∀ x, (F.reduction C E A x).Calls isStep n
end Resets
