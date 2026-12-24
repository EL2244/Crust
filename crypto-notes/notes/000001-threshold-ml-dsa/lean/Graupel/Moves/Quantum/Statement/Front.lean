import Graupel.Moves.Statement.Claim
/-! # Graupel under adaptive corruption across resharing, for calls in superposition: the players and the layer front

An answer to a call in superposition must draw nothing and keep the state. The stores of Moves/Statement log each call of the
PRF, and front reads pads and gate values below when they are called. Here a call of the adversary is a look that logs
nothing, and front reads these values when a corruption shows their key, and keeps them. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Reshare.Moves.Wide (Both)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z β : Type} {R : Z → Type}

/-- The value of the PRF for anyone who knows the key, with no entry in the log. -/
def Vault.peek (v : Vault L kem) (m : Means L kem R) (k : Key) (x : PrfIn kem.CT) : Prog Z R x.Ans :=
  (v.shown k x).elim (m.pub k x) (m.secret v · k x)
namespace Steady
/-- The calls to the stores, and looks at the PRF. -/
abbrev Hatch (L : Line) (kem : Kem) := Door L kem ⊕ Key × PrfIn kem.CT
abbrev Hatch.Reply : Hatch L kem → Type := Two Door.Reply fun z => z.2.Ans
variable (F : Prims E L kem.CT) (S : Source)
/-- The layer players, where the adversary's calls of the PRF are looks. -/
def players (test : Test E) (pass : Keys → Bool) (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β) :
    Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) β :=
  let P := Moves.players F S test pass fin lost
  let up : (y : Door L kem ⊕ P.Z) → Prog (Hatch L kem ⊕ P.Z) (Two Hatch.Reply P.V) (Two Door.Reply P.V y)
    | .inl x => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inr z)
  { σ := P.σ, Z := P.Z, V := P.V, ν := P.ν, first i := (P.first i).via up, last a s := (P.last a s).via up
    host := fun
      | .inl (.inl (.oracle (.inr z))), s => (·, s) <$> call (Sum.inl (Sum.inr z))
      | x, s => (P.host x s).via up }
/-- Pads and gate values that were read below, by key and input. -/
abbrev Cache := Key → (x : PrfInput) → Option x.Ans
def Spare : PrfInput → Prop | .coins .. => False | _ => True
/-- The means of front for looks: a pad or a gate value comes from the kept values. -/
def cached (c : Cache) : Means L kem (Two (Both.Reply (E := E) (L := L)) (Side.Ans (L := L) (CT := kem.CT))) :=
  { relayed with secret := fun v h k x => match x with
    | .base y => if Spare y then pure ((c k y).getD y.dist.support_nonempty.some) else relayed.secret v h k (.base y)
    | x => relayed.secret v h k x }
/-- Reads each pad and gate value whose key is shown and that is not kept yet. -/
def gather (v : Vault L kem) (c : Cache) : Lower E L kem Cache := v.log.foldlM (fun c e => match e with
  | .used h k (.base y) true => if Spare y ∧ ¬ v.Hidden h ∧ c k y = none then
      (fun r => update c k (update (c k) y (some r))) <$> v.peek relayed k (.base y) else pure c
  | _ => pure c) c
/-- **From the real game to single attempts, with oracle calls that keep the state.** -/
def front : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Wide.Public engine) (Wide.Asked E L S) Wide.Output :=
  let P := Moves.front F S
  let vault : P.σ → Vault L kem | .inl s => s.2.vault | .inr s => s.2.vault
  { σ := P.σ × Cache, Z := P.Z, V := P.V, ν := P.ν, first i := (fun y => (y.1, y.2, fun _ _ => none)) <$> P.first i
    last a s := P.last a s.1
    host := fun
      | .inl (.inl (.oracle (.inr z))), s => (·, s) <$> ((vault s.1).peek (cached s.2) z.1 z.2).via Adaptive.After.widen
      | .inl (.inl (.corrupt i)), s => P.host (.inl (.inl (.corrupt i))) s.1 >>= fun r =>
          (r.1, r.2, ·) <$> (gather (vault r.2) s.2).via Adaptive.After.widen
      | x, s => (fun r => (r.1, r.2, s.2)) <$> P.host x s.1 }
end Steady
end Graupel.Reshare.Moves
