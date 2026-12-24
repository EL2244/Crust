import Common.Hops.Gains
import Common.OracleGames.Proof.RelayComp
noncomputable section
namespace Graupel.Proof.Hide
open Classical Function Common
open Common (Game Gains)
open Common.Hop (Caller)

abbrev Seed := Fin 32 → Fin 256
structure Setup where
  (Name O Stream : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z))
  [names : Finite Name] [values : Fintype Stream] [filled : Nonempty Stream]
attribute [instance] Setup.names Setup.values Setup.filled
variable (S : Setup)
abbrev Cell := S.Name × Seed
abbrev Ora := S.O ⊕ Cell S
abbrev Ora.Ans : Ora S → Type := Two S.VO fun _ => S.Stream
def Ora.law : (z : Ora S) → PMF (Ora.Ans S z) := laws S.νO fun _ => unif S.Stream
inductive Call | ora (z : Ora S) | send (n : S.Name) (released : Bool)
abbrev Call.Reply : Call S → Type | ora z => z.Ans S | send .. => Option (Option Seed × S.Stream)
def Call.isOra {S : Setup} : Call S → Bool | ora _ => true | send .. => false
def Call.releases {S : Setup} : Call S → Bool | send _ r => r | ora _ => false

abbrev X := Prog (Ora S) (Ora.Ans S)
def drawn (n : S.Name) : X S (Seed × S.Stream) := do
  let sd ← sample (unif Seed)
  let y ← call (Sum.inr (n, sd))
  pure (sd, y)
def serve (shut : S.Name → X S S.Stream) : (x : Call S) → List S.Name → X S (x.Reply × List S.Name)
  | .ora z, l => (·, l) <$> call z
  | .send n released, l => if n ∈ l then pure (none, l) else
      if released then (fun y => (some (some y.1, y.2), n :: l)) <$> drawn S n
      else (fun y => (some (none, y), n :: l)) <$> shut n
def boxed (shut : S.Name → X S S.Stream) : Game Unit (Call.Reply S) Bool :=
  .on (Ora.law S) (pure ((), [])) (serve S shut) fun b _ => pure b
def real : Game Unit (Call.Reply S) Bool := boxed S fun n => Prod.snd <$> drawn S n
def ideal : Game Unit (Call.Reply S) Bool := boxed S fun _ => sample (unif S.Stream)

def mass : ℝ := 1 / 2 ^ 256
def Bound : Prop := ∀ (S : Setup) B (v : Gains) (n : ℕ), v.Bounds Call.isOra B → Law.Calls Call.releases (B ()) n →
  Near ((real S).chance B) ((ideal S).chance B) (v.hideX 1 n mass) (v.hideE 1 n mass)
def Sent : Prop := ∀ (S : Setup) (B : Caller (Call.Reply S)) (n : ℕ), Sends Call.isOra B n →
  Law.Calls Call.releases (B ()) n
def Masks : Prop := ∀ (M : Type) [AddCommGroup M] [Fintype M] (a : M), (unif M).map (a + ·) = unif M
end Graupel.Proof.Hide
