import Quantum.Statement.Model
import Shared.Gauss.Hints.HintRing
import Moulin.Model.IdealSigner
import Moulin.Model.Window.Defs
noncomputable section
namespace Moulin.Proof.Chain
open Classical Shared.Games Common Moulin.Proof.Box
open Common (Game Sends)
/-- One key, one resharing, one block and one commitment. -/
def few : Caps := ⟨1, 1, 1, 1⟩
def loose (C : Caps) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer C (step C)) fun o l => verdict o (l.map fun k => { k with tries := ⟨[], []⟩ })
/-- The offset number `k` of the nonce: a signed monomial in each of the first two polynomials. -/
def shiftOf (k : Fin 8192) : Vec 5 Fq := fun p =>
  let mono (e : ℕ) : Fq := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (k % 512) else if p.divNat = 1 then mono (k / 512) else 0
def honest (cls : Class) (a : Both Fp) (m : Bytes) : OptionT (Prog Call Call.Reply) (Bytes × Sig) := do
  let step (x : Step) : OptionT (Prog Call Call.Reply) x.Value := .mk (call (Call.under 0 x))
  let hash (y : Bytes) : Prog Call Call.Reply Out := call (Call.ora (.h y))
  discard (OptionT.mk (call (Call.key cls))); discard (step (.mask 0 0))
  let rho := rhoOf (← step (.seed 0)); discard (step (.sums 0)); let T := reduced (← step .publish).2
  discard (step (.mask 1 0)); discard (step (.seed 1)); discard (step (.sums 1))
  discard (step (.use (.block 0 fun _ => a))); let w ← step (.use (.commit 0 0 m 0 0))
  let A ← OptionT.lift (call (Call.ora (.a rho))); let mu ← OptionT.lift (digest hash ⟨rho, A, high T⟩ m)
  let p ← OptionT.mk (pickOffset cls.row hash A mu (digits w 0 0)); discard (step (.use (.test 0 0 p.c)))
  let z ← OptionT.mk (Option.join <$> (step (.use (.release 0 0))).run)
  pure (m, ⟨p.ct, z + shiftOf p.k, fun _ => false⟩)
def handed (p : OptionT (Prog Call Call.Reply) (Bytes × Sig)) : Caller := fun _ => (fun f => ⟨f.map (0, ·), []⟩) <$> p.run
/-- The caps, the order of calls and the tests can be met, and the test on μ takes one caller's win away. -/
def Answers : Prop := ∀ cls m, ∃ a, 0 < (loose few).chance (handed (honest cls a m)) ∧
  (signs few).chance (handed (honest cls a m)) = 0
/-- One caller wins by a forgery and one by a key, each with a chance above 0, at the matrix 0, the key 0 and the
challenge 0. -/
def Wins : Prop := ∀ forgery : Bool, ∃ (B : Quantum.Attacker Unit Call Call.Reply Output) (h M : ℕ),
  B.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (B.shadow i) (h + 1)) ∧ Sends Call.isOra B.shadow M ∧
  (∀ i, Leaves (fun o => if forgery then o.guesses = [] else o.forgery = none) (B.shadow i)) ∧ 0 < (signs few).chance B.shadow
def Witnesses : Prop := Answers ∧ Wins
end Moulin.Proof.Chain
