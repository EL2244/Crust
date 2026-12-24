import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Rime.Proof.KeyGeneration.PrfSpec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.OpenSessions.Plan
import Rime.Proof.Sessions.Plan
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Common Rime.Keygen
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
def Within (F : (I → Prog Q R α) → I' → Prog Q' R' α') (n : ℕ) : Prop := ∀ A i, Law.Calls (fun _ => true) (F A i) n
def cutAnswer {ℓ : Line} (W : World ℓ.n) (f : Bytes → Prog Q R Out) (draw : Place → Prog Q R (Option (Fin ℓ.K → Pair))) :
    (x : Tries.Call ℓ) → Tries.State ℓ × Bool → Prog Q R (x.Reply × Tries.State ℓ × Bool)
  | .bind .., (s, true) => pure (none, s, true)
  | x, s => Sess.boxAnswer W f draw x s
def toStreamsCut (ℓ : Line) (W : World ℓ.n) (weak : Bool) :
    Layer (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) Unit (fun _ : Unit => Strings) Bool :=
  { Sess.toStreams ℓ W weak with host := cutAnswer W (fun y => call (Sum.inr y)) (Sess.twice (Sess.above ())) }
def Streams : Prop := ∀ (ℓ : Line) (W : World ℓ.n) weak,
  (∀ B, streams W.prf ((toStreamsCut ℓ W weak).run B ()) = streams W.prf ((Sess.toStreams ℓ W weak).run B ())) ∧
  Within (toStreamsCut ℓ W weak).run (2 * ℓ.K * W.qS)
def Decaps : Prop := ∀ G (T : Signer G) c C' ld r j i,
  Within (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) (2 * (G.n - 1))
def Uses {G : Setting} (T : Signer G) (b w : ℕ) : Prop := ∀ c C' ld r i,
  Within (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)))
    (b * G.W.qOff + 3 * w * G.W.qC + 2 * G.n * G.W.qRun + 64)
def Prfs : Prop := (∀ (ℓ : Line) (W : World ℓ.n), Uses (Open.signer ℓ W) 1 (Sess.work ℓ)) ∧
  ∀ (ρ : Row) (W : World ρ.n), Uses (Masked.signer ρ W) 0 (Share.work ρ)
def Asked : Prop := Streams ∧ Decaps ∧ Prfs
end Rime.Costs
