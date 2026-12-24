import Graupel.Statement.Reductions.Ciphertexts
open Graupel.Lock Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Real (exp exp_pos rpow_le_rpow)
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Engine Caps Top Output raised)
open Graupel (Streams)
variable {E : Engine} (S : Setup E)

def inputs (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) (i : Fin n) (a : Fin #(P \ S.bad)) :
    tableSampler.W (k.draw i) := S.cut _ (modulus k) (v (S.hon P a) i)
abbrev Over (E : Engine) := Prog ((Sign.Top ⊕ SumRequest tableSampler) ⊕ Empty) (Two (SmudgeReply tableSampler (Top.Ans E)) Nothing)
def up (z : Sign.Top) : Over E (z.Ans E) := call (Sum.inl (Sum.inl z))
def plainX (κ : Keys E) (α : Streams) (k : Fin 7) (i : Fin (5 * 256 + 6 * 256)) : ℝ :=
  let r := scaledNonce (E.nonce (E.generate (E.key κ.x) α) k); Fin.append r.1 r.2 i / q
def armed (κ : Keys E) (α : Streams) (k : Fin 7) (c : Challenge) : Picked :=
  let v := E.gate (E.generate (E.key κ.x) α) k c κ.k.s κ.k.γ; ⟨0, v.1, v.2⟩
def plainLock (κ : Keys E) (o : Picked) (a : Fin 5 → LockMatrix) (l' : Fin P4) {n : ℕ} (π : Fin n) : ℝ :=
  Lock.mask a κ.k.D (o.delta l') (o.rejected l') (.ofNat _ π)
def plainZ (κ : Keys E) (c : Challenge) (i : Fin (5 * 256)) : ℝ := (scale c κ.k.s.1 i : ℤ) / q

end Graupel.Proof.Up.Sums
