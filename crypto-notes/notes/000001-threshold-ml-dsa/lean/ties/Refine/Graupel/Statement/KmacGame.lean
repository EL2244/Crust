import Refine.Graupel.Statement.Hash
import Graupel.Statement.Problems
/-! # KMACXOF256 as a problem

A call of the problem names a key, a customization string and an input, as bytes, and gets the first L bytes of the stream
or a uniform string. The problem has one key for each ordered pair of 128 parties. -/
noncomputable section
namespace Refine.Graupel.Kmac
open Common _root_.Graupel
open Refine.Graupel.Hash (Stream start)
open Fips204.Keccak (kmacXof256)

/-- A string of L bytes, continued by zeros. -/
def ext {L : ℕ} (v : Fin L → Fin 256) : Stream := fun i => if h : i < L then v ⟨i, h⟩ else 0
/-- The name of a key, the customization string and the input. -/
abbrev Strings := (Party × Party) × Bytes × Bytes
/-- KMACXOF256 under independent uniform keys, or a random function, on L bytes. -/
def kmacPrf (L : ℕ) : Bool → Game Unit (fun _ : Strings => Fin L → Fin 256) Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key)))
      (fun s K => pure (start (kmacXof256 (List.ofFn (K s.1)) s.2.2 s.2.1) L, K)) fun b _ => pure b
  | false => .on (V := fun _ : Strings => Fin L → Fin 256) (fun _ => unif _) (pure ((), ())) (fun z u => (·, u) <$> call z)
      fun b _ => pure b
end Refine.Graupel.Kmac
