import Sylvanite.Spec.QuantumRed
import Sylvanite.Spec.Leak.Data
import Sylvanite.Spec.Leak.Kept
import Sylvanite.Spec.Leak.RedKey
/-! The forger of Spec/QuantumRed for an adversary that sees the leakage of the code. -/
namespace Sylvanite
open Suite Nizk Final Quantum Scheme Bridge
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

variable (C c k) in
/-- `keptShown`, which looks past the first block of the last stream only if the nonce passes. -/
noncomputable def Leak.keptLazy : Leak.Kept C (proofs C.hashes c k) := fun pk π pattern => do
  let raw ← hash (S := C.suite (proofs C.hashes c k)) (.expA pk.seed)
  let l ← liftPk (S := C.suite (proofs C.hashes c k))
    (((k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)).replayShown k.shown
      (fun x => if x.grind k.g then x.tried k.logD k.l else []) romOracle pk π)
  pure (Leak.seedShown C pk.seed raw ++ Leak.bodyShown C pk.mat ++ [[0]] ++ pattern ++ [[1]] ++ l)

/-- It guesses one of `u` keys, runs the others with their leakage, makes the leakage of the
guessed key from attempts of its own and public values, and parses and caches as `Data.forger`
does. -/
noncomputable def Final.Data.forgerL (D : Data C (proofs C.hashes c k)) {M : Reg Bytes} (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans Leak.Shown) Forgery) : TypedForger ((Qrom M).via D.β.lower) :=
  cache D.W Data.emptyTag (Leak.redKey (shows C.hashes c k) D.W (Leak.keptLazy C c k)
    (Leak.guessOne (shows C.hashes c k) D.W D.Good D.β u A))

end Sylvanite
