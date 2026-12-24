import Sylvanite.Spec.Leak.Protocol
/-! A public program that recomputes what the KeyGen attempt that is kept shows. -/
namespace Sylvanite

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type}
  (P : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words)
  (tried : X → Words) {m : Type → Type*} [Monad m] (O : Oracle m St Msg Leaf Digest X)

/-- What the rounds with the messages `rest` show, after `ms` and `xs`, and the last chain value. -/
def replayRounds (st : St) : List Msg → Digest → List Msg → List X → m (Words × Digest)
  | [], h, _, _ => pure ([], h)
  | mi :: rest, h, ms, xs => do
    let x ← O.xof (.chal xs.length h)
    let h' ← O.hash (.absorb xs.length h mi)
    let l ← replayRounds st rest h' (ms ++ [mi]) (xs ++ [x])
    pure (shown st (ms ++ [mi]) (xs ++ [x]) ++ l.1, l.2)

/-- What the prover showed, from its proof. -/
def replayShown (st : St) (π : Proof Msg Part Digest) : m Words := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  let l ← replayRounds shown O st (π.msgs.take P.n) h₁ [] []
  let x ← O.xof (.query l.2 π.nonce)
  pure (l.1 ++ (List.replicate π.nonce [0] ++ [[1]]) ++ tried x)

end Nizk.Iop

namespace Leak
open Suite Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

/-- What the KeyGen attempt that returns `pk` and `π` shows, given which of the prover's coin words
were rejected. -/
noncomputable def keptShown (pk : PubKey C.hashes) (π : (proofs C.hashes c k).pk.Proof)
    (pattern : Words) : (C.suite (proofs C.hashes c k)).M Words := do
  let raw ← hash (S := C.suite (proofs C.hashes c k)) (.expA pk.seed)
  let l ← liftPk (S := C.suite (proofs C.hashes c k))
    (((k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)).replayShown k.shown
      (Raw.tried k.logD k.l) romOracle pk π)
  pure (seedShown C pk.seed raw ++ bodyShown C pk.mat ++ [[0]] ++ pattern ++ [[1]] ++ l)

end Leak
end Sylvanite
