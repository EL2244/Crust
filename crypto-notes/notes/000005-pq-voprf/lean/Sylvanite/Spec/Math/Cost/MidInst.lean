import Sylvanite.Spec.Math.Cost.Mid
import Sylvanite.Spec.Math.Cost.Samp
import Sylvanite.Spec.Math.Protocol.Final
import Sylvanite.Spec.Math.Protocol.Bytes.Proofs
/-! The extractor and the simulator of the reduction on strings, for the proofs of SPEC 7 and 8. -/
namespace Sylvanite
open Suite

namespace Nizk
variable {St Msg Leaf D X : Type} [DecidableEq D]

/-- Leaves and nodes that have an encoding. -/
def isTree : Q St Msg Leaf D → Bool
  | .inl (.leaf i _) => decide (i < 2 ^ 32)
  | .inl (.node i _ _) => decide (i < 2 ^ 32)
  | _ => false

end Nizk
open Nizk

namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

open Classical in
noncomputable def extractor : (C.full c k).OwnExt where
  keep := isTree
  run Λ st _ π := do
    let h₀ ← romOracle.hash (.init st)
    let h₁ ← romOracle.hash (.root h₀ π.rt)
    let x ← romOracle.xof (.chal 0 h₁)
    pure (Client.toWit (c.read
      ((c.tail C.hashes).extW (committedFirst Λ c.logN π.rt) π.msgs [x])))

/-- Digest number `i` of a list of words. -/
def digestOf (ws : List Word) (i : ℕ) : Digest := fun j => ws.getD (num(digestWords) * i + j) 0

/-- A sampler on a list of words, followed by zeros. -/
def onList {α} (p : Sampler α) (ws : List Word) : α := (p.run fun i => ws.getD i 0).1

open Classical in
/-- The words are the seed of `A`, the coins of `zS`, those of the prover, the digests of the
tree by heap index, and the chain values `h₁, …, h₄`. -/
noncomputable def publish (zS : Sampler (Fin (k.J + 0) → ZMod P.q)) (M : P.MatA) (mat : P.PubMat)
    (ws : List (List Word)) : (C.full c k).M
      (Option (PubKey C.hashes × (C.full c k).pk.Proof × Log (C.full c k).Q (C.full c k).R)) := do
  let pk : PubKey C.hashes := ⟨digestOf (ws.getD 0 []) 0, mat⟩
  let raw ← hash (S := C.full c k) (.expA pk.seed)
  let coins := k.coinsOf (onList (Cost.modS P.q k.nCoins) (ws.getD 2 []))
  let T := k.tail C.hashes
  let I := T.iop.comap fun s : PubKey C.hashes => (s, M)
  let hs := digestOf (ws.getD 4 [])
  let r ← liftPk (S := C.full c k) do
    let h₀ ← romOracle.hash (.init pk)
    let xs ← forFin fun i : Fin 3 => romOracle.xof (.chal i (hs i))
    let ys ← forFin fun s : Fin I.maxNonce => romOracle.xof (.query (hs 3) s)
    let t : I.Tape Digest := (fun i => digestOf (ws.getD 3 []) i, fun i => hs i, xs, ys)
    let z := onList zS (ws.getD 1 [])
    pure (I.assemble pk h₀ t (T.viewδ (pk, M) (I.tapeXs t) (I.tapePos t) z
      (fun j => T.formT (pk, M) ((I.tapeXs t).getD 1 default) (T.chalβ (I.tapeXs t) j) z) 0 coins))
  pure (r.1.map fun π => (pk, π,
    r.2.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++ [⟨.inl (.expA pk.seed), fun ij => Cost.replStrm C (M ij.1 ij.2) (raw ij)⟩]))

/-- `nZ` words go to `zS`. The stream of `A` and the key proof's calls are shared. -/
noncomputable def parts (nZ : ℕ) (zS : Sampler (Fin (k.J + 0) → ZMod P.q)) :
    Cost.Parts (C.full c k) where
  X := C.extractor c k
  sizes := [num(digestWords), nZ, k.nCoins * 5, num(digestWords) * (2 * 2 ^ k.logD), num(digestWords) * 4]
  publish := C.publish c k zS
  shared b := decide (kindOf b = 0x10 ∨ (0x80 ≤ kindOf b ∧ kindOf b ≠ 0x87))

end Consts
end Sylvanite
