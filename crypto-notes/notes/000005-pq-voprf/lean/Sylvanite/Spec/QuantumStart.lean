import Sylvanite.Spec.Final.Lazy
import Sylvanite.Spec.Math.Cost.Pub
/-!
The classical start of the reductions, by programs that read few strings: a KeyGen attempt, and
the publication of a key with a simulated proof.
-/
namespace Sylvanite
open Suite Bridge

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

/-- Reads the streams of the nonces `s, s + 1, …` into `f` until one passes the grinding test. -/
def search (h : D) : ℕ → ℕ → (ℕ → X) → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) (ℕ → X)
  | 0, _, f => pure f
  | r + 1, s, f => romOracle.xof (.query h s) >>= fun x =>
    if P.grind x then pure (Function.update f s x) else search h r (s + 1) (Function.update f s x)

/-- The simulator for the view `vw`, with the digests `tree` and `hs`. It reads its streams from
the oracle, so only digests are left to set. -/
noncomputable def simL [Inhabited D] [Inhabited X] [Inhabited Msg] [Inhabited Leaf]
    (vw : List X → List ℕ → List Msg × List Leaf) (st : St) (tree : Fin (2 * 2 ^ P.logN) → D)
    (hs : ℕ → D) : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X)
      (Option (Proof Msg Part D) × TLog St Msg Leaf D X) := do
  let h₀ ← romOracle.hash (.init st)
  let xs ← forFin fun i : Fin P.n => romOracle.xof (.chal i (hs i))
  let ys ← P.search (hs P.n) P.maxNonce 0 default
  let r := P.asm vw st h₀ (tree, fun i => hs i, xs, fun s => ys s)
  pure (r.1, r.2.filter (·.1.isLeft))

end Nizk.Iop

namespace Cost
open Nizk Consts Final
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R)

/-- Attempt number `a` of KeyGen on the seed in the words `ws`. -/
noncomputable def tryL (a : Fin P.keyTries) (ws : List Word) : Comp Bytes (RB Bytes Block) Bool :=
  (succeeds (C.seeded c k) a (digestOf ws 0)).subst fun q => lazyRead β (.inr q)

/-- A query of the key proof; a nonce costs one block unless it passes the grinding test. -/
noncomputable def readPk : ∀ q : (C.full c k).pk.Q,
    Comp Bytes (RB Bytes Block) ((C.full c k).pk.R q)
  | .inr (.query h n) => askNonce k.B (domOf C 0x80) k.g h n
  | q => β.read (.inl (.inr (.inr q)))

/-- `Consts.publish` on strings. -/
noncomputable def publishL (zS : Sampler (Fin (k.J + 0) → ZMod P.q)) (M : P.MatA) (mat : P.PubMat)
    (ws : List (List Word)) : Comp Bytes (RB Bytes Block)
      (Option (PubKey C.hashes × (C.full c k).pk.Proof × Log (C.full c k).Q (C.full c k).R)) := do
  let pk : PubKey C.hashes := ⟨digestOf (ws.getD 0 []) 0, mat⟩
  let raw ← β.read (.inl (.inl (.expA pk.seed)))
  let r ← ((pkIop C k M).simL (pkView C k pk M (onList zS (ws.getD 1 []))
    (k.coinsOf (onList (modS P.q k.nCoins) (ws.getD 2 [])))) pk
    (fun i => digestOf (ws.getD 3 []) i) (digestOf (ws.getD 4 []))).subst (readPk β)
  pure (r.1.map fun π => (pk, π, r.2.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++
    [⟨.inl (.expA pk.seed), fun ij => replStrm C (M ij.1 ij.2) (raw ij)⟩]))

/-- Draws the words, sets the matrix and the digests, and hashes the key id. -/
noncomputable def pubS (nZ : ℕ) (zS : Sampler (Fin (k.J + 0) → ZMod P.q)) (M : P.MatA)
    (mat : P.PubMat) : U (C.full c k) (Option (C.full c k).Pub) := do
  let ws ← draws (C.parts c k nZ zS).sizes
  let some (pk, π, E) ← onPub (publishL β zS M mat ws) | pure none
  E.reverse.forM (setQ β)
  let kid ← lower β (OwnM.hon (hash (.kid pk π)))
  pure (some ⟨pk, π, kid, M⟩)

end Cost
end Sylvanite
