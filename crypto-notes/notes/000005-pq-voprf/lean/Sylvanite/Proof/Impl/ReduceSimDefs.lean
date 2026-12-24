import Sylvanite.Proof.Impl.NizkPkLink
import Sylvanite.Spec.Math.Cost.MidInst
import Sylvanite.Proof.Math.Cost.Mid
import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Protocol.Final
import Sylvanite.Gen.Reduce.Publish
/-! What the code of the key-proof simulator computes. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite
open Nizk Suite Hash

namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

open Classical in
/-- The part of `publish` that simulates the key proof, for tree digests `td` and chain values `hs`. -/
noncomputable def simProg (pk : PubKey C.hashes) (M : P.MatA) (z : Fin (k.J + 0) → ZMod P.q)
    (coins : k.Coins) (td hs : ℕ → Digest) : Comp (C.full c k).pk.Q (C.full c k).pk.R
      (Option (C.full c k).pk.Proof × Log (C.full c k).pk.Q (C.full c k).pk.R) :=
  let T := k.tail C.hashes
  let I := T.iop.comap fun s : PubKey C.hashes => (s, M)
  do
    let h₀ ← romOracle.hash (.init pk)
    let xs ← forFin fun i : Fin 3 => romOracle.xof (.chal i (hs i))
    let ys ← forFin fun s : Fin I.maxNonce => romOracle.xof (.query (hs 3) s)
    let t : I.Tape Digest := (fun i => td i, fun i => hs i, xs, ys)
    pure (I.assemble pk h₀ t (T.viewδ (pk, M) (I.tapeXs t) (I.tapePos t) z
      (fun j => T.formT (pk, M) ((I.tapeXs t).getD 1 default) (T.chalβ (I.tapeXs t) j) z) 0 coins))

theorem publish_eq (zS M mat ws) : C.publish c k zS M mat ws = (do
    let pk : PubKey C.hashes := ⟨digestOf (ws.getD 0 []) 0, mat⟩
    let raw ← hash (S := C.full c k) (.expA pk.seed)
    let r ← liftPk (S := C.full c k) (C.simProg c k pk M (onList zS (ws.getD 1 []))
      (k.coinsOf (onList (Cost.modS P.q k.nCoins) (ws.getD 2 []))) (digestOf (ws.getD 3 []))
      (digestOf (ws.getD 4 [])))
    pure (r.1.map fun π => (pk, π, r.2.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++
      [⟨.inl (.expA pk.seed), fun ij => Cost.replStrm C (M ij.1 ij.2) (raw ij)⟩]))) := rfl

end Consts

namespace Impl

/-- The block `b` with the digest `d` in its first `digestWords` words. -/
def patchB (d : Digest) (b : Block) : Block := fun i => if h : i.val < num(digestWords) then d ⟨i, h⟩ else b i

abbrev Entry := alloc.vec.Vec U8 × Array U64 17#usize

def entV (e : Entry) : List Byte × Block := (bytesV e.1.val, blockV e.2)

/-- `es` holds the hash entries of `L` as strings; the other entries of `L` repeat `O`. -/
structure SimEntries {St Msg Leaf : Type} (w : Wire St Msg Leaf) (B : ℕ) (O : List Byte → Block)
    (L : Log (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest (Raw B))) (es : List (List Byte × Block)) :
    Prop where
  hash : ∀ x, x ∈ es ↔ ∃ q d, ⟨.inl q, d⟩ ∈ L ∧
    x = (w.enc (B := B) ⟨.inl q, ()⟩, patchB d (O (w.enc (B := B) ⟨.inl q, ()⟩)))
  fn : ∀ q d d', ⟨.inl q, d⟩ ∈ L → ⟨.inl q, d'⟩ ∈ L → d = d'
  xof : ∀ q x, ⟨.inr q, x⟩ ∈ L → x = (w.oracle B O).xof q

open Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- `ds` holds the digests `f 0, …, f (n - 1)`. -/
def Digests (n : ℕ) (ds : List (Array U64 num(digestWords)#usize)) (f : ℕ → Digest) : Prop :=
  ds.length = n ∧ ∀ i < n, digestV ds[i]! = f i

def SimulateOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) : Prop :=
  ∀ p st (pk : PubKey C.hashes) A h0 (u coins : Slice U64) (tree hs : Slice _) (out : alloc.vec.Vec Entry)
    (z : Fin (k.J + 0) → ZMod P.q) (v : Fin k.nCoins → ZMod P.q) (td hv : ℕ → Digest),
    nizk.params_pk cx.s cx.rg.zq suites.COS_T = .ok p → PkStmt.Rep h st ⟨pk.mat, A⟩ →
    digestV h0 = C.h0Pk hashFn pk → IsVec P.q k.J u.val (fun i => ext0 z i + 2 ^ (k.zb - 1)) →
    IsVec P.q k.nCoins coins.val (ext0 v) → Digests (2 * 2 ^ k.logD) tree.val td → Digests 4 hs.val hv →
    out.val.length ≤ 2 ^ 24 →
    ∃ r, (C.simProg c k pk A z (k.coinsOf v) td hv).val ((proofBytes hF f).pk.typedFn hashFn) = some r ∧
      sylvanite_reduce.publish.simulate cx p st h0 u coins tree hs out ⦃ o out' =>
        o.map (fun pf => wordsV pf.val) = r.1.map (proofBytes hF f).w ∧ (∀ pf ∈ o, pf.length ≤ 2 ^ 20) ∧
        (o.isSome → ∃ es, out'.val = out.val ++ es ∧ es.length ≤ 2 ^ 17 ∧
          (∀ e ∈ es, e.1.val.length ≤ 2 ^ 24) ∧
          SimEntries (C.pkCodec k).toWire k.B hashFn r.2 (es.map entV)) ⦄

end Impl
end Sylvanite
