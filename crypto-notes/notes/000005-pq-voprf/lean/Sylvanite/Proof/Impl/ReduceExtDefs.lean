import Sylvanite.Proof.Impl.ReduceTrie
import Sylvanite.Proof.Impl.NizkLinkGen
import Sylvanite.Gen.Reduce.Serve
import Sylvanite.Spec.Math.Cost.MidInst
import Sylvanite.Proof.Math.Cost.Mid
import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Protocol.Final
/-! How the extractor's index is read as the list of the adversary's leaf and node queries. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts

/-- The values of a leaf: the rows in the order `ix`, then the masks. -/
def leafF {q n η : ℕ} {ι : Type} (ix : ι ≃ Fin n) (v : Leaf (ZMod q) ι η) (i : ℕ) : ZMod q :=
  if i < n then ext0 (fun r => v.1 (ix.symm r)) i else ext0 v.2 (i - n)

/-- The index answers as the oldest entries of `Λ` do. -/
structure IndexRep {q n η : ℕ} {ι St Msg X : Type} (dom : ℕ) (ix : ι ≃ Fin n)
    (t : trie.Trie VecU)
    (Λ : Log (Q St Msg (Leaf (ZMod q) ι η) Digest) (Ans St Msg (Leaf (ZMod q) ι η) Digest X)) :
    Prop where
  ok : Trie.Ok t
  node : ∀ j < 2 ^ 32, ∀ d (key : List U8), bytesV key = hashIn (tag (dom + 3) j) (List.ofFn d) →
    Option.Rel (fun (v : VecU) ab => wordsV v.val = List.ofFn ab.1 ++ List.ofFn ab.2)
      (Trie.look t key) (firstNode Λ j d)
  leaf : ∀ j < 2 ^ 32, ∀ d (key : List U8), bytesV key = hashIn (tag (dom + 2) j) (List.ofFn d) →
    Option.Rel (fun (v : VecU) l => IsVec q (n + η) v.val (leafF ix l))
      (Trie.look t key) (firstLeaf Λ j d)

/-- The `d + 1` least positions that pass the degree test. -/
noncomputable def picked {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d : ℕ} (N : ℕ) (pt : ℕ → F)
    (f : ℕ → Option (Leaf F ι η)) (Γ : Fin η → ι → F) (Cm : Polys F η d) : List ℕ :=
  ((goodSet N pt f Γ Cm).sort (· ≤ ·)).take (d + 1)

/-- `resolve`, then `gather`: the points and the row values at the picked positions. -/
def GatherSpec : Prop :=
  ∀ {q n η d B : ℕ} [Fact q.Prime] {ι St Msg X : Type} [Fintype ι] (ix : ι ≃ Fin n) {z : zq.Zq}
    {p : nizk_decs.Decs} (t : trie.Trie VecU) (Λ : Log _ (Ans St Msg (Leaf (ZMod q) ι η) Digest X))
    (rt : Array U64 num(digestWords)#usize) (gm cm : Slice VecU) (Γ : Fin η → ι → ZMod q) (Cm : Polys (ZMod q) η d),
    Zq.WF z q → Decs.WF q p B → p.nr.val = n → p.eta.val = η → p.d1.val = d + 1 →
    IndexRep (Decs.dom p) ix t Λ → IsMat q η n gm.val (ext2 fun j i => Γ j (ix.symm i)) →
    IsMat q η (d + 1) cm.val (ext2 Cm) →
    let pt := nttPoint p.logn.val (p.psi.val : ZMod q)
    let g := committedFirst Λ p.logn.val (digestV rt)
    let S := picked (2 ^ p.logn.val) pt g Γ Cm
    (do let r ← extract.resolve p t rt; extract.gather z p t r gm cm) ⦃ xs cols =>
      IsVec q S.length xs.val (fun j => pt (S.getD j 0)) ∧
      IsMat q S.length n cols.val fun j => ext0 fun i => rowVal g (ix.symm i) (S.getD j 0) ⦄

/-- Row `j` holds the coefficients of the Lagrange basis polynomial of point `j`. -/
def BasisSpec : Prop :=
  ∀ {q s : ℕ} [Fact q.Prime] {z : zq.Zq} (xs : Slice U64) (len : Usize) (x : ℕ → ZMod q),
    Zq.WF z q → IsVec q s xs.val x → Set.InjOn x (Finset.range s) → s ≤ len.val → len.val ≤ 2 ^ 15 →
    extract.basis z xs len ⦃ r => IsMat q s len.val r.val
      fun j i => (Lagrange.basis (Finset.range s) x j).coeff i ⦄

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)]
  {c : ClientCfg P (Kx e β)} {k : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

variable (C c k) in
/-- The index of the client proof's calls. -/
def Ix (t : trie.Trie VecU) (Λ : (C.full c k).cl.L) : Prop :=
  IndexRep (St := ClSt C.hashes) (Msg := TailA.Msg (ZMod P.q) (Kx e β) (c.k + c.l) c.η (c.J₀ + c.J₁))
    (X := Raw c.B) (η := c.η) (C.dom 0x40) (TailA.rowIx c.nr c.e) t Λ

/-- The link reads the key matrix as `nizkLink` does. -/
def Link.MxOk (L : Link wf h f) : Prop :=
  ∀ mx K, L.nz.Mx mx K → KeyMat C.logN wf.rg.root cx.pa.shape mx (keyM K)

variable (cx h f) in
def NoteSpec : Prop :=
  ∀ nZ zS t Λ (b : Slice U8) (v : Array U64 17#usize), Ix C c k t Λ →
    extract.note cx.rg.zq cx.pa.decs t b v ⦃ r => Ix C c k r
      (Cost.view (Z := C.seeded c k) (bridge h (proofBytes h f)) (C.parts c k nZ zS) (bytesV b.val)
        (blockV v) ++ Λ) ⦄

def WitnessSpec (L : Link wf h f) : Prop :=
  ∀ (s : serve.State) (ck : L.env.S.ClientKey) (Λ : (C.full c k).cl.L) (info req : Slice U8) (u v : Slice U64)
    (tw : phash.Tweak) (tag : L.env.S.H.Tag) (rq : L.env.S.Request) (hv : Fin P.e → P.F),
    L.env.KeyRep s.key ck → Ix C c k s.index Λ → bytesV info.val = tag.1.1 →
    bytesV req.val = L.env.reqBytes rq → L.env.TweakRep tw hv →
    Coefs2 P.q P.N u.val (Params.Ct.u (P := P) rq.ct) → Coefs2 P.q P.N v.val (Params.Ct.v (P := P) rq.ct) →
    ((C.full c k).cl.verify ⟨ck.kid, tag, hv, rq.ct⟩ ck.K rq.π).val
      ((proofBytes h f).cl.typedFn hashFn) = some true →
    ∃ w : P.ClWit, ((C.extractor c k).run Λ ⟨ck.kid, tag, hv, rq.ct⟩ ck.K rq.π).val
        ((proofBytes h f).cl.typedFn hashFn) = some w ∧
      serve.witness cx s info tw req u v ⦃ r => ∃ sl, r = some sl ∧
        Fps P.p sl.mu.val w.mu ∧ Fps P.p sl.gamma.val (w.gamma ck.K rq.ct) ⦄

omit [NeZero e] in
theorem Ix.empty : Ix C c k .Empty [] :=
  ⟨Trie.ok_empty, fun _ _ _ _ _ => .none, fun _ _ _ _ _ => .none⟩

end Sylvanite.Impl
