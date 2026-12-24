import Sylvanite.Proof.Impl.ProtoServe
import Sylvanite.Proof.Impl.ProtoEval
import Sylvanite.Proof.Impl.ReduceTrie
import Sylvanite.Gen.Reduce.Serve
import Sylvanite.Proof.Math.Cost.Mid
/-! How the state of the reduction's handlers is read as the state of `Cost.handler`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params

def SlotsRep {P : Params} (sl : serve.Slots) (p : (P.Slot → P.F) × (P.Slot → P.F)) : Prop :=
  Fps P.p sl.mu.val p.1 ∧ Fps P.p sl.gamma.val p.2

namespace Env
variable (E : Env)

/-- What the handlers need of the index and of the extractor. -/
structure ExtLink (X : E.S.OwnExt) (view : Bytes → Block → E.S.cl.L) where
  Ix : trie.Trie (alloc.vec.Vec U64) → E.S.cl.L → Prop
  empty : Ix .Empty []
  det : ∀ Λ st K π H, ((X.run Λ st K π).val H).isSome
  note : ∀ ix Λ (b : Slice U8) v, Ix ix Λ → extract.note E.cx.rg.zq E.cx.pa.decs ix b v ⦃ r =>
    Ix r (view (bytesV b.val) (blockV v) ++ Λ) ⦄
  witness : ∀ (s : serve.State) (ck : E.S.ClientKey) Λ (info req : Slice U8) tw (u v : Slice U64)
    (tag : E.S.H.Tag) h (rq : E.S.Request), E.KeyRep s.key ck → Ix s.index Λ →
    bytesV info.val = tag.1.1 → E.TweakRep tw h → bytesV req.val = E.reqBytes rq →
    (E.N.cl.verify ⟨ck.kid, tag, h, rq.ct⟩ ck.K rq.π).val (fun q => E.H (.inl (.inr (.inl q)))) =
      some true →
    Coefs2 E.P.q E.P.N u.val (Ct.u (P := E.P) rq.ct) → Coefs2 E.P.q E.P.N v.val (Ct.v (P := E.P) rq.ct) →
    serve.witness E.cx s info tw req u v ⦃ r => ∃ sl w, r = some sl ∧
      (X.run Λ ⟨ck.kid, tag, h, rq.ct⟩ ck.K rq.π).val (fun q => E.H (.inl (.inr (.inl q)))) = some w ∧
      SlotsRep (P := E.P) sl (w.mu, w.gamma ck.K rq.ct) ⦄

structure StRep (Ix : trie.Trie (alloc.vec.Vec U64) → E.S.cl.L → Prop) (s : serve.State)
    (k : E.S.Pub) (k₁ : Fin E.P.e → E.P.F) (t : Cost.St E.S) : Prop where
  key : E.KeyRep s.key ⟨k.kid, k.full⟩
  k1 : Fp.Rep E.P.p s.k1 (∑ b, k₁ b)
  index : Ix s.index t.2.2
  seenOk : Trie.Ok s.seen
  seen : ∀ (tag : E.S.H.Tag) (ct : E.P.Ct) key, bytesV key = ct.enc ++ tag.1.1 →
    Option.Rel (SlotsRep (P := E.P)) (Trie.look s.seen key) (t.2.1 tag ct)
  slots : ∀ key v, Trie.look s.seen key = some v →
    v.mu.val.length = E.P.nMain + E.P.nChk ∧ v.gamma.val.length = E.P.nMain + E.P.nChk
  cntOk : Trie.Ok s.cnt
  cnt : ∀ key, ((Trie.look s.cnt key).map (·.val)).getD 0 = t.1 (bytesV key)

end Env
end Sylvanite.Impl
