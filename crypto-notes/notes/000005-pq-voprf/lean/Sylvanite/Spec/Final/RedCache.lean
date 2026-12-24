import Sylvanite.Spec.Final.RedOne
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
/-!
From the one-key game on byte strings, where a repeated ciphertext counts once, to the game on typed
messages, where every answer counts.
-/
namespace Sylvanite.Final
open Function (partialInv)
open Model Suite Seeding
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Model (TQ C N) (TR C N)}

abbrev TypedForger (M : Model (TQ C N) (TR C N)) := PubKey C.hashes → N.pk.Proof →
  M.Adv (C.suite N).OQ (C.suite N).OR (C.suite N).Forgery

open Classical in
/-- `Seeding.omuGame` in the model `M`. -/
noncomputable def typedOmu (B : TypedForger M) : M.Prog Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype Digest)
  let some (_, sk) ← hon (liftR ((C.seeding N).keyGen seed)) | pure false
  let (fg, n) ← serve (fun q n => liftR ((C.seeding N).omuOracle sk (.inl q) n)) (B sk.pk sk.π)
    fun _ => 0
  if (C.suite N).OneMore n fg then
    hon (liftR ((C.seeding N).lift (allC (fg.2.map fun io =>
      (fun o => decide (o = some io.2)) <$> (C.suite N).direct sk fg.1 io.1))))
  else pure false

/-- The server's test of a request, which needs no secret. -/
noncomputable def recheck {S : Suite} (k : S.ClientKey) (t : S.H.Tag) (r : S.Request) : S.M Bool := do
  let some h := S.H.toH (← hash (.ht k.kid t)) | pure false
  liftCl (S.cl.verify ⟨k.kid, t, h, r.ct⟩ k.K r.π)

/-- The responses given so far, by tag and ciphertext. -/
abbrev Cache := List ((Bytes × Bytes) × Bytes)

variable (W : (C.suite N).Codec)

/-- Parses the strings. A request with a known ciphertext is tested here and gets the known
response. -/
noncomputable def cached (k : (C.suite N).ClientKey) (pk : Bytes) : ∀ q : Scheme.One, Cache →
    M.Adv (C.suite N).OQ (C.suite N).OR (q.srv.Ans ℕ × Cache)
  | .eval info req, c => match partialInv W.tag info, partialInv W.req (cut req) with
    | some t, some r => match c.lookup (info, req.take (8 * P.ctWords)) with
      | some y => (fun b => (([0], if b then some y else none), c)) <$>
          alone (hon (liftR ((C.seeding N).lift (recheck k t r))))
      | none => (fun o => (([0], o.map W.resp),
          (o.map fun y => ((info, req.take (8 * P.ctWords)), W.resp y)).toList ++ c)) <$>
          call (RG := (C.suite N).OR) (.eval t r)
    | _, _ => pure (([0], none), c)
  | .check info input out, c =>
    match partialInv W.tag info, partialInv W.input input, partialInv encD out with
    | some t, some x, some d => (fun b => (([0], b), c)) <$> call (RG := (C.suite N).OR) (.check t x d)
    | _, _, _ => pure (([0], false), c)
  | .upkeep, c => pure (([0], some pk), c)

/-- The key as a client holds it, without testing its proof. -/
noncomputable def expandKey (pk : PubKey C.hashes) (π : N.pk.Proof) :
    (C.suite N).M (C.suite N).ClientKey := do
  let r ← hash (S := C.suite N) (.expA pk.seed)
  let kid ← hash (S := C.suite N) (.kid pk π)
  pure ⟨kid, ⟨pk.mat, (C.toA r).getD 0⟩⟩

/-- The typed forger. `t₀` is used only for an empty answer. -/
noncomputable def cache (t₀ : (C.suite N).H.Tag) (A : Scheme.OneAdv M ℕ) : TypedForger M :=
  fun pk π => do
    let k ← alone (hon (liftR ((C.seeding N).lift (expandKey pk π))))
    (fun o => parseFg W t₀ (o.1.1, o.1.2.map fun io => (io.1, (partialInv encD io.2).getD default))) <$>
      wrap (cached W k (W.pk (pk, π))) (A ([0], some (W.pk (pk, π), kref C k.kid))) []

/-- The calls of a classical typed forger in the terms of Spec/Bytes.lean. -/
noncomputable def toByte : ∀ q : (Empty ⊕ TQ C N) ⊕ (C.suite N).OQ,
    Comp (Bytes ⊕ ((C.suite N).OQ ⊕ (C.seeding N).XQ))
      (SumR (Bridge.RB Bytes Block) (SumR (C.suite N).OR (C.seeding N).XR))
      (SumR (SumR Empty.elim (TR C N)) (C.suite N).OR q)
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl b)) => liftL (Comp.ask (R := Bridge.RB Bytes Block) b)
  | .inl (.inr (.inr q)) => liftR (toOmu q)
  | .inr q => liftR (liftL (Comp.ask q))

end Sylvanite.Final
