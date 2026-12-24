import Meta.Num
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Final.RedEcho
/-! The simulators of Spec/Final for the parties with the leakage of the code. -/
namespace Sylvanite.Leak
open Function (partialInv)
open Suite Seeding Bridge Words Final Classical
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop)

/-- Blind on fresh tapes with a dummy in every slot. No point is zero. -/
noncomputable def dummyBlind (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag) :
    (C.suite N).M (Shown × Option ((C.suite N).Request × (P.Slot → P.F))) := do
  let raw ← hash (S := C.suite N) (.ht ck.kid tag)
  let some h := C.hashes.toH raw | pure ((0, tagShown raw), none)
  let ts ← Comp.coin (PMF.uniformOfFintype (Fin P.blindTries → (C.seeding N).BT))
  let r ← liftCl (S := C.suite N) (firstL (fun t =>
    Prod.map id (Option.map (Prod.map id fun c => P.slots c.w)) <$>
      attempt L ck tag h (fun _ => none) t) (List.ofFn ts))
  pure ((r.1.1, tagShown raw ++ List.replicate P.nMain [0] ++ r.1.2), r.2)

noncomputable def clientSim : (typed W (parties L W) Good).ClientSim where
  St := Option (Dummy P)
  Dev := P.F
  start ck tag lens := match partialInv W.tag tag with
    | some t => if lens.length ≠ P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n then pure ((0, []), none) else
      Prod.map id (Option.map fun o => (W.req o.1, some (ck.kid, t, o.1.ct, o.2))) <$>
        liftR ((C.seeding N).lift (dummyBlind L ck t))
    | none => pure ((0, []), none)
  finish st r := (fun o => (((0, if st.isSome then finalShown W r o.1.2.isSome else []), o.1.2), o.2)) <$>
    (Final.clientSim W Good).finish st r
  one := 1
  fn := (Final.clientSim W Good).fn

/-- What TagLift shows, then `l` if it succeeds and the input is not too long. -/
noncomputable def afterTag (ref tag : Bytes) (len : ℕ) (l : Words) :
    Comp (TQ C N) (TR C N) (Shown × Bool) :=
  match partialInv (kref C) ref, partialInv W.tag tag with
  | some kid, some t =>
    (fun r => let ok := (C.hashes.toH r).isSome && len < 65535
      ((0, tagShown r ++ if ok then l else []), ok)) <$>
      liftR ((C.seeding N).lift (hash (S := C.suite N) (.ht kid t)))
  | _, _ => pure ((0, []), false)

/-- A permitted evaluation shows that neither `x` nor `z` is zero; a test shows its verdict. -/
noncomputable def lastT : (typed W (parties L W) Good).Last :=
  { Final.lastT W Good with
    permit := fun ref tag len => afterTag W ref tag len [[0], [0]]
    verdict := fun ref tag len n b =>
      if n = num(digestBytes) ∧ len < 65535 then Prod.fst <$> afterTag W ref tag len (bit (¬ b))
      else pure (0, []) }

/-- The same over strings. -/
noncomputable def last (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) :
    (scheme W (parties L W) Good β).Last := (lastT L W Good).left β.lower

/-- The server's answers to simulated requests. -/
noncomputable def echo : (typed W (parties L W) Good).Echo (clientSim L W Good) where
  reply st := liftR (reply W st)
  again pk t req resp := ((0, []), ·) <$> liftR (again W pk t req resp)

end Sylvanite.Leak
