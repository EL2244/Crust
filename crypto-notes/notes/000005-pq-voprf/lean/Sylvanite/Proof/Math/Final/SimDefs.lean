import Sylvanite.Spec.GamesObserve
import Sylvanite.Proof.Math.Protocol.Bytes.KidClient
/-! Typed clients given by a Blind and a Finalize that ask for no key id and expand no seed. -/
namespace Sylvanite.Suite
variable {S : Suite} {O : Type}

/-- The answers of `CQ` when accepted sessions return a value in `O`. -/
abbrev CRo (S : Suite) (O : Type) : S.CQ → Type
  | .hash q => S.R q
  | .start .. => ℕ × Option S.Request
  | .finish .. => Option O

structure Gen (S : Suite) (O : Type) where
  St : Type
  blind : S.ClientKey → S.H.Tag → S.Inputs → S.M (ℕ × Option (S.Request × St))
  fin : St → S.Response → S.M (Option O)
  quietB : ∀ ck t xs, (blind ck t xs).Cost wKey 0
  quietF : ∀ st r, (fin st r).Cost wKey 0

/-- The clients, with key validation `chk` in every session. -/
noncomputable def Gen.oracle (Γ : S.Gen O) (chk : PubKey S.H → S.pk.Proof → S.M (Option S.ClientKey)) :
    ∀ q : S.CQ, List (Option Γ.St) → S.M (S.CRo O q × List (Option Γ.St))
  | .hash q, s => (·, s) <$> Comp.ask q
  | .start pk π tag xs, s => chk pk π >>= fun
    | none => pure ((0, none), s ++ [none])
    | some ck => (fun r => ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd])) <$> Γ.blind ck tag xs
  | .finish i resp, s =>
    match s[i]? with
    | some (some st) => (·, s.set i none) <$> Γ.fin st resp
    | _ => pure (none, s)

noncomputable def Gen.run (Γ : S.Gen O) (G : S.H.Seed → Option S.P.MatA) {α}
    (env : Comp S.CQ (S.CRo O) α) : PMF α :=
  ((env.sim (Γ.oracle (S.checkKeyG G)) []).run S.rom S.noLogs).map fun o => o.1.1

/-- Outputs, each of which may be undefined. -/
abbrev Outs (S : Suite) := Fin S.P.nMain → Option S.H.Out

/-- The value of the key's function with deviation `δ`, if it is defined. -/
noncomputable def devOut (Good : S.P.PkWit → Prop) (ck : S.ClientKey) (t : S.H.Tag) (x : S.H.Input)
    (δ : S.P.F) : S.M (Option S.H.Out) := do
  let some h := S.H.toH (← hash (.ht ck.kid t)) | pure none
  let v := S.H.toX (← hash (.h1 ck.kid t x))
  let z := S.P.tagKey (S.keyOf Good ck.K) h + v
  if v = 0 ∨ z = 0 then pure none else some <$> hash (.h2 ck.kid t x (δ * S.P.chi z))

theorem quiet_dummyBlind (ck t) : (S.dummyBlind ck t).Cost wKey 0 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  exacts [quiet_cl _, .pure _ _]

theorem quiet_simAccept (kid t ct z r) : (S.simAccept kid t ct z r).Cost wKey 0 := by
  unfold simAccept
  split_ifs
  exacts [.pure _ _, .pure _ _,
    .bind0 (.coin _ 0) fun _ => .bind0 (quiet_hash _ rfl) fun _ => .pure _ _]

theorem quiet_devOut (Good ck t x δ) : (devOut (S := S) Good ck t x δ).Cost wKey 0 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  dsimp only
  split
  · refine .bind0 (quiet_hash _ rfl) fun r => ?_
    split_ifs
    exacts [.pure _ _, (quiet_hash _ rfl).map _]
  · exact .pure _ _

/-- All-dummy requests, the simulated verdict, and the key's function with the deviation. -/
noncomputable def dummyGen (Good : S.P.PkWit → Prop) : S.Gen S.Outs where
  St := S.ClientKey × S.H.Tag × S.Inputs × S.P.Ct × (S.P.Slot → S.P.F)
  blind ck t xs := Prod.map id (Option.map fun o => (o.1, ck, t, xs, o.1.ct, o.2)) <$>
    S.dummyBlind ck t
  fin st r := S.simAccept st.1.kid st.2.1 st.2.2.2.1 st.2.2.2.2 r >>= fun ok =>
    if ok then some <$> forFin fun i =>
      devOut Good st.1 st.2.1 (st.2.2.1 i) (S.delta st.2.2.2.2 r i)
    else pure none
  quietB _ _ _ := (quiet_dummyBlind ..).map _
  quietF _ _ := .bind0 (quiet_simAccept ..) fun _ => by
    split_ifs
    exacts [Comp.Cost.map ((cost_forFin (m := 0) fun i => quiet_devOut ..).mono (by simp)) _,
      .pure _ _]

/-- An environment that expects outputs in `Outs`, run against clients whose outputs all exist. -/
def upC : ∀ q : S.CQ, Comp S.CQ S.CR (S.CRo S.Outs q)
  | .hash q => Comp.ask (Q := S.CQ) (R := S.CR) (.hash q)
  | .start pk π t xs => Comp.ask (Q := S.CQ) (R := S.CR) (.start pk π t xs)
  | .finish i r => Option.map (fun y j => some (y j)) <$>
      Comp.ask (Q := S.CQ) (R := S.CR) (.finish i r)

end Sylvanite.Suite
