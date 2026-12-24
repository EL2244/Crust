import Sylvanite.Proof.Math.Protocol.Client.GameTools
/-! The hybrid between real and ideal clients: requests are simulated, selectors are drawn at the
start of a session, and the client-proof table is private state. -/
open PMF ENNReal
namespace Sylvanite.Client
open Sylvanite.Comp hiding pure bind
open Privacy Suite
variable {S : Suite}

abbrev Sel (S : Suite) := Fin S.P.nChk → Option (Fin S.P.nMain)
abbrev MidState (S : Suite) := List (Option (S.SimState × Sel S)) × S.cl.L

/-- `simAccept` with the selector given. -/
noncomputable def acceptWith (st : S.SimState) (sel : Sel S) (resp : S.Response) : S.M Bool :=
  if ∃ i, resp.y i ^ S.P.l ≠ 1 then pure false else
  if S.P.nChk = 0 then pure (resp.hc = none) else do
  let hc ← hash (.hc st.ck.kid st.tag st.ct resp.y
    (S.P.fold fun j => S.P.chi (st.z (S.P.chk j)) * ((sel j).map (S.delta st.z resp)).getD 1))
  pure (resp.hc = some hc)

/-- The outputs of an accepted simulated session. -/
noncomputable def outputs (Good : S.P.PkWit → Prop) (st : S.SimState) (resp : S.Response) :
    S.M S.Outputs :=
  forFin fun i => do
    let x := S.H.toX (← hash (.h1 st.ck.kid st.tag (st.inputs i)))
    hash (.h2 st.ck.kid st.tag (st.inputs i)
      (S.delta st.z resp i * S.P.chi (S.P.tagKey (S.keyOf Good st.ck.K) st.h + x)))

noncomputable def finishWith (Good : S.P.PkWit → Prop) (st : S.SimState) (sel : Sel S)
    (resp : S.Response) : S.M (Option S.Outputs) := do
  if ← acceptWith st sel resp then some <$> outputs Good st resp else pure none

/-- The points of the inputs. -/
noncomputable def points (kid : S.H.Kid) (tag : S.H.Tag) (inputs : S.Inputs) :
    S.M (Fin S.P.nMain → S.P.F) :=
  forFin fun i => S.H.toX <$> hash (.h1 kid tag (inputs i))

/-- The simulated attempts of a session. -/
noncomputable def midBlind (X : S.cl.Sim) (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs)
    (h : Fin S.P.e → S.P.F) (s : MidState S) : S.M ((ℕ × Option S.Request) × MidState S) := do
  let o ← coin (retryP (S.simAttempt X ck tag h) S.P.blindTries s.2)
  let sel ← coin S.Dsel
  pure ((o.1.1, o.1.2.map Prod.fst),
    (s.1 ++ [o.1.2.map fun r => (⟨ck, tag, h, r.1.ct, r.2, inputs⟩, sel)], o.2))

/-- With `pre`, a session hashes its inputs when it starts, as a real client does. -/
noncomputable def midOracle (X : S.cl.Sim) (Good : S.P.PkWit → Prop)
    (G : S.H.Seed → Option S.P.MatA) (pre : Bool) :
    ∀ q : S.CQ, MidState S → S.M (S.CR q × MidState S)
  | .hash q, s => (fun o => (o.1, (s.1, o.2))) <$> inCl (ask q) s.2
  | .start pk π tag inputs, s => inCl (S.checkKeyG G pk π) s.2 >>= fun
    | (none, b) => pure ((0, none), (s.1 ++ [none], b))
    | (some ck, b) => S.H.toH <$> hash (.ht ck.kid tag) >>= fun
      | none => pure ((0, none), (s.1 ++ [none], b))
      | some h => (if pre then points ck.kid tag inputs else pure 0) >>= fun _ =>
        midBlind X ck tag inputs h (s.1, b)
  | .finish i resp, s =>
    match s.1[i]? with
    | some (some st) =>
      (fun o => (o.1, (s.1.set i none, o.2))) <$> inCl (finishWith Good st.1 st.2 resp) s.2
    | _ => pure (none, s)

noncomputable def midGame (X : S.cl.Sim) (Good : S.P.PkWit → Prop)
    (G : S.H.Seed → Option S.P.MatA) (pre : Bool) {α} (env : Comp S.CQ S.CR α) :
    S.M (α × MidState S) :=
  env.sim (midOracle X Good G pre) ([], [])

/-- At some time the key-proof table held an accepted proof for a key without a witness. -/
def BadPk (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA) (L : S.pk.L) : Prop :=
  ∃ L', L' <:+ L ∧ ∃ pk π, Log.evalLog L' (S.pk.verify pk ((G pk.seed).getD 0) π) = some true ∧
    ¬ ∃ w, S.RelPk Good pk ((G pk.seed).getD 0) w

/-- The key that `pk` defines when seeds expand through `G`. -/
noncomputable def keyG (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)
    (pk : PubKey S.H) : S.P.Blk → S.P.F :=
  S.keyOf Good ⟨pk.mat, (G pk.seed).getD 0⟩

end Sylvanite.Client
