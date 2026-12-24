import Sylvanite.Spec.Games
/-!
The protocol with its coins derived from seeds and the key id hashed in two levels, as in SPEC 9,
still over typed hash queries.
-/
open ENNReal
namespace Sylvanite
open Params

/-- How one attempt reads its secrets from a tape. `KT` and `BT` hold all the streams of a KeyGen
and of a Blind attempt; `Sd` is the type of digests. -/
structure Seeding (S : Suite) where
  (Sd KT BT CCl CPk : Type)
  [f1 : Fintype Sd] [f2 : Fintype KT] [f3 : Fintype BT] [n1 : Nonempty Sd] [n2 : Nonempty KT]
  [n3 : Nonempty BT] [d1 : DecidableEq Sd]
  /-- The provers with their coins given. -/
  proveCl : ClSt S.H → S.P.FullKey → S.P.ClWit → S.cl.Mask → CCl →
    Comp S.cl.Q S.cl.R (Option S.cl.Proof)
  provePk : PubKey S.H → S.P.MatA → S.P.PkWit → S.pk.Mask → CPk →
    Comp S.pk.Q S.pk.R (Option S.pk.Proof)
  rho : KT → S.H.Seed
  keyCoins : KT → S.P.KeyCoins
  keyMask : KT → S.pk.Mask
  keyProver : KT → Option CPk
  sel : BT → Fin S.P.nChk → Option (Fin S.P.nMain)
  enc : (Fin S.P.e → S.P.F) → (S.P.Slot → Option S.P.F) → BT → Option S.Enc
  prover : BT → Option CCl
attribute [instance] Seeding.f1 Seeding.f2 Seeding.f3 Seeding.n1 Seeding.n2 Seeding.n3 Seeding.d1

namespace Seeding
open Suite
variable {S : Suite} (Z : Seeding S)

/-- On uniform tapes the secrets have the laws of the suite, within `ε`. -/
structure Faithful (Dcl : PMF Z.CCl) (Dpk : PMF Z.CPk) (ε : ℝ≥0∞) : Prop where
  cl : ∀ st K w m, S.cl.prove st K w m = Comp.coin Dcl >>= Z.proveCl st K w m
  pk : ∀ st A w m, S.pk.prove st A w m = Comp.coin Dpk >>= Z.provePk st A w m
  key : Close ε
    ((PMF.uniformOfFintype Z.KT).map fun t => (Z.rho t, Z.keyCoins t, Z.keyMask t, Z.keyProver t))
    ((PMF.uniformOfFintype S.H.Seed).bind fun s => S.keyCoins.bind fun c =>
      S.DpkMask.bind fun m => Dpk.map fun r => (s, c, m, some r))
  blind : ∀ h x, Close ε
    ((PMF.uniformOfFintype Z.BT).map fun t =>
      (Z.sel t, Z.enc h (S.slotX x (Z.sel t)) t, Z.prover t))
    (S.Dsel.bind fun sel => (S.encCoins h (S.slotX x sel)).bind fun c =>
      Dcl.map fun r => (sel, c, some r))

/-- The additional hash queries. -/
inductive XQ
  | kid0 (d d' : Z.Sd)
  | kid1 (pk : PubKey S.H)
  | kid2 (π : S.pk.Proof)
  | kseed (a : Fin S.P.keyTries) (seed : Z.Sd)
  | ktape (σ : Z.Sd)
  | hedge (rnd : Z.Sd) (kid : S.H.Kid) (tag : S.H.Tag) (inputs : S.Inputs)
  | bseed (a : Fin S.P.blindTries) (hedge : Z.Sd)
  | btape (σ : Z.Sd)

noncomputable instance : DecidableEq Z.XQ := Classical.decEq _

abbrev XR : Z.XQ → Type
  | .kid0 .. => S.H.Kid
  | .ktape _ => Z.KT
  | .btape _ => Z.BT
  | .kid1 _ => Z.Sd
  | .kid2 _ => Z.Sd
  | .kseed .. => Z.Sd
  | .hedge .. => Z.Sd
  | .bseed .. => Z.Sd

instance (q : Z.XQ) : Fintype (Z.XR q) := by cases q <;> infer_instance
instance (q : Z.XQ) : Nonempty (Z.XR q) := by cases q <;> infer_instance

abbrev Q := S.Q ⊕ Z.XQ
abbrev R : Z.Q → Type := SumR S.R Z.XR
instance (q : Z.Q) : Fintype (Z.R q) := by rcases q with q | q <;> infer_instance
instance (q : Z.Q) : Nonempty (Z.R q) := by rcases q with q | q <;> infer_instance
abbrev M := Comp Z.Q Z.R
abbrev Logs := S.Logs × Log Z.XQ Z.XR
noncomputable def rom : ∀ q : Z.Q, Z.Logs → PMF (Z.R q × Z.Logs) := sumH S.rom (ro (unif Z.XR))
abbrev noLogs : Z.Logs := (S.noLogs, [])

variable {Z} in
def extra (q : Z.XQ) : Z.M (Z.XR q) := Comp.ask (Q := Z.Q) (R := Z.R) (.inr q)

/-- The key id is the hash of the digests of the key and of its proof. -/
def base : ∀ q : S.Q, Z.M (S.R q)
  | .inl (.kid pk π) => do
    let d ← extra (.kid1 pk)
    let d' ← extra (.kid2 π)
    extra (.kid0 d d')
  | q => Comp.ask (Q := Z.Q) (R := Z.R) (.inl q)

def lift {α} (c : S.M α) : Z.M α := c.subst Z.base

/-- The first attempt that succeeds, one for each tape. -/
def firstSome {Q R} {T α : Type} (c : T → Comp Q R (Option α)) : List T → Comp Q R (Option α)
  | [] => pure none
  | t :: ts => c t >>= fun
    | some a => pure (some a)
    | none => firstSome c ts

/-- The same, with the number of attempts made. -/
def firstSomeN {Q R} {T α : Type} (c : T → Comp Q R (Option α)) :
    List T → Comp Q R (ℕ × Option α)
  | [] => pure (0, none)
  | t :: ts => c t >>= fun
    | some a => pure (1, some a)
    | none => (fun r => (r.1 + 1, r.2)) <$> firstSomeN c ts

open Classical in
noncomputable def keyAttempt (t : Z.KT) : S.M (Option S.ServerKey) := do
  let some A := S.H.toA (← hash (.expA (Z.rho t))) | pure none
  let c := Z.keyCoins t
  if ¬ (S.cert c.wit ∧ c.K2) then pure none else
  let pk : PubKey S.H := ⟨Z.rho t, c.pub A⟩
  let some r := Z.keyProver t | pure none
  let some π ← liftPk (Z.provePk pk A c.wit (Z.keyMask t) r) | pure none
  let kid ← hash (.kid pk π)
  pure (some ⟨pk, π, kid, A, c⟩)

def keyTapes (seed : Z.Sd) : Z.M (Fin S.P.keyTries → Z.KT) := do
  let σ ← forFin fun a => extra (.kseed a seed)
  forFin fun a => extra (.ktape (σ a))

/-- KeyGen of SPEC 9.1. It also returns the number of the attempt that succeeded. -/
noncomputable def keyGen (seed : Z.Sd) : Z.M (Option (Fin S.P.keyTries × S.ServerKey)) := do
  let ts ← Z.keyTapes seed
  Z.lift (firstSome (fun a => Option.map (a, ·) <$> Z.keyAttempt (ts a)) (List.finRange _))

open Classical in
noncomputable def blindAttempt (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs)
    (h : Fin S.P.e → S.P.F) (x : Fin S.P.nMain → S.P.F) (t : Z.BT) :
    Comp S.cl.Q S.cl.R (Option (S.Request × S.ClientState)) := do
  let sel := Z.sel t
  let some c := Z.enc h (S.slotX x sel) t | pure none
  let ct := c.ct ck.K
  let some r := Z.prover t | pure none
  let some π ← Z.proveCl ⟨ck.kid, tag, h, ct⟩ ck.K c.wit c.mask r | pure none
  if c.wit.Short ck.K h ct then
    pure (some (⟨ct, π⟩, ⟨ck.kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩))
  else pure none

/-- Blind on given tapes, with the number of attempts made. -/
noncomputable def blindOn (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs) (ts : List Z.BT) :
    S.M (ℕ × Option (S.Request × S.ClientState)) := do
  let some h := S.H.toH (← hash (.ht ck.kid tag)) | pure (0, none)
  let x ← forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))
  if ∃ i, x i = 0 then pure (0, none) else
  liftCl (firstSomeN (Z.blindAttempt ck tag inputs h x) ts)

def blindTapes (rnd : Z.Sd) (kid : S.H.Kid) (tag : S.H.Tag) (inputs : S.Inputs) :
    Z.M (Fin S.P.blindTries → Z.BT) := do
  let hedge ← extra (.hedge rnd kid tag inputs)
  let σ ← forFin fun a => extra (.bseed a hedge)
  forFin fun a => extra (.btape (σ a))

noncomputable def blindN (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs) (rnd : Z.Sd) :
    Z.M (ℕ × Option (S.Request × S.ClientState)) := do
  let ts ← Z.blindTapes rnd ck.kid tag inputs
  Z.lift (Z.blindOn ck tag inputs (List.ofFn ts))

/-- Blind of SPEC 9.4. -/
noncomputable def blind (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs) (rnd : Z.Sd) :
    Z.M (Option (S.Request × S.ClientState)) := Prod.snd <$> Z.blindN ck tag inputs rnd

/-! ### The games of Spec.Games for this protocol -/

abbrev OmuAdv := PubKey S.H → S.pk.Proof → Comp (S.OQ ⊕ Z.XQ) (SumR S.OR Z.XR) S.Forgery

noncomputable def omuOracle (sk : S.ServerKey) : ∀ q : S.OQ ⊕ Z.XQ, (S.H.Tag → ℕ) →
    Z.M (SumR S.OR Z.XR q × (S.H.Tag → ℕ))
  | .inl (.hash q), n => (·, n) <$> Comp.ask (Q := Z.Q) (R := Z.R) (.inl q)
  | .inl q, n => Z.lift (S.omuOracle sk q n)
  | .inr q, n => (·, n) <$> extra q

open Classical in
noncomputable def omuGame (A : Z.OmuAdv) : Z.M Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
  let some (_, sk) ← Z.keyGen seed | pure false
  let (fg, n) ← (A sk.pk sk.π).sim (Z.omuOracle sk) fun _ => 0
  if S.OneMore n fg then
    Z.lift (allC (fg.2.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1))
  else pure false

noncomputable def omuAdv (A : Z.OmuAdv) : ℝ≥0∞ :=
  Pr ((Z.omuGame A).run Z.rom Z.noLogs) fun o => o.1 = true

/-- Clients that expand `A` with the oracle and draw one fresh seed per session. -/
noncomputable def client : ∀ q : S.CQ, List (Option S.ClientState) →
    Z.M (S.CR q × List (Option S.ClientState))
  | .hash q, s => (·, s) <$> Comp.ask (Q := Z.Q) (R := Z.R) (.inl q)
  | .start pk π tag inputs, s => do
    let some ck ← Z.lift (S.checkKey pk π) | pure ((0, none), s ++ [none])
    let rnd ← Comp.coin (PMF.uniformOfFintype Z.Sd)
    let r ← Z.blindN ck tag inputs rnd
    pure ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd])
  | .finish i resp, s =>
    match s[i]? with
    | some (some st) => (·, s.set i none) <$> Z.lift (S.finalize st resp)
    | _ => pure (none, s)

noncomputable def clientOracle : ∀ q : S.CQ ⊕ Z.XQ, List (Option S.ClientState) →
    Z.M (SumR S.CR Z.XR q × List (Option S.ClientState))
  | .inl q, s => Z.client q s
  | .inr q, s => (·, s) <$> extra q

noncomputable def realClients {α} (env : Comp (S.CQ ⊕ Z.XQ) (SumR S.CR Z.XR) α) : PMF α :=
  ((env.sim Z.clientOracle []).run Z.rom Z.noLogs).map fun o => o.1.1

end Seeding
end Sylvanite
