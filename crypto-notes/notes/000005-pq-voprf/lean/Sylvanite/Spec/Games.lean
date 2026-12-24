import Sylvanite.Spec.Protocol
/-!
Security games, hardness assumptions as advantage terms, and the properties of the proof systems
and samplers that the security theorems use.
-/
open Matrix ENNReal
namespace Sylvanite
open Privacy (piPMF)

/-- Two independent oracles side by side. -/
noncomputable def sumH {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}
    (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, σ' → PMF (R' q × σ')) :
    ∀ q : Q ⊕ Q', σ × σ' → PMF (SumR R R' q × (σ × σ'))
  | .inl q, s => (h q s.1).map fun o => (o.1, (o.2, s.2))
  | .inr q, s => (h' q s.2).map fun o => (o.1, (s.1, o.2))

noncomputable instance {q N : ℕ} [NeZero q] [NeZero N] : Fintype (Neg (ZMod q) N) :=
  Fintype.ofEquiv _ Neg.coeff.toEquiv.symm

/-! ### Proof systems -/
namespace ProofSys
variable {St Ctx Wit : Type} (P : ProofSys St Ctx Wit)

abbrev L := Log P.Q P.R
noncomputable abbrev ro := Sylvanite.ro (unif P.R)

/-- The prover asks at most `cp` queries; the verifier at most `cv`, and tosses no coins. -/
structure Costs (cp cv : ℕ) : Prop where
  prove : ∀ st ctx w m, (P.prove st ctx w m).QBound cp
  verify : ∀ st ctx π, (P.verify st ctx π).QBound cv
  det : ∀ st ctx π, (P.verify st ctx π).Det

/-- Whatever the hash function, a proof that the prover outputs is accepted. -/
def Complete (Hon : St → Ctx → Wit → Prop) : Prop :=
  ∀ (H : ∀ q, P.R q) st ctx w m π, Hon st ctx w →
    some π ∈ ((P.prove st ctx w m).eval H).support → (P.verify st ctx π).eval H = PMF.pure true

/-- Straight-line extraction. Except with probability `ε T` after `T` queries, at no time does the
table hold an accepted proof from which `ext` fails to read a witness. -/
def Extracts (Rel : St → Ctx → Wit → Prop) (ext : P.L → St → Ctx → P.Proof → Wit)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (ctx : St → Ctx) (α : Type) (c : Comp P.Q P.R α) (T : ℕ), c.QBound T →
    Pr (c.run P.ro []) (fun o => ∃ L, L <:+ o.2 ∧ ∃ st π,
      Log.evalLog L (P.verify st (ctx st) π) = some true ∧
      ¬ Rel st (ctx st) (ext L st (ctx st) π)) ≤ ε T

/-- A simulator that needs only the projection challenge and the masked projection `z`. -/
structure Sim where
  (Chal Z : Type)
  Dchal : PMF Chal
  proj : St → Ctx → Wit → P.Mask → Chal → Z
  sim : St → Ctx → Chal → Z → P.L → PMF (Option P.Proof × P.L)

variable {P} in
/-- Zero knowledge given `z`, from any table of at most `T` entries and against any continuation
of at most `T` queries. The simulator adds at most `cp` entries. -/
structure Sim.ZK (X : P.Sim) (Hon : St → Ctx → Wit → Prop) (cp : ℕ) (δ : ℕ → ℝ≥0∞) : Prop where
  len : ∀ st ctx ρ z L, ∀ o ∈ (X.sim st ctx ρ z L).support, o.2.length ≤ L.length + cp
  close : ∀ st ctx w m, Hon st ctx w → ∀ (T : ℕ) (L : P.L), L.length ≤ T →
    ∀ D : Option P.Proof → Comp P.Q P.R Bool, (∀ π, (D π).QBound T) →
    Close (δ T) (((P.prove st ctx w m >>= D).run P.ro L).map Prod.fst)
      (X.Dchal.bind fun ρ => (X.sim st ctx ρ (X.proj st ctx w m ρ) L).bind fun o =>
        ((D o.1).run P.ro o.2).map Prod.fst)

end ProofSys

/-! ### Assumptions, the random-oracle model and the relations of the proofs -/

/-- Module-LWE with one secret: the advantage of `B` in telling `(A, A s + e)` from uniform. -/
noncomputable def mlweAdv (P : Params) (η : PMF P.Rz) (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Matrix ι (Fin P.n) P.Rq → (ι → P.Rq) → PMF Bool) : ℝ≥0∞ :=
  adv
    ((PMF.uniformOfFintype _).bind fun A => (piPMF fun _ => η).bind fun s =>
      (piPMF fun _ => η).bind fun e => B A (A *ᵥ (P.red ∘ s) + P.red ∘ e))
    ((PMF.uniformOfFintype _).bind fun A => (PMF.uniformOfFintype _).bind fun b => B A b)

/-- The `l`-th roots of unity in `F_p`. -/
abbrev Params.Mu (P : Params) := {y : P.F // y ^ P.l = 1}
instance (P : Params) : Nonempty P.Mu := ⟨⟨1, one_pow _⟩⟩

/-- The power-residue PRF: the advantage of `B` in telling `a ↦ χ(k + a)` from a random function
into the `l`-th roots of unity. -/
noncomputable def prfAdv (P : Params) (B : Comp P.F (fun _ => P.F) Bool) : ℝ≥0∞ :=
  adv
    ((PMF.uniformOfFintype P.F).bind fun k => B.eval fun a => P.chi (k + a))
    ((PMF.uniformOfFintype (P.F → P.Mu)).bind fun f => B.eval fun a => (f a : P.F))

/-- Bounds on how well raw hash outputs can be predicted once read as field elements. -/
structure Hashes.Spread {P : Params} (H : Hashes P) (ε₁ εT : ℝ≥0∞) : Prop where
  x : ∀ a, Pr (PMF.uniformOfFintype H.R1) (fun r => H.toX r = a) ≤ ε₁
  h : ∀ (k : Fin P.e → P.F) a, k ≠ 0 →
    Pr (PMF.uniformOfFintype H.RT) (fun r => ∃ h, H.toH r = some h ∧ h ⬝ᵥ k = a) ≤ εT
  /-- Without key blocks for tags there is one tag. -/
  untagged : P.e = 0 → Subsingleton H.Tag

namespace Suite
variable (S : Suite)
open Params

/-- The tables of the three random oracles. -/
abbrev Logs := Log S.HQ S.HR × S.cl.L × S.pk.L
/-- The random-oracle model. -/
noncomputable def rom : ∀ q : S.Q, S.Logs → PMF (S.R q × S.Logs) :=
  sumH (ro (unif S.HR)) (sumH S.cl.ro S.pk.ro)
abbrev noLogs : S.Logs := ([], [], [])

/-- The client's relation. -/
def RelCl (st : ClSt S.H) (K : S.P.FullKey) (w : S.P.ClWit) : Prop := w.Short K st.h st.ct
/-- The key's relation. `Good` is the size condition, (K1) or stronger. -/
def RelPk (Good : S.P.PkWit → Prop) (pk : PubKey S.H) (A : S.P.MatA) (w : S.P.PkWit) : Prop :=
  w.Encrypts ⟨pk.mat, A⟩ ∧ Good w
/-- The witnesses that KeyGen proves. -/
def HonPk (pk : PubKey S.H) (A : S.P.MatA) (w : S.P.PkWit) : Prop :=
  w.Encrypts ⟨pk.mat, A⟩ ∧ S.cert w

/-! ### One-more unforgeability, per tag -/

inductive OQ
  | hash (q : S.Q)
  | eval (tag : S.H.Tag) (req : S.Request)
  | check (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out)

abbrev OR : S.OQ → Type
  | .hash q => S.R q
  | .eval .. => Option S.Response
  | .check .. => Bool

variable {S} in
def OQ.wH : S.OQ → ℕ | .hash _ => 1 | _ => 0
variable {S} in
def OQ.wE : S.OQ → ℕ | .eval .. => 1 | _ => 0
variable {S} in
def OQ.wV : S.OQ → ℕ | .check .. => 1 | _ => 0

abbrev Forgery := S.H.Tag × List (S.H.Input × S.H.Out)
abbrev OmuAdv := PubKey S.H → S.pk.Proof → Comp S.OQ S.OR S.Forgery

/-- At most `qH` hash queries, `qE` blind evaluations and `qV` verification queries. -/
def OmuAdv.Bounded {S : Suite} (A : S.OmuAdv) (qH qE qV : ℕ) : Prop :=
  ∀ pk π, (A pk π).Cost OQ.wH qH ∧ (A pk π).Cost OQ.wE qE ∧ (A pk π).Cost OQ.wV qV

/-- The honest server. The state counts the answered requests of each tag. -/
noncomputable def omuOracle (sk : S.ServerKey) :
    ∀ q : S.OQ, (S.H.Tag → ℕ) → S.M (S.OR q × (S.H.Tag → ℕ))
  | .hash q, n => (·, n) <$> Comp.ask q
  | .eval tag req, n => do
    let r ← S.evaluate sk tag req
    pure (r, if r.isSome then Function.update n tag (n tag + 1) else n)
  | .check tag input out, n => do
    let o ← S.direct sk tag input
    pure (decide (o = some out), n)

/-- One more distinct input than the answered requests of that tag allow. -/
def OneMore (n : S.H.Tag → ℕ) (fg : S.Forgery) : Prop :=
  fg.2.length = n fg.1 * S.P.nMain + 1 ∧ (fg.2.map Prod.fst).Nodup

/-- All the programs in the list return `true`. -/
def allC {Q R} : List (Comp Q R Bool) → Comp Q R Bool
  | [] => pure true
  | c :: cs => do let b ← c; let r ← allC cs; pure (b && r)

open Classical in
noncomputable def omuPlay (A : S.OmuAdv) (sk : S.ServerKey) : S.M Bool := do
  let (fg, n) ← (A sk.pk sk.π).sim (S.omuOracle sk) fun _ => 0
  if S.OneMore n fg then
    allC (fg.2.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1)
  else pure false

/-- The probability that `A` forges. -/
noncomputable def omuAdv (A : S.OmuAdv) : ℝ≥0∞ :=
  Pr ((S.keyGen >>= fun sk => sk.elim (pure false) (S.omuPlay A)).run S.rom S.noLogs)
    fun o => o.1 = true

/-- What `π_pk` reveals through `z`: an event among certified keys that has probability `p` when `z` is a sample of `Z`
has probability at most `φ p` with the real `z`. -/
def PkHides (X : S.pk.Sim) (Z : PMF X.Z) (φ : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (K : PMF (PubKey S.H × S.P.MatA × S.P.KeyCoins))
    (f : PubKey S.H × S.P.MatA × S.P.KeyCoins → X.Chal → X.Z → ℝ≥0∞),
    (∀ k ρ z, f k ρ z ≤ 1) → (∀ k ρ z, f k ρ z ≠ 0 → S.HonPk k.1 k.2.1 k.2.2.wit) →
    (Ex K fun k => Ex S.DpkMask fun m => Ex X.Dchal fun ρ =>
        f k ρ (X.proj k.1 k.2.1 k.2.2.wit m ρ))
      ≤ φ (Ex K fun k => Ex X.Dchal fun ρ => Ex Z fun z => f k ρ z)

/-- A raw output that expands to `A` is at most as likely as a uniform draw of `A` followed by that output from `c A`.
So a reduction can embed a uniform matrix in the hash. -/
def ExpandsUniformly (c : S.P.MatA → PMF S.H.RA) : Prop :=
  ∀ r A, S.H.toA r = some A →
    PMF.uniformOfFintype S.H.RA r ≤ PMF.uniformOfFintype S.P.MatA A * c A r

/-! ### Clients against a malicious server -/

/-- What an attempt shows the server: ciphertext, challenge, projection and decrypted slots. -/
abbrev View (X : S.cl.Sim) := S.P.Ct × X.Chal × X.Z × (S.P.Slot → S.P.F)

noncomputable def view (X : S.cl.Sim) (ck : S.ClientKey) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F)
    (xs : S.P.Slot → Option S.P.F) (z : S.Enc → S.P.Slot → S.P.F) : PMF (Option (S.View X)) :=
  (S.encCoins h xs).bind fun
    | none => PMF.pure none
    | some c => X.Dchal.map fun ρ =>
      some (c.ct ck.K, ρ, X.proj ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask ρ, z c)

/-- The view of an attempt with every slot a dummy. It involves no input and no key witness. -/
noncomputable def dummyView (X : S.cl.Sim) (ck : S.ClientKey) (tag : S.H.Tag)
    (h : Fin S.P.e → S.P.F) : PMF (Option (S.View X)) :=
  S.view X ck tag h (fun _ => none) fun c => S.P.slots c.w

/-- Privacy of one attempt: under a key with a `Good` witness and a tag with a short lift, the view hides the points `x`
for which neither `x` nor its sum with the tag's key is zero. -/
def ViewHides (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ (ck : S.ClientKey) tag h (w : S.P.PkWit) xs, w.Encrypts ck.K → Good w →
    (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) →
    (∀ j x, xs j = some x → x ≠ 0 ∧ S.P.tagKey w.key h + x ≠ 0) →
    Close ε (S.view X ck tag h xs fun c => S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ)
      (S.dummyView X ck tag h)

/-- For a tag with a short lift, the client's own norm test fails with probability at most `ε`. -/
def ShortWhp (ε : ℝ≥0∞) : Prop :=
  ∀ (K : S.P.FullKey) h xs, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) →
    Pr (S.encCoins h xs) (fun o => ∃ c, o = some c ∧ ¬ c.wit.Short K h (c.ct K)) ≤ ε

/-- A wrong reply matches the client's check values with probability at most `ε`. -/
def SelSound (ε : ℝ≥0∞) : Prop :=
  ∀ δ : Fin S.P.nMain → S.P.F, (∀ i, δ i ^ S.P.l = 1) → δ ≠ 1 → ∀ v,
    Pr S.Dsel (fun sel => S.P.fold (fun j => ((sel j).map δ).getD 1) = v) ≤ ε

abbrev Inputs := Fin S.P.nMain → S.H.Input
abbrev Outputs := Fin S.P.nMain → S.H.Out

/-- `retry` that also returns the number of attempts made. -/
def retryN {Q R α} (c : Comp Q R (Option α)) : ℕ → Comp Q R (ℕ × Option α)
  | 0 => pure (0, none)
  | n + 1 => c >>= fun
    | some a => pure (1, some a)
    | none => (fun r => (r.1 + 1, r.2)) <$> retryN c n

/-- `blind` that also returns the number of attempts made, which timing reveals. -/
noncomputable def blindN (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs) :
    S.M (ℕ × Option (S.Request × S.ClientState)) := do
  let some h := S.H.toH (← hash (.ht ck.kid tag)) | pure (0, none)
  let x ← forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))
  if ∃ i, x i = 0 then pure (0, none) else
  liftCl (retryN (S.blindAttempt ck tag inputs h x) S.P.blindTries)

/-- An environment starts client sessions on keys, tags and inputs of its choice, and finishes
each of them once with a reply of its choice. It sees how many attempts Blind made. -/
inductive CQ
  | hash (q : S.Q)
  | start (pk : PubKey S.H) (π : S.pk.Proof) (tag : S.H.Tag) (inputs : S.Inputs)
  | finish (i : ℕ) (resp : S.Response)

abbrev CR : S.CQ → Type
  | .hash q => S.R q
  | .start .. => ℕ × Option S.Request
  | .finish .. => Option S.Outputs

variable {S} in
def CQ.wH : S.CQ → ℕ | .hash _ => 1 | _ => 0
variable {S} in
def CQ.wS : S.CQ → ℕ | .start .. => 1 | _ => 0
variable {S} in
def CQ.wF : S.CQ → ℕ | .finish .. => 1 | _ => 0

/-- Key validation when seeds expand through the fixed function `G`. -/
noncomputable def checkKeyG (G : S.H.Seed → Option S.P.MatA) (pk : PubKey S.H) (π : S.pk.Proof) :
    S.M (Option S.ClientKey) :=
  (G pk.seed).elim (pure none) fun A => S.checkKeyWith A pk π

/-- Real clients. Session `i` is the `i`-th one started; `none` marks a failed or finished one. -/
noncomputable def clientOracle (G : S.H.Seed → Option S.P.MatA) :
    ∀ q : S.CQ, List (Option S.ClientState) → S.M (S.CR q × List (Option S.ClientState))
  | .hash q, s => (·, s) <$> Comp.ask q
  | .start pk π tag inputs, s => do
    let some ck ← S.checkKeyG G pk π | pure ((0, none), s ++ [none])
    let r ← S.blindN ck tag inputs
    pure ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd])
  | .finish i resp, s =>
    match s[i]? with
    | some (some st) => (·, s.set i none) <$> S.finalize st resp
    | _ => pure (none, s)

noncomputable def realClients (G : S.H.Seed → Option S.P.MatA) {α} (env : Comp S.CQ S.CR α) :
    PMF α :=
  ((env.sim (S.clientOracle G) []).run S.rom S.noLogs).map fun o => o.1.1

open Classical in
/-- The PRF key that a public key defines. -/
noncomputable def keyOf (Good : S.P.PkWit → Prop) (K : S.P.FullKey) : S.P.Blk → S.P.F :=
  if h : ∃ w : S.P.PkWit, w.Encrypts K ∧ Good w then h.choose.key else 0

/-- A simulated session. `inputs` is used only to compute the output after acceptance. -/
structure SimState where
  ck : S.ClientKey
  tag : S.H.Tag
  h : Fin S.P.e → S.P.F
  ct : S.P.Ct
  z : S.P.Slot → S.P.F
  inputs : S.Inputs

/-- A simulated attempt: a dummy view with a simulated proof. -/
noncomputable def simAttempt (X : S.cl.Sim) (ck : S.ClientKey) (tag : S.H.Tag)
    (h : Fin S.P.e → S.P.F) (L : S.cl.L) :
    PMF (Option (S.Request × (S.P.Slot → S.P.F)) × S.cl.L) :=
  (S.dummyView X ck tag h).bind fun
    | none => PMF.pure (none, L)
    | some v => (X.sim ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 L).map fun o =>
      (o.1.map fun π => (⟨v.1, π⟩, v.2.2.2), o.2)

/-- Repeats a stateful attempt at most `n` times, and counts the attempts. -/
noncomputable def retryP {σ α} (c : σ → PMF (Option α × σ)) :
    ℕ → σ → PMF ((ℕ × Option α) × σ)
  | 0, s => PMF.pure ((0, none), s)
  | n + 1, s => (c s).bind fun
    | (some a, s') => PMF.pure ((1, some a), s')
    | (none, s') => (retryP c n s').map fun r => ((r.1.1 + 1, r.1.2), r.2)

/-- The simulated request: it does not take the inputs. -/
noncomputable def simStart (X : S.cl.Sim) (G : S.H.Seed → Option S.P.MatA) (pk : PubKey S.H)
    (π : S.pk.Proof) (tag : S.H.Tag) (L : S.Logs) :
    PMF ((ℕ × Option (S.Request × (S.Inputs → S.SimState))) × S.Logs) :=
  ((S.checkKeyG G pk π).run S.rom L).bind fun
  | (none, L) => PMF.pure ((0, none), L)
  | (some ck, L) => ((S.H.toH <$> hash (.ht ck.kid tag)).run S.rom L).bind fun
    | (none, L) => PMF.pure ((0, none), L)
    | (some h, L) => (retryP (S.simAttempt X ck tag h) S.P.blindTries L.2.1).map fun o =>
      ((o.1.1, o.1.2.map fun r => (r.1, fun inputs => ⟨ck, tag, h, r.1.ct, r.2, inputs⟩)),
        (L.1, o.2, L.2.2))

/-- The ratio between the reply and the correct reply. -/
def delta (z : S.P.Slot → S.P.F) (resp : S.Response) (i : Fin S.P.nMain) : S.P.F :=
  resp.y i / S.P.chi (z (S.P.main i))

/-- The simulated verdict: it does not take the inputs either. -/
noncomputable def simAccept (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (z : S.P.Slot → S.P.F)
    (resp : S.Response) : S.M Bool :=
  if ∃ i, resp.y i ^ S.P.l ≠ 1 then pure false else
  if S.P.nChk = 0 then pure (resp.hc = none) else do
  let sel ← Comp.coin S.Dsel
  let hc ← hash (.hc kid tag ct resp.y
    (S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z resp)).getD 1))
  pure (resp.hc = some hc)

/-- Ideal clients. Requests and verdicts are simulated without the inputs. An accepted session
outputs the function that the public key defines; unless `exact`, its value is first multiplied by
the server's deviation `δ`. -/
noncomputable def idealOracle (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)
    (exact : Bool) : ∀ q : S.CQ, List (Option S.SimState) × S.Logs →
      PMF (S.CR q × (List (Option S.SimState) × S.Logs))
  | .hash q, (s, L) => (S.rom q L).map fun o => (o.1, (s, o.2))
  | .start pk π tag inputs, (s, L) => (S.simStart X G pk π tag L).map fun o =>
      ((o.1.1, o.1.2.map Prod.fst), (s ++ [o.1.2.map fun r => r.2 inputs], o.2))
  | .finish i resp, (s, L) =>
    match s[i]? with
    | some (some st) =>
      ((do
        if ← S.simAccept st.ck.kid st.tag st.ct st.z resp then
          some <$> forFin fun i => do
            let x := S.H.toX (← hash (.h1 st.ck.kid st.tag (st.inputs i)))
            let F := S.P.chi (S.P.tagKey (S.keyOf Good st.ck.K) st.h + x)
            hash (.h2 st.ck.kid st.tag (st.inputs i)
              (if exact then F else S.delta st.z resp i * F))
        else pure none : S.M (Option S.Outputs)).run S.rom L).map fun o =>
          (o.1, (s.set i none, o.2))
    | _ => PMF.pure (none, (s, L))

noncomputable def idealClients (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)
    (exact : Bool) {α} (env : Comp S.CQ S.CR α) : PMF α :=
  (env.run (S.idealOracle X Good G exact) ([], S.noLogs)).map Prod.fst

end Suite
end Sylvanite
