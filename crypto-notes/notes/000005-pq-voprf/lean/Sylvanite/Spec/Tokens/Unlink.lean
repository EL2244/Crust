import Sylvanite.Spec.Final.Client
import Sylvanite.Spec.Tokens.Code
import Sylvanite.Spec.Tokens.Text
import Sylvanite.Spec.Tokens.Sha256
import Sylvanite.Gen.Tokens.Machine
/-!
Unlinkability of tokens (RFC 9576, sections 3.3 and 3.5), played by the Rust client of code/tokens/src/machine.rs.
The adversary is the issuer, the attester, all origins, all mirrors and the network together. It also chooses each
client's configuration and clock, the order of all steps, and the contents of every stored record but the wallet.
It answers the MAC calls too. The game is about the bytes that clients send. Timing is not modelled; refusals and the
anonymity set are the subject of the games on desk.rs (Spec/Tokens/Desk.lean).
A wallet serves one token type and is neither read, written nor rolled back by the adversary.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final Final.Model machine Impl Impl.Tok

/-- A client object: its configuration, memory and position, the action under way, the number of the wallet that it
shares with other objects, the key held for Blind and the sessions not yet finalized. -/
structure Obj where
  cfg : accept.Config
  (mem fresh : Memory)
  pos : At
  todo : Option Action
  wallet : ℕ
  key : Option ℕ
  opened : List ℕ

structure World where
  objs : List Obj := []
  wallets : ℕ → Bytes := fun _ => []
  /-- The Authorization values that clients have produced; `none` once shown. -/
  headers : List (Option Bytes) := []
  /-- The token keys that clients have validated or loaded. -/
  refs : List Bytes := []
  /-- Calls of `load` and `start` so far. -/
  (loads starts : ℕ := 0)
  /-- The token keys validated with their proof, and the failed calls of Finalize. -/
  checked : List Bytes := []
  rejected : ℕ := 0
  /-- Raised when `Scheme.clients` refuses a call that the code would run: loading a key that no client has
  validated, or Finalize past the limit. Spec/Tokens/Gate.lean and Whole.lean remove both refusals. -/
  gated : Bool := false

inductive UQ
  | new (cfg : accept.Config) (wallet : ℕ)
  /-- Starts an operation and gives up any other. -/
  | start (n : ℕ) (op : U8) (field origin : Str) (now : U64)
  /-- Performs the action under way. `ev` is its result if the adversary performs it. A wallet access fails if
  `fault` is given, after taking effect if that is `true`; so does the generator. -/
  | step (n : ℕ) (ev : Event) (fault : Option Bool)
  /-- Shows value `j`, so that the adversary knows who redeems. -/
  | reveal (j : ℕ)
  /-- The challenge: shows values `j` and `j'` in a hidden order. -/
  | pair (j j' : ℕ)

/-- An action without its secrets: wallet contents, inputs and the Authorization value. -/
def redact : Action → Action
  | .Swap r old new => if r = 2#u8 then .Swap r (.new _) (.new _) else .Swap r old new
  | .Blind _ tag => .Blind (.new _) tag
  | .Header _ => .Header (.new _)
  | a => a

/-- The leakage of the OPRF calls and the next action; `none` is a refused query or a panic. -/
abbrev UQ.Ans (Leak : Type) : UQ → Type
  | .new .. => Bool
  | .start .. => Option Action
  | .step .. => List Leak × Option Action
  | .reveal _ => Option Bytes
  | .pair .. => Option (Bytes × Bytes)

/-- Records the result of `start` or `step`. At the end of an operation the open sessions are dropped. -/
def World.enter (w : World) (n : ℕ) (o : Obj) (r : Result ((At × Action) × Memory)) : Option Action × World :=
  match val r with
  | none => 
    let o := { o with pos := .Idle, todo := none, key := none, opened := [], mem := o.fresh }
    (none, { w with objs := w.objs.set n o })
  | some ((pos, a), mem) =>
    let done := match a with | .Header _ | .Count _ | .Fail _ => true | _ => false
    (some (redact a), { w with
      objs := w.objs.set n { o with mem, pos, todo := if done then none else some a
                                    opened := if done then [] else o.opened }
      headers := w.headers ++ match a with | .Header h => [some (bytesV h.val)] | _ => [] })

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

def failed : Event := .Failed (.Oprf 0#u8)
def ofBytes (b : Option Bytes) : Event := ((b.bind toVec).map .Bytes).getD failed

/-- What code/tokens/src/engine.rs and the store do for an action. The short form of a validated
key is public, so the adversary supplies it. -/
noncomputable def perform (lim : ℕ∞) (w : World) (o : Obj) (ev : Event) (fault : Option Bool) :
    Action → Scheme.Env M Leak (List Leak × Event × World × Obj)
  | .Read r => pure <| if r ≠ 2#u8 then ([], ev, w, o) else
      ([], if fault.isSome then .Failed .Store else ofBytes (w.wallets o.wallet), w, o)
  | .Swap r old new => pure <| if r ≠ 2#u8 then ([], ev, w, o) else
      let hit := decide (w.wallets o.wallet = bytesV old.val)
      ([], if fault.isSome then .Failed .Store else .Flag hit,
        if hit && fault != some false then
          { w with wallets := Function.update w.wallets o.wallet (bytesV new.val) } else w, o)
  | .Random n => if fault.isSome then pure ([], failed, w, o) else
      (fun x => ([], ofBytes (List.ofFn x), w, o)) <$> Comp.coin (PMF.uniformOfFintype (Fin n.val → Byte))
  | .Validate ref pk => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.load (.full (bytesV pk.val) (bytesV ref.val)))
      let w := { w with loads := w.loads + 1 }
      pure <| if r.isNone then (l, failed, w, o) else (l, ev, { w with refs := bytesV ref.val :: w.refs, checked := bytesV ref.val :: w.checked },
        { o with key := some (w.loads - 1) })
  | .Load ref sh => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.load (.short (bytesV sh.val) (bytesV ref.val)))
      let w := { w with loads := w.loads + 1, gated := w.gated || bytesV ref.val ∉ w.checked }
      pure <| if r.isNone then (l, failed, w, o) else
        (l, .Flag true, { w with refs := bytesV ref.val :: w.refs }, { o with key := some (w.loads - 1) })
  | .Blind xs tag => if fault.isSome then pure ([], failed, w, o) else match o.key with
    | none => pure ([], failed, w, o)
    | some k => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.start k (bytesV tag.val) (xs.val.map (bytesV ·.val)))
      pure (l, ofBytes r, { w with starts := w.starts + 1 }, { o with opened := o.opened ++ [w.starts] })
  | .Finalize resp => match o.opened with
    | [] => pure ([], failed, w, o)
    | j :: rest => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.finish j (bytesV resp.val))
      pure (l, ((r.bind toOutputs).map .Outputs).getD failed,
        { w with rejected := w.rejected + if r.isSome then 0 else 1, gated := w.gated || lim ≤ w.rejected },
        { o with opened := rest })
  | _ => pure ([], ev, w, o)

/-- The anonymity condition: the two credentials have the same type, challenge digest, key id and extensions, and
clients have used only one token key with that id. -/
def Alike (refs : List Bytes) (h h' : Bytes) : Prop :=
  ∃ t t' ext, h = headerOf t ext ∧ h' = headerOf t' ext ∧ t.WF ∧ t'.WF ∧ t.kind = t'.kind ∧ t.digest = t'.digest ∧
    t.keyId = t'.keyId ∧ ∀ r ∈ refs, ∀ r' ∈ refs, sha256 r = t.keyId → sha256 r' = t.keyId → r = r'

open Classical in
/-- The challenger with bit `b`, for clients of the type `k`. -/
noncomputable def tokenClients (k : Kind) (lim : ℕ∞) (b : Bool) : ∀ q : UQ, World → Scheme.Env M Leak (q.Ans Leak × World)
  | .new cfg wallet, w => pure <|
    match val (accept.config_ok cfg), val memory with
    | some true, some m => if kindV cfg.kind = k then
        (true, { w with objs := w.objs ++ [⟨cfg, m, m, .Idle, none, wallet, none, []⟩] }) else (false, w)
    | _, _ => (false, w)
  | .start n op field origin now, w => pure <|
    match w.objs[n]? with
    | some o => w.enter n { o with opened := [] } (start o.cfg o.mem op field origin now)
    | none => (none, w)
  | .step n ev fault, w =>
    match w.objs[n]? with
    | some o => match o.todo with
      | some a => (fun (l, ev, w, o) => let r := w.enter n o (step o.cfg o.mem o.pos ev); ((l, r.1), r.2)) <$>
          perform lim w o ev fault a
      | none => pure (([], none), w)
    | none => pure (([], none), w)
  | .reveal j, w => pure (w.headers[j]?.join, { w with headers := w.headers.set j none })
  | .pair j j', w => pure <|
    match w.headers[j]?.join, w.headers[j']?.join with
    | some h, some h' => if j ≠ j' ∧ Alike w.refs h h' then
        (some (if b then (h', h) else (h, h')), { w with headers := (w.headers.set j none).set j' none })
      else (none, w)
    | _, _ => (none, w)

/-- What unlinkability needs of the OPRF under the hash function `H`, besides its security. -/
structure Lawful (k : Kind) (H : ∀ q, R q) : Prop where
  fn : ∀ pk r t x, ∃ y, (S.fn pk r t x).eval H = PMF.pure y
  validate : ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r
  stored : ∀ sh r l ck, (l, some ck) ∈ ((S.stored sh r).eval H).support → S.cref ck = r
  finalize : ∀ st resp l ys st', ((l, some ys), st') ∈ ((S.finalize st resp).eval H).support →
    ys.length = k.outputs ∧ ∀ y ∈ ys, y.length = num(digestBytes)

/-- Clients stop calling Finalize after `lim` errors in all. -/
noncomputable def unlinkAdv (k : Kind) (lim : ℕ∞) (A : M.Adv UQ (UQ.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (S.withClients lim (Prod.fst <$> wrap (tokenClients k lim false) A {}))
    (S.withClients lim (Prod.fst <$> wrap (tokenClients k lim true) A {}))

end Sylvanite.Tok
