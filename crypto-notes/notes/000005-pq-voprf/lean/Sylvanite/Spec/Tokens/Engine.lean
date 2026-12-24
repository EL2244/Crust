import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Tokens.Whole
import Sylvanite.Spec.Tokens.Forge
import Sylvanite.Spec.Tokens.Base64
import Sylvanite.Gen.Tokens.Engine
import Sylvanite.Gen.Tokens.Serve
/-!
The games' glue is the code of code/tokens/src/{engine,serve}.rs. `shipped` is the unlinkability game with client
objects that call the MAC and the OPRF through engine.rs; only storage, network and randomness come from outside.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Engine
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok

abbrev V := alloc.vec.Vec U8
abbrev bv (s : Str) : Bytes := bytesV s.val
abbrev Out (α : Type) := core.result.Result α sylvanite_core.error.ApiError

def okOf {α} : Out α → Option α | .Ok a => some a | .Err _ => none

/-- `n` uniform bytes. -/
noncomputable def draw (n : Usize) : PMF V :=
  (PMF.uniformOfFintype (Fin n.val → Byte)).map fun x => (toVec (List.ofFn x)).getD (.new _)

variable {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8)
  {Q : Type} {R : Q → Type} {Leak α : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- With hash function `H`, the calls of `I` on `code` return, and their results are those of `S`. -/
structure Runs (H : ∀ q, R q) where
  ck : K → S.CK → Prop
  st : K → St → S.St → Prop
  sk : Sk → S.SK → Prop
  ev : E → S.SK → Prop
  validate : ∀ pk ref, ∃ x, I.validate code pk ref = .ok x ∧
    ∀ o ∈ ((S.validate (bv pk) (bv ref)).eval H).support, Option.Rel ck (okOf x) o.2
  stored : ∀ sh ref, ∃ x, I.from_short code sh ref = .ok x ∧
    ∀ o ∈ ((S.stored (bv sh) (bv ref)).eval H).support, Option.Rel ck (okOf x) o.2
  blind : ∀ k c xs info, ck k c → ∃ n, I.blind_coins k = .ok n ∧ Coupled
    (fun (r : V) o => ∃ x, I.blind k xs info r.deref = .ok x ∧
      Option.Rel (fun a b => bytesV a.1.val = b.1 ∧ st k a.2 b.2) (okOf x) o.2)
    (draw n) ((S.blind c (bv info) (xs.val.map (bytesV ·.val))).eval H)
  finalize : ∀ k s t resp, st k s t → ∃ x s', I.finalize k s resp = .ok (x, s') ∧
    ∀ o ∈ ((S.finalize t (bv resp)).eval H).support, (okOf x).map (·.val.map (bytesV ·.val)) = o.1.2
  /-- The model has no faults. -/
  answer : ∀ s b req info, sk s b → ∃ x, I.blind_evaluate s req info = .ok x ∧ x ≠ .Err .Fault ∧
    ∀ o ∈ ((S.blindEval b (bv info) (bv req)).eval H).support, (okOf x).map (bytesV ·.val) = o.2
  verify : ∀ e b x info y, ev e b → ∃ v, I.verify e x info y = .ok v ∧
    ∀ o ∈ ((S.verify b (bv info) (bv x) (bv y)).eval H).support, o.2 = v

/-- On keys that it accepts, `I` shortens as the program `short` does. -/
def Shortens (short : Bytes → Comp Q R (Option Bytes)) (H : ∀ q, R q) : Prop :=
  ∀ pk ref k, I.validate code pk ref = .ok (.Ok k) →
    ∃ y, I.shorten code pk = .ok y ∧ (short (bv pk)).eval H = PMF.pure ((okOf y).map (bytesV ·.val))

variable [sylvanite_core.Hasher]

/-! ### Clients -/

/-- A client object, its state after a restart, the action under way and its wallet. -/
structure Object (K St : Type) where
  (now fresh : engine.Client K St)
  todo : Option Action
  wallet : ℕ

structure Site (K St : Type) where
  objs : List (Object K St) := []
  wallets : ℕ → Bytes := fun _ => []
  headers : List (Option Bytes) := []
  refs : List Bytes := []

/-- Records the next action. After a panic the object starts again. -/
def Site.enter (w : Site K St) (n : ℕ) (o : Object K St) (r : Result (Action × engine.Client K St)) :
    Option Action × Site K St :=
  match val r with
  | none => (none, { w with objs := w.objs.set n { o with now := o.fresh, todo := none } })
  | some (a, c) =>
    let done := match a with | .Header _ | .Count _ | .Fail _ => true | _ => false
    (some (redact a), { w with
      objs := w.objs.set n { o with now := c, todo := if done then none else some a }
      headers := w.headers ++ match a with | .Header h => [some (bytesV h.val)] | _ => [] })

/-- The caller's result for an action: the wallet is kept by the game, the rest by the adversary. -/
noncomputable def Site.outer (w : Site K St) (j : ℕ) (ev : Event) (fault : Option Bool) : Action → Event × Site K St
  | .Read r => (if r ≠ 2#u8 then ev else if fault.isSome then .Failed .Store else ofBytes (w.wallets j), w)
  | .Swap r old new => if r ≠ 2#u8 then (ev, w) else
      let hit := decide (w.wallets j = bytesV old.val)
      (if fault.isSome then .Failed .Store else .Flag hit,
        if hit && fault != some false then { w with wallets := Function.update w.wallets j (bytesV new.val) } else w)
  | _ => (ev, w)

/-- The token key that the action brings into use, if its call succeeds. -/
noncomputable def gained : Action → List Bytes
  | .Validate ref pk => if ((val (I.validate code pk.deref ref.deref)).bind okOf).isSome then [bytesV ref.val] else []
  | .Load ref sh => if ((val (I.from_short code sh.deref ref.deref)).bind okOf).isSome then [bytesV ref.val] else []
  | _ => []

/-- The actions for which the generator is called, and may fail. -/
def draws : Action → Bool | .Random _ | .Blind .. => true | _ => false

/-- A new object of the type under study. -/
noncomputable def made (k : Kind) (cfg : accept.Config) (key : Array U8 32#usize) : Option (engine.Client K St) :=
  match val (engine.new I cfg key) with
  | some (.Ok c) => if c.engine.code = code ∧ kindV c.config.kind = k then some c else none
  | _ => none

variable (secret : accept.Config → ℕ → Array U8 32#usize)

/-- A query with the reading of the object's clock when a step ends. -/
abbrev Timed := UQ × U64
abbrev Timed.Ans (Leak : Type) (q : Timed) : Type := q.1.Ans Leak

open Classical in
/-- The challenger with bit `b`. An object with settings `cfg` on wallet `j` has the MAC key `secret cfg j`. -/
noncomputable def shipped (k : Kind) (b : Bool) : ∀ q : Timed, Site K St → Comp Q R (q.Ans Leak × Site K St)
  | (.new cfg j, _), w => pure <| (made I code k cfg (secret cfg j)).elim (false, w)
      fun c => (true, { w with objs := w.objs ++ [⟨c, c, none, j⟩] })
  | (.start n op field origin now, _), w => pure <|
    match w.objs[n]? with
    | some o => w.enter n o (engine.begin o.now op field origin now)
    | none => (none, w)
  | (.step n ev fault, now), w =>
    match w.objs[n]? with
    | some o => match o.todo with
      | some a => (fun r : Option Action × Site K St => (([], r.1), r.2)) <$>
        match val (engine.coins I o.now a) with
        | some (some m) => if fault.isSome ∧ draws a then pure (w.enter n o (engine.inner I o.now a none now)) else
          (fun x => { w with refs := gained I code a ++ w.refs }.enter n o
            (engine.inner I o.now a (some x) now)) <$> Comp.coin (draw m)
        | some none => let x := w.outer o.wallet ev fault a; pure (x.2.enter n o (engine.resume o.now x.1 now))
        | none => pure (w.enter n o (.fail .panic))
      | none => pure (([], none), w)
    | none => pure (([], none), w)
  | (.reveal j, _), w => pure (w.headers[j]?.join, { w with headers := w.headers.set j none })
  | (.pair j j', _), w => pure <|
    match w.headers[j]?.join, w.headers[j']?.join with
    | some h, some h' => if j ≠ j' ∧ Alike w.refs h h' then
        (some (if b then (h', h) else (h, h')), { w with headers := (w.headers.set j none).set j' none })
      else (none, w)
    | _, _ => (none, w)

variable (mac : Bytes → Bytes → Comp Q R Bytes) (short : Bytes → Comp Q R (Option Bytes))

/-- What engine.rs answers where the game of Spec/Tokens/Unlink.lean asks the adversary. -/
def supply (key : Bytes) (ev : Event) : Option Action → Comp Q R Event
  | some (.Seal m) => (ofBytes <| some ·) <$> mac key (bytesV m.val)
  | some (.Check m t) => (fun x => .Flag (x = bytesV t.val)) <$> mac key (bytesV m.val)
  | some (.Validate _ pk) => ofBytes <$> short (bytesV pk.val)
  | _ => pure ev

/-- The settings of a new object, as `engine::new` checks and completes them. -/
noncomputable def admitted (k : Kind) (cfg : accept.Config) : Option accept.Config :=
  (val (kind.kind cfg.kind.value)).join.bind fun x =>
    if UScalar.cast .U8 cfg.kind.value = code ∧
      val (accept.config_ok { cfg with kind := x }) = some true ∧ kindV x = k then some { cfg with kind := x } else none

/-- More than 3000 seconds lie between the two times. -/
def Stale (began now : U64) : Prop := began.val + 3000 < now.val ∨ now.val + 3000 < began.val
instance (a b) : Decidable (Stale a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- A request, or a change of the failure count before the nonces are drawn. -/
def timed (drawn : Bool) : Action → Bool
  | .Swap r .. => r = 3#u8 ∧ !drawn
  | .Post .. => true
  | _ => false

/-- An object's MAC key, last action, start time, and whether it has asked for nonces. -/
structure Note where
  key : Bytes
  last : Option Action
  began : U64
  drawn : Bool

def asks : Option Action → Bool | some (.Random _) => true | _ => false

def saw (v : List Note) (n : ℕ) (a : Option Action) : List Note := a.elim v fun a => v.modify n ({ · with last := a })

/-- An operation that fails at once. -/
def abandon (n : ℕ) (now : U64) : UQ := .start n 1#u8 (.new _) (.new _) now

/-- Stands between the adversary and the game on the token clients. It shows no leakage, and gives up stalled operations. -/
noncomputable def shim (k : Kind) : ∀ q : Timed, List Note → M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × List Note)
  | (.new cfg j, _), v => (admitted code k cfg).elim (pure (false, v)) fun c =>
      (fun ok => (ok, if ok then v ++ [⟨bytesV (secret cfg j).val, none, 0#u64, false⟩] else v)) <$>
        call (RG := UQ.Ans Leak) (.new c j)
  | (.start n op field origin now, _), v =>
      (fun a => (a, saw (if a.isSome then v.modify n ({ · with began := now, drawn := false }) else v) n a)) <$>
        call (RG := UQ.Ans Leak) (.start n op field origin now)
  | (.step n ev fault, now), v =>
    match v[n]? with
    | none => pure (([], none), v)
    | some x => do
      let a ← call (RG := UQ.Ans Leak) (.step n (← alone (hon (supply mac short x.key ev x.last))) fault)
      let d := x.drawn || asks x.last
      let v := if a.2.isSome then v.modify n ({ · with drawn := d }) else v
      if Stale x.began now ∧ a.2.any (timed d) then
        (fun a' => (([], some (.Fail .Network)), saw (saw v n a.2) n a')) <$> call (RG := UQ.Ans Leak) (abandon n x.began)
      else pure (([], a.2), saw v n a.2)
  | (.reveal j, _), v => (·, v) <$> call (RG := UQ.Ans Leak) (.reveal j)
  | (.pair j j', _), v => (·, v) <$> call (RG := UQ.Ans Leak) (.pair j j')

/-- The game on engine.rs is the game of Spec/Tokens/Unlink.lean on the ungated clients. `O` is the hash function
of mac.rs. -/
def Drives (O : Bytes → Block) (H : ∀ q, R q) (M : Model Q R) : Prop :=
  Nonempty (Runs I code S H) → Shortens I code short H →
    (∀ k m, (mac k m).eval H = PMF.pure (macWith O k m)) → ∀ k b (A : M.Adv Timed (Timed.Ans Leak) Bool),
    M.run (Prod.fst <$> serve (shipped I code secret k b) A {}) =
      M.run (Prod.fst <$> serve (Whole.free S)
        (Prod.fst <$> wrap (tokenClients k ⊤ b) (Prod.fst <$> wrap (shim code secret mac short k) A []) {}) {})

/-! ### Servers -/

variable {I code S} {H : ∀ q, R q} (ρ : Runs I code S H)

/-- Entry `i` names the game's key `j`, and `P` holds of that key. -/
def Owned (k : Kind) (keys : List directory.Entry) (s : Ledger) (t : S.Servers) (P : ℕ → S.SK → Prop) : Prop :=
  ∀ i e j, keys[i]? = some e → s.owner k e = some j → ∃ b pk, t.keys[j]? = some (some (b, pk)) ∧ P i b

/-- `serve::answer` replies as the game does after `answers`, for suitable answers under other keys. -/
def Answers (M : Model Q R) : Prop :=
  ∀ k (keys : Slice directory.Entry) (secrets : Slice Sk) (p : issuer.Plan) (s : Ledger) (t : S.Servers),
    p.keys.length = p.requests.length → (∀ i, some i ∈ p.keys.val → i.val < secrets.length ∧ i.val < keys.length) →
    Owned k keys.val s t (fun i b => ∃ x, secrets.val[i]? = some x ∧ ρ.sk x b) →
    (∀ (n : ℕ) (i : Usize), p.keys.val.reverse[n]? = some (some i) → (keys.val[i.val]?.bind (s.owner k)).isNone →
      ∀ x ∈ secrets.val[i.val]?, ∀ r ∈ p.requests.val.reverse[n]?,
        (val (serve.evaluate I x r.blinded.deref r.extensions.deref)).isSome) →
    ∃ other broken, ∀ u, PMF.pure (val (serve.answer I secrets p)) =
      ((serve S.servers (answers S k keys other broken (p.requests.val.zip p.keys.val) s) t).run M.step u).map
        fun o => (toSlice o.1.1.2.1).bind fun an => val (issuer.reply p an)

/-- `serve::admit` returns what the game has after `claim` and `verdict`. -/
def Admits (M : Model Q R) : Prop :=
  ∀ k (o : origin.Origin) (keys : Slice E) field now (s : Ledger) (t : S.Servers), keys.length = o.keys.length →
    Owned k o.keys.val s t (fun i b => ∃ x, keys.val[i]? = some x ∧ ρ.ev x b) →
    (∀ x ∈ keys.val, ∀ a b c, (val (I.verify x a b c)).isSome) →
    match claim o field now with
    | none => val (serve.admit I o keys field now) = none
    | some (.Err e) => val (serve.admit I o keys field now) = some (.Err e)
    | some (.Ok c) => ∃ other, ∀ u,
      ∀ x ∈ ((serve S.servers (verdict S (o.keys.val[c.key.val]?.bind (s.owner k)) c other s) t).run M.step u).support,
        val (serve.admit I o keys field now) = some (if x.1.1.1.2 then .Ok c else .Err .Forged)

end Sylvanite.Tok.Engine
