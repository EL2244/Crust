import Meta.Num
import Sylvanite.Spec.Math.Tokens.Lib
import Sylvanite.Spec.Math.Tokens.Vault
/-!
The unlinkability game on the model of the client: once on byte strings (`plain`), and once on handles over the
vault (`pub`). `U` is the longest list that the machine can hold.
-/
open ENNReal
namespace Sylvanite.Tok.Pub
open Final Final.Model Final.Scheme Client Vault

variable {L : Lib} {N A W : Type}

structure Obj (L : Lib) (N A W : Type) where
  cfg : Config L
  mem : Memory
  pos : At L N A
  todo : Option (Action N A W)
  wallet : ℕ
  key : Option ℕ
  opened : List ℕ

/-- `C` is the form of a wallet in the store, `T` that of a finished token. -/
structure World (L : Lib) (N A W C T : Type) where
  wallets : ℕ → C
  objs : List (Obj L N A W) := []
  headers : List (Option T) := []
  refs : List Bytes := []
  (loads starts : ℕ := 0)

inductive MQ (L : Lib)
  | new (cfg : Config L) (wallet : ℕ)
  | start (n op : ℕ) (field origin : Bytes) (now : ℕ)
  | step (n : ℕ) (ev : BEvent) (fault : Option Bool)
  | reveal (j : ℕ)
  | pair (j j' : ℕ)

abbrev MQ.Ans (Leak : Type) : MQ L → Type
  | .new .. => Bool
  | .start .. => Option BAction
  | .step .. => List Leak × Option BAction
  | .reveal _ => Option Bytes
  | .pair .. => Option (Bytes × Bytes)

def redact : BAction → BAction
  | .swap r old new => if r = 2 then .swap r [] [] else .swap r old new
  | .blind _ tag => .blind [] tag
  | .header _ => .header []
  | a => a

def enter {C T} (see : Action N A W → BAction) (keep : Cred N A → T) (w : World L N A W C T) (n : ℕ) (o : Obj L N A W)
    (r : Next L N A W) : Option BAction × World L N A W C T :=
  (some (see r.2.2), { w with
    objs := w.objs.set n { o with mem := r.1, pos := r.2.1, todo := if r.2.2.ends then none else some r.2.2
                                  opened := if r.2.2.ends then [] else o.opened }
    headers := w.headers ++ match r.2.2 with | .header x => [some (keep x)] | _ => [] })

def failedB : BEvent := .failed (.oprf 0)
def ofBytes (U : ℕ) (b : Option Bytes) : BEvent := ((b.filter (·.length ≤ U)).map .bytes).getD failedB

/-- The condition `Alike` of Spec/Tokens/Unlink.lean. -/
def Alike (refs : List Bytes) (h h' : Bytes) : Prop :=
  ∃ t t' ext, h = headerOf t ext ∧ h' = headerOf t' ext ∧ t.WF ∧ t'.WF ∧ t.kind = t'.kind ∧ t.digest = t'.digest ∧
    t.keyId = t'.keyId ∧ ∀ r ∈ refs, ∀ r' ∈ refs, sha256 r = t.keyId → sha256 r' = t.keyId → r = r'

variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {pd : ℕ → Bytes} (U : ℕ)
/-! ### On byte strings -/

abbrev BObj (pd) := Obj (lib pd) Bytes Bytes Bytes
abbrev BWorld (pd) := World (lib pd) Bytes Bytes Bytes Bytes Bytes

noncomputable def performB (w : BWorld pd) (o : BObj pd) (ev : BEvent) (fault : Option Bool) :
    BAction → Env M Leak (List Leak × BEvent × BWorld pd × BObj pd)
  | .read r => pure <| if r ≠ 2 then ([], ev, w, o) else
      ([], if fault.isSome then .failed .store else ofBytes U (w.wallets o.wallet), w, o)
  | .swap r old new => pure <| if r ≠ 2 then ([], ev, w, o) else
      let hit := decide (w.wallets o.wallet = old)
      ([], if fault.isSome then .failed .store else .flag hit,
        if hit && fault != some false then { w with wallets := Function.update w.wallets o.wallet new } else w, o)
  | .random n => if fault.isSome then pure ([], failedB, w, o) else
      (fun x => ([], ofBytes U (List.ofFn x), w, o)) <$> Comp.coin (PMF.uniformOfFintype (Fin n → Byte))
  | .validate ref pk => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.load (.full pk ref))
      let w := { w with loads := w.loads + 1 }
      pure <| if r.isNone then (l, failedB, w, o) else (l, ev, { w with refs := ref :: w.refs }, { o with key := some (w.loads - 1) })
  | .load ref sh => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.load (.short sh ref))
      let w := { w with loads := w.loads + 1 }
      pure <| if r.isNone then (l, failedB, w, o) else
        (l, .flag true, { w with refs := ref :: w.refs }, { o with key := some (w.loads - 1) })
  | .blind xs tag => if fault.isSome then pure ([], failedB, w, o) else match o.key with
    | none => pure ([], failedB, w, o)
    | some k => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.start k tag xs)
      pure (l, ofBytes U r, { w with starts := w.starts + 1 }, { o with opened := o.opened ++ [w.starts] })
  | .finalize resp => match o.opened with
    | [] => pure ([], failedB, w, o)
    | j :: rest => do
      let (l, r) ← call (RG := Cli.Ans Leak) (.finish j resp)
      pure (l, ((r.filter fun ys => (∀ y ∈ ys, y.length = num(digestBytes)) ∧ ys.length ≤ U).map .outputs).getD failedB, w,
        { o with opened := rest })
  | _ => pure ([], ev, w, o)

def seeB (a : Action Bytes Bytes Bytes) : BAction := redact a.bytes

open Classical in
noncomputable def plain (k : Kind) (b : Bool) : ∀ q : MQ (lib pd), BWorld pd → Env M Leak (q.Ans Leak × BWorld pd)
  | .new cfg wallet, w => pure <| if ConfigOk cfg ∧ cfg.kind = k then
      (true, { w with objs := w.objs ++ [⟨cfg, {}, .idle, none, wallet, none, []⟩] }) else (false, w)
  | .start n op field origin now, w => pure <|
    match w.objs[n]? with
    | some o => enter seeB Cred.header w n { o with opened := [] } (start o.cfg o.mem op field origin now)
    | none => (none, w)
  | .step n ev fault, w =>
    match w.objs[n]? with
    | some o => match o.todo with
      | some a => (fun (l, ev, w, o) =>
          let r := enter seeB Cred.header w n o (step o.cfg o.mem o.pos (ev.typed o.pos)); ((l, r.1), r.2)) <$>
          performB U w o ev fault a.bytes
      | none => pure (([], none), w)
    | none => pure (([], none), w)
  | .reveal j, w => pure (w.headers[j]?.join, { w with headers := w.headers.set j none })
  | .pair j j', w => pure <|
    match w.headers[j]?.join, w.headers[j']?.join with
    | some h, some h' => if j ≠ j' ∧ Alike w.refs h h' then
        (some (if b then (h', h) else (h, h')), { w with headers := (w.headers.set j none).set j' none })
      else (none, w)
    | _, _ => (none, w)

/-! ### On handles -/

abbrev HW := Wallet ℕ ℕ
abbrev HObj (pd) := Obj (lib pd) ℕ ℕ HW
/-- The second part counts the handles made. -/
abbrev HWorld (pd) := World (lib pd) ℕ ℕ HW HW (Cred ℕ ℕ) × ℕ
abbrev HEvent := Event ℕ ℕ HW

deriving instance DecidableEq for Inp, Cred, Wallet

/-- An event that holds no secret. -/
def lift : BEvent → HEvent
  | .bytes b => .bytes b
  | .flag b => .flag b
  | .reply s m b => .reply s m b
  | .outputs _ => .failed .malformed
  | .failed e => .failed e

noncomputable def performH (w : HWorld pd) (o : HObj pd) (ev : BEvent) (fault : Option Bool) :
    Action ℕ ℕ HW → VAdv M Leak (List Leak × HEvent × HWorld pd × HObj pd)
  | .readW => pure ([], if fault.isSome then .failed .store else
      .wallet (w.1.wallets o.wallet) (some (w.1.wallets o.wallet)), w, o)
  | .swapW old new =>
      let hit := decide (w.1.wallets o.wallet = old)
      pure ([], if fault.isSome then .failed .store else .flag hit,
        if hit && fault != some false then
          ({ w.1 with wallets := Function.update w.1.wallets o.wallet new }, w.2) else w, o)
  | .random n => if fault.isSome then pure ([], lift failedB, w, o) else
      (fun _ => ([], .nonces (List.range' w.2 n), (w.1, w.2 + n), o)) <$>
      call (RG := VQ.Ans Leak) (.alloc n)
  | .validate ref pk => do
      let (l, r) ← call (RG := VQ.Ans Leak) (.load true pk ref)
      let w₁ := { w.1 with loads := w.1.loads + 1 }
      pure <| if r.isNone then (l, lift failedB, (w₁, w.2), o) else
        (l, lift ev, ({ w₁ with refs := ref :: w₁.refs }, w.2), { o with key := some (w₁.loads - 1) })
  | .load ref sh => do
      let (l, r) ← call (RG := VQ.Ans Leak) (.load false sh ref)
      let w₁ := { w.1 with loads := w.1.loads + 1 }
      pure <| if r.isNone then (l, lift failedB, (w₁, w.2), o) else
        (l, .flag true, ({ w₁ with refs := ref :: w₁.refs }, w.2), { o with key := some (w₁.loads - 1) })
  | .blind xs tag => if fault.isSome then pure ([], lift failedB, w, o) else match o.key with
    | none => pure ([], lift failedB, w, o)
    | some k => do
      let (l, r) ← call (RG := VQ.Ans Leak) (.start k tag xs)
      pure (l, lift (ofBytes U r), ({ w.1 with starts := w.1.starts + 1 }, w.2),
        { o with opened := o.opened ++ [w.1.starts] })
  | .finalize resp => match o.opened with
    | [] => pure ([], lift failedB, w, o)
    | j :: rest => do
      let (l, r) ← call (RG := VQ.Ans Leak) (.finish j resp)
      let hs := match o.pos with
        | .finalize _ _ ns as _ _ => (ns.drop as.length).take o.cfg.kind.outputs
        | _ => []
      pure (l, ((r.filter (· ≤ U)).map fun m =>
        if m = o.cfg.kind.outputs then .outputs hs else .failed .malformed).getD (lift failedB), w,
        { o with opened := rest })
  | _ => pure ([], lift ev, w, o)

def seeH (a : Action ℕ ℕ HW) : BAction := seeB (a.map (fun _ => []) (fun _ => []) fun _ => [])

def text (x : Cred ℕ ℕ) (o : Bytes × Bytes) : Bytes := (x.map (fun _ => o.1) fun _ => o.2).header

def AlikeH (refs : List Bytes) (x x' : Cred ℕ ℕ) : Prop :=
  x.ext = x'.ext ∧ x.inp.kind = x'.inp.kind ∧ x.inp.digest = x'.inp.digest ∧ x.inp.keyId = x'.inp.keyId ∧
    ∀ r ∈ refs, ∀ r' ∈ refs, sha256 r = x.inp.keyId → sha256 r' = x.inp.keyId → r = r'

open Classical in
/-- The clients without their secrets. The bit is the vault's. -/
noncomputable def pub (k : Kind) : ∀ q : MQ (lib pd), HWorld pd → VAdv M Leak (q.Ans Leak × HWorld pd)
  | .new cfg wallet, w => pure <| if ConfigOk cfg ∧ cfg.kind = k then
      (true, { w.1 with objs := w.1.objs ++ [⟨cfg, {}, .idle, none, wallet, none, []⟩] }, w.2) else (false, w)
  | .start n op field origin now, w => pure <|
    match w.1.objs[n]? with
    | some o =>
        let r := enter seeH id w.1 n { o with opened := [] } (start o.cfg o.mem op field origin now); (r.1, r.2, w.2)
    | none => (none, w)
  | .step n ev fault, w =>
    match w.1.objs[n]? with
    | some o => match o.todo with
      | some a => (fun (l, ev, w, o) =>
          let r := enter seeH id w.1 n o (step o.cfg o.mem o.pos ev); ((l, r.1), r.2, w.2)) <$>
          performH U w o ev fault a
      | none => pure (([], none), w)
    | none => pure (([], none), w)
  | .reveal j, w =>
    match w.1.headers[j]?.join with
    | some x => (fun o => (o.map (text x), { w.1 with headers := w.1.headers.set j none }, w.2)) <$>
        call (RG := VQ.Ans Leak) (.reveal x.inp.nonce)
    | none => pure (none, { w.1 with headers := w.1.headers.set j none }, w.2)
  | .pair j j', w =>
    match w.1.headers[j]?.join, w.1.headers[j']?.join with
    | some x, some x' => if j ≠ j' ∧ AlikeH w.1.refs x x' then
        (fun o => (o.map fun o => (text x o.1, text x o.2),
          { w.1 with headers := (w.1.headers.set j none).set j' none }, w.2)) <$>
          call (RG := VQ.Ans Leak) (.pair x.inp.nonce x'.inp.nonce)
      else pure (none, w)
    | _, _ => pure (none, w)

abbrev MAdv (M : Model Q R) (Leak : Type) (pd) := M.Adv (MQ (lib pd)) (MQ.Ans Leak)

noncomputable def toVault (k : Kind) (A : MAdv M Leak pd Bool) : VAdv M Leak Bool :=
  Prod.fst <$> wrap (pub U k) A ({ wallets := fun _ => ⟨0, []⟩ }, 0)

end Sylvanite.Tok.Pub
