import Sylvanite.Spec.Tokens.Engine
/-!
The forging game of Spec/Tokens/Forge.lean, played by servers that call the OPRF through code/tokens/src/serve.rs.
Entries are tied to keys by their references, as the servers check when they load keys. BlindEvaluate and the
check show no leakage here; the game of Forge.lean shows it.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Served
open Final hiding Bytes
open Final.Model Impl Impl.Tok Engine

/-- As `FQ`, but the adversary gives the keys for the entries that are not the game's, by position in the list. -/
inductive SQ (Sk E : Type)
  | srv (q : Srv)
  | issue (keys : Slice directory.Entry) (allowed : Slice V) (form : U8) (body : Str) (now : U64)
      (other : ℕ → Sk) (grant : Bool)
  | redeem (o : origin.Origin) (field : Str) (now : U64) (faults : List Fault) (other : ℕ → E)
  | restart (store : ℕ) (how : Restart)

variable {T K St Sk E : Type} {Q : Type} {R : Q → Type} {Leak : Type}

/-- The query of the same kind. -/
def SQ.shape : SQ Sk E → FQ
  | .srv q => .srv q
  | .issue keys allowed form body now _ grant => .issue keys allowed form body now (fun _ => none) (fun _ => false) grant
  | .redeem o field now faults _ => .redeem o field now faults false
  | .restart h how => .restart h how

abbrev SQ.Ans (Leak : Type) : SQ Sk E → Type
  | .srv q => Option (q.Ans Leak)
  | .issue .. => List Leak × ℕ × Bytes
  | .redeem .. => List Leak × Option error.TokenError
  | .restart .. => Unit

variable (I : sylvanite_core.scheme.Scheme T K St Sk E) (S : Scheme Q R Leak) {M : Model Q R}

/-- How the servers hold a key of the game: as a secret key and as an evaluation key. -/
structure Holding (S : Scheme Q R Leak) (Sk E : Type) where
  secret : S.SK → Sk
  eval : S.SK → Option E

variable {S} (h : Holding S Sk E) (k : Kind)

/-- The number and the value of the game's key that an entry names. -/
def mine (s : Ledger) (t : S.Servers) (e : directory.Entry) : Option (ℕ × S.SK) :=
  (s.owner k e).bind fun j => t.keys[j]?.join.map fun x => (j, x.1)

/-- One value for each entry. -/
def each {α} (keys : List directory.Entry) (hl : keys.length ≤ Usize.max) (f : ℕ → directory.Entry → α) : Slice α :=
  .from (keys.mapIdx f) (by simpa using hl)

/-- Which keys the adversary may give, and what they answer. -/
structure Foreign (Sk E : Type) where
  (secret : Sk → Prop) (eval : E → Prop)
  answer : Sk → message.Request → issuer.Answer
  verdict : origin.Origin → Str → U64 → (ℕ → E) → Bool

/-- `P` holds of the entries in use that are not the game's. Other queries are refused. -/
def Usable (refs : List (Option Bytes)) (keys : List directory.Entry) (used P : ℕ → Prop) : Prop :=
  ∀ i e, keys[i]? = some e → used i → Ledger.owner { refs } k e = none → P i

/-- The requests with their keys. -/
noncomputable def planned (keys : Slice directory.Entry) (allowed : Slice V) (form : U8) (body : Str) (now : U64) :
    List (message.Request × Option Usize) :=
  match val (issuer.plan keys allowed form body now) with
  | some (.Ok p) => p.requests.val.zip p.keys.val
  | _ => []

def Named (l : List (message.Request × Option Usize)) (i : ℕ) : Prop := ∃ x ∈ l, x.2.map (·.val) = some i
def Typed (o : origin.Origin) (i : ℕ) : Prop := ∃ e ∈ o.keys.val[i]?, e.kind = o.kind.value

/-- The book after the evaluations under the game's keys. -/
noncomputable def noteAll (keys : List directory.Entry) (s : Ledger) (t : S.Servers) :
    List (message.Request × Option Usize) → Book → Book
  | [], b => b
  | (r, i) :: rest, b => noteAll keys s t rest <|
    match (i.bind fun i => keys[i.val]?).bind (mine k s t) with
    | some (j, x) => S.note b (.eval j (bytesV r.extensions.val) (bytesV r.blinded.val)) ([], ((val
        (I.blind_evaluate (h.secret x) r.blinded.deref r.extensions.deref)).bind okOf).map fun y : V => bytesV y.val)
    | none => b

variable (F : Foreign Sk E)

section
variable [sylvanite_core.Hasher] (home : ℕ × Bytes × Bytes → ℕ)

/-- Enters the check of a token under a key of the game. -/
def checked (o : origin.Origin) (field : Str) (now : U64) (s : Ledger) : Ledger :=
  match claim o field now with
  | some (.Ok c) => (o.keys.val[c.key.val]?.bind (s.owner k)).elim s fun j => { s with
      book := S.note s.book (.check j (bytesV c.info.val) (bytesV c.input.val) (bytesV c.auth.val)) ([], false) }
  | _ => s

/-- Records the nonce of an admitted token. -/
noncomputable def spend (o : origin.Origin) (c : origin.Claim) (now : U64) (faults : List Fault) (s : Ledger) :
    Option error.TokenError × Ledger :=
  let j := home (o.kind.value.val, bytesV o.issuer.val, bytesV o.origin_info.val)
  match (s.stores j).insert c.nonce c.expires now faults with
  | none => (none, { s with panicked := true })
  | some (.Err x, st) => (some x, { s with stores := Function.update s.stores j st })
  | some (.Ok _, st) => (none, { s with
      stores := Function.update s.stores j st
      redeemed := (o.keys.val[c.key.val]?.bind fun e => (s.owner k e).map (⟨j, ·, bytesV c.info.val, bytesV c.input.val,
        bytesV c.auth.val, e.not_after.val, c.expires.val⟩)).toList ++ s.redeemed
      challenges := inForce o now ++ s.challenges })

open Classical in
noncomputable def servers : ∀ q : SQ Sk E, Ledger × S.Servers → Comp Q R (q.Ans Leak × Ledger × S.Servers)
  | .srv (.eval ..), s => pure (none, s)
  | .srv (.key src), (s, t) => (fun o => (some o.1,
      { s with book := S.note s.book (.key src) o.1, refs := s.refs ++ [o.1.2.map Prod.snd] }, o.2)) <$>
      S.servers (.key src) t
  | .srv q, (s, t) => (fun o => (some o.1, { s with book := S.note s.book q o.1 }, o.2)) <$> S.servers q t
  | .issue keys allowed form body now other grant, (s, t) =>
    if ¬ Usable k s.refs keys.val (Named (planned keys allowed form body now)) (F.secret <| other ·) then pure (([], 500, []), s, t) else
    if val (issuer.keys_ok keys) ≠ some true then
      pure (([], 500, []), { s with panicked := s.panicked || (val (issuer.keys_ok keys)).isNone }, t) else
    match val (issuer.plan keys allowed form body now) with
    | none => pure (([], 0, []), { s with panicked := true }, t)
    | some (.Err status) => pure (([], status.val, []), s, t)
    | some (.Ok p) => if !grant then pure (([], 429, []), s, t) else
      let s := { s with charged := s.charged + p.charge.val, allowed := allowed.val.map (bytesV ·.val) ++ s.allowed }
      let secrets := each keys.val keys.property fun i e => (mine k s t e).elim (other i) (h.secret ·.2)
      let s := { s with book := noteAll I h k keys.val s t (p.requests.val.zip p.keys.val) s.book }
      pure <| match val (serve.answer I secrets p) with
        | some (status, body) => (([], status.val, bytesV body.val), s, t)
        | none => (([], 0, []), { s with panicked := true }, t)
  | .redeem o field now faults other, (s, t) => pure <|
    if ¬ Usable k s.refs o.keys.val (Typed o) (F.eval <| other ·) then (([], some .Malformed), s, t) else
    if val (origin.origin_ok o) ≠ some true ∨ kindV o.kind ∉ kinds then
      (([], some .Malformed), { s with panicked := s.panicked || (val (origin.origin_ok o)).isNone }, t) else
    let evals := each o.keys.val o.keys.property fun i e => ((mine k s t e).bind (h.eval ·.2)).getD (other i)
    match val (serve.admit I o evals field now) with
    | none => (([], none), { s with panicked := true }, t)
    | some (.Err e) => (([], some e), checked (S := S) k o field now s, t)
    | some (.Ok c) => let r := spend k home o c now faults (checked (S := S) k o field now s); (([], r.1), r.2, t)
  | .restart j how, (s, t) => pure ((), match (s.stores j).restart how with
      | some st => { s with stores := Function.update s.stores j st }
      | none => { s with panicked := true }, t)

/-- The ledger at the end. -/
noncomputable def ledger (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) : PMF Ledger :=
  M.run ((·.2.1) <$> serve (servers I h k F home) A ({}, {}))

/-- The answers and verdicts are those of the calls. -/
structure Foreign.True : Prop where
  answer : ∀ x r, F.secret x → serve.evaluate I x r.blinded.deref r.extensions.deref = .ok (F.answer x r)
  verdict : ∀ o field now other c, claim o field now = some (.Ok c) → F.eval (other c.key.val) →
    I.verify (other c.key.val) c.input.deref c.info.deref c.auth.to_slice = .ok (F.verdict o field now other)

end

/-- Other keys as tables: what a key of another type or issuer answers is up to the adversary. -/
abbrev Table := Str → Str → Out V

/-- `I`, with such keys besides its own. -/
def withTables : sylvanite_core.scheme.Scheme T K St (Sk ⊕ Table) (E ⊕ Bool) :=
  { I with
    generate := fun _ _ => .fail .panic, load := fun _ _ => .fail .panic, evaluator := fun _ _ => .fail .panic
    secret_ref := Sum.elim I.secret_ref fun _ => .fail .panic
    secret_bytes := Sum.elim I.secret_bytes fun _ => .fail .panic
    evaluation_key := Sum.elim I.evaluation_key fun _ => .fail .panic
    blind_evaluate := Sum.elim I.blind_evaluate fun f a b => .ok (f a b)
    eval_ref := Sum.elim I.eval_ref fun _ => .fail .panic
    evaluate := Sum.elim I.evaluate fun _ _ _ => .fail .panic
    verify := Sum.elim I.verify fun v _ _ _ => .ok v }

def Holding.left : Holding S (Sk ⊕ Table) (E ⊕ Bool) := ⟨(.inl <| h.secret ·), fun x => (h.eval x).map .inl⟩

/-- Tables may be given. This does not depend on the hash function. -/
noncomputable def Foreign.tables : Foreign (Sk ⊕ Table) (E ⊕ Bool) where
  secret x := x.isRight
  eval x := x.isRight
  answer x r := match x with
    | .inr f => match f r.blinded.deref r.extensions.deref with
      | .Ok v => .Done v
      | .Err .Fault => .Broken
      | .Err _ => .Refused
    | _ => .Broken
  verdict o field now other := match val (auth.read_credential field) with
    | some (.Ok c) => ((val (origin.first_named o c.token.key_id now)).bind fun i => (other i.val).getRight?).getD false
    | _ => false

/-! ### The same adversary in the game of Forge.lean -/

/-- An answer as the parameters `other` and `broken` give it. -/
def parts : issuer.Answer → Option Bytes × Bool
  | .Done v => (some (bytesV v.val), false)
  | .Refused => (none, false)
  | .Broken => (none, true)

/-- The parameters for request number `n`, counted from the end. -/
noncomputable def foreign (refs : List (Option Bytes)) (keys : List directory.Entry) (other : ℕ → Sk)
    (l : List (message.Request × Option Usize)) (n : ℕ) : Option Bytes × Bool :=
  match l.reverse[n]? with
  | some (r, some i) => match keys[i.val]? with
    | some e => if (Ledger.owner { refs } k e).isSome then (none, false) else parts (F.answer (other i.val) r)
    | none => (none, true)
  | _ => (none, false)

open Classical in
/-- Evaluates and checks under the adversary's keys. The state lists the references of the game's keys. -/
noncomputable def relay : ∀ q : SQ Sk E, List (Option Bytes) → M.Adv FQ (FQ.Ans Leak) (q.Ans Leak × List (Option Bytes))
  | .srv (.key src), v => (fun a => (a, v ++ (a.map (·.2.map Prod.snd)).toList)) <$> call (RG := FQ.Ans Leak) (.srv (.key src))
  | .srv q, v => (·, v) <$> call (RG := FQ.Ans Leak) (.srv q)
  | .issue keys allowed form body now other grant, v =>
    if ¬ Usable k v keys.val (Named (planned keys allowed form body now)) (F.secret <| other ·) then pure (([], 500, []), v) else
    let f := foreign k F v keys.val other (planned keys allowed form body now)
    (fun a => (([], a.2), v)) <$>
      call (RG := FQ.Ans Leak) (.issue keys allowed form body now (fun n => (f n).1) (fun n => (f n).2) grant)
  | .redeem o field now faults other, v =>
    if ¬ Usable k v o.keys.val (Typed o) (F.eval <| other ·) then pure (([], some .Malformed), v) else
    (fun a => (([], a.2), v)) <$> call (RG := FQ.Ans Leak) (.redeem o field now faults (F.verdict o field now other))
  | .restart j how, v => (·, v) <$> call (RG := FQ.Ans Leak) (.restart j how)

noncomputable def relayed (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) : M.Adv FQ (FQ.Ans Leak) Unit :=
  Prod.fst <$> wrap (relay k F) A []

variable {I} in
/-- Every key that the game makes is held in forms that run it. -/
def Holding.Runs {code H} (ρ : Runs I code S H) : Prop :=
  ∀ s l x pk, (l, some (x, pk)) ∈ ((S.keyGen s).eval H).support →
    ρ.sk (h.secret x) x ∧ ∃ e, h.eval x = some e ∧ ρ.ev e x

/-- The two games end with the same ledger. -/
def Joined [sylvanite_core.Hasher] (code : U8) (H : ∀ q, R q) (M : Model Q R) : Prop :=
  (∃ ρ : Runs I code S H, h.Runs ρ) → ∀ F : Foreign Sk E, F.True I → ∀ k home (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit),
    ledger I h k F home A = Tok.ledger S k home (relayed k F A)

end Sylvanite.Tok.Served
