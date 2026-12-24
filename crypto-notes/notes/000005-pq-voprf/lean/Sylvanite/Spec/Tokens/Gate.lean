import Sylvanite.Spec.Tokens.Unlink
/-!
The two refusals of `Scheme.clients` that the code does not have (`World.gated`) never matter when the failure
count is stored honestly, clocks are sane, and tags are not forged. The keeper stands between the adversary and the
unlinkability game and enforces these conditions.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Gate
open Final Final.Model machine Impl

/-- `stores` stores (one for each user and site; a wiped store counts anew), written by objects of the game's type
only, each configured for at most `failures` failures a day. Operations start within `windows` periods of
`86400 - skew` seconds from `start`, and none tries to raise the count with a time more than `skew` before that of an earlier try. -/
structure Limits where
  (stores failures start windows skew : ℕ)

/-- A store has three wallets: wallet `j` belongs to user `j / 3`. What the keeper knows of an object: its user,
the time of its operation, the last action, and whether nonces were drawn. -/
structure Seen where
  (user time : ℕ)
  last : Option Action
  drawn : Bool

structure Keeper where
  objs : List Seen := []
  /-- For each user the record 3, and the latest start of an operation that tried to raise the count in it. -/
  count : ℕ → Bytes := fun _ => []
  clock : ℕ → ℕ := fun _ => 0
  /-- The texts that objects asked to seal. -/
  sealed : List Bytes := []

open Classical in
/-- The event that replaces `ev`; `none` if the operation's time is too old. With `ideal`, a tag is accepted only
on a text that was sealed. -/
noncomputable def answer (l : Limits) (ideal : Bool) (s : Keeper) (o : Seen) (ev : Event) (fault : Option Bool) :
    Action → Option (Event × Keeper)
  | .Read r => some (if r ≠ 3#u8 then ev else if fault.isSome then .Failed .Store else ofBytes (s.count o.user), s)
  | .Swap r old new =>
    if r ≠ 3#u8 then some (ev, s) else
    if ¬ o.drawn ∧ o.time + l.skew < s.clock o.user then none else
    let hit := decide (s.count o.user = bytesV old.val)
    some (if fault.isSome then .Failed .Store else .Flag hit, { s with
      count := if hit && fault != some false then Function.update s.count o.user (bytesV new.val) else s.count
      clock := if o.drawn then s.clock else Function.update s.clock o.user (max (s.clock o.user) o.time) })
  | .Seal t => some (ev, { s with sealed := bytesV t.val :: s.sealed })
  | .Check t _ => some (if ideal ∧ ev = .Flag true ∧ bytesV t.val ∉ s.sealed then .Flag false else ev, s)
  | _ => some (ev, s)

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

noncomputable def keeper (l : Limits) (ideal : Bool) : ∀ q : UQ, Keeper → M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × Keeper)
  | .new cfg j, s => if j / 3 < l.stores ∧ cfg.failures.val ≤ l.failures then
      (fun b => (b, if b then { s with objs := s.objs ++ [⟨j / 3, 0, none, false⟩] } else s)) <$>
        call (RG := UQ.Ans Leak) (.new cfg j)
    else pure (false, s)
  | .start n op field origin now, s =>
    if l.start ≤ now.val ∧ now.val < l.start + l.windows * (86400 - l.skew) then
      (fun a => (a, if a.isSome then { s with objs := s.objs.modify n fun o => ⟨o.user, now.val, a, false⟩ } else s)) <$>
        call (RG := UQ.Ans Leak) (.start n op field origin now)
    else pure (none, s)
  | .step n ev fault, s =>
    match s.objs[n]? with
    | some ⟨j, t, some a, d⟩ =>
      match answer l ideal s ⟨j, t, some a, d⟩ ev fault a with
      | some (ev, s') => (fun r => (r, if r.2.isSome then
          { s' with objs := s'.objs.set n ⟨j, t, r.2, d || match a with | .Random _ => true | _ => false⟩ } else s)) <$>
          call (RG := UQ.Ans Leak) (.step n ev fault)
      | none => pure (([], none), s)
    | _ => pure (([], none), s)
  | .reveal j, s => (·, s) <$> call (RG := UQ.Ans Leak) (.reveal j)
  | .pair j j', s => (·, s) <$> call (RG := UQ.Ans Leak) (.pair j j')

/-- The adversary behind the keeper. -/
noncomputable def kept {α} (l : Limits) (ideal : Bool) (A : M.Adv UQ (UQ.Ans Leak) α) : M.Adv UQ (UQ.Ans Leak) α :=
  Prod.fst <$> wrap (keeper l ideal) A {}

/-- The whole game, with the final state of the token clients. -/
noncomputable def game {α} (k : Kind) (lim : ℕ∞) (b : Bool) (A : M.Adv UQ (UQ.Ans Leak) α) : M.Prog (α × World) :=
  Prod.fst <$> serve (S.clients lim) (wrap (tokenClients k lim b) A {}) {}

/-- The limit on failed Finalize calls is never reached: the game is the one without a limit. -/
def NoLimit (M : Model Q R) : Prop :=
  ∀ (l : Limits) ideal k (lim : ℕ∞) b (A : M.Adv UQ (UQ.Ans Leak) Bool), l.skew ≤ 3600 →
    (l.stores * l.failures * l.windows : ℕ) ≤ lim → game S k lim b (kept l ideal A) = game S k ⊤ b (kept l ideal A)

end Sylvanite.Tok.Gate
