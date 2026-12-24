import Sylvanite.Spec.Tokens.Engine
import Sylvanite.Spec.Tokens.Hide
/-!
Unlinkability of the client code: engine.rs with the real MAC, over a host that stores the wallets and the
failure counts. The adversary owns all other records, the network, the list of keys, the issuer and the origins, and sets
the clocks within the host's bounds.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Engine
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Gate Whole

/-- An object's user (`j / 3` for wallet `j`), its last action, the clock when it asked for that, and whether it
has asked for nonces. -/
structure Guest where
  user : ℕ
  last : Option Action
  asked : ℕ
  drawn : Bool

/-- For each user the record 3, and the latest reading of the clock. -/
structure Host where
  objs : List Guest := []
  count : ℕ → Bytes := fun _ => []
  latest : ℕ → ℕ := fun _ => 0

def ended : Action → Bool | .Header _ | .Count _ | .Fail _ => true | _ => false
def counts : Action → Bool | .Swap r .. => r = 3#u8 | _ => false

/-- What is assumed of time: a user's clock goes back by at most `slack` seconds, and the host raises the count
within `slack` seconds of being asked (the untranslated code fails after engine.rs's SLACK). Steps that break this do not happen. -/
def Timely (slack latest asked now : ℕ) (drawn : Bool) (a : Action) : Prop :=
  latest ≤ now + slack ∧ (counts a → drawn = false → now ≤ asked + slack)
instance (s l k n d a) : Decidable (Timely s l k n d a) := inferInstanceAs (Decidable (_ ∧ _))

open Classical in
/-- Reading and compare-and-swap of the record 3, with faults as for the wallet. -/
noncomputable def stored (count : Bytes) (ev : Event) (fault : Option Bool) : Action → Event × Bytes
  | .Read r => (if r ≠ 3#u8 then ev else if fault.isSome then .Failed .Store else ofBytes count, count)
  | .Swap r old new => if r ≠ 3#u8 then (ev, count) else
      let hit := decide (count = bytesV old.val)
      (if fault.isSome then .Failed .Store else .Flag hit, if hit && fault != some false then bytesV new.val else count)
  | _ => (ev, count)

def Host.saw (s : Host) (n j : ℕ) (a : Option Action) (now : ℕ) (d : Bool) : Host :=
  { s with objs := s.objs.set n ⟨j, a, now, d⟩, latest := Function.update s.latest j (max (s.latest j) now) }

variable {Q : Type} {R : Q → Type} {Leak ι : Type} {M : Model Q R} (l : Limits) (slack : ℕ)

noncomputable def host : ∀ q : Timed, Host → M.Adv Timed (Timed.Ans Leak) (q.Ans Leak × Host)
  | (.new cfg j, t), s => if j / 3 < l.stores ∧ cfg.failures.val ≤ l.failures then
      (fun ok => (ok, if ok then { s with objs := s.objs ++ [⟨j / 3, none, 0, false⟩] } else s)) <$>
        call (RG := Timed.Ans Leak) (.new cfg j, t)
    else pure (false, s)
  | (.start n op field origin now, t), s =>
    match s.objs[n]? with
    | some o => if (l.start ≤ now.val ∧ now.val < l.start + l.windows * (86400 - l.skew)) ∧
          s.latest o.user ≤ now.val + slack then
        (fun a => (a, if a.isSome then s.saw n o.user a now.val false else s)) <$>
          call (RG := Timed.Ans Leak) (.start n op field origin now, t)
      else pure (none, s)
    | none => pure (none, s)
  | (.step n ev fault, now), s =>
    match s.objs[n]? with
    | some ⟨j, some a, t, d⟩ => if ¬ ended a ∧ Timely slack (s.latest j) t now.val d a then
        let x := stored (s.count j) ev fault a
        (fun r => (r, if r.2.isSome then 
          { s.saw n j r.2 now.val (d || asks a) with count := Function.update s.count j x.2 } else s)) <$>
          call (RG := Timed.Ans Leak) (.step n x.1 fault, now)
      else pure (([], none), s)
    | _ => pure (([], none), s)
  | (.reveal j, t), s => (·, s) <$> call (RG := Timed.Ans Leak) (.reveal j, t)
  | (.pair j j', t), s => (·, s) <$> call (RG := Timed.Ans Leak) (.pair j j', t)

/-- A sealing object on wallet `j` has the key named `own j`; the others use zeros. -/
def keyOf (own : ℕ → ι) (keys : Keys ι) (cfg : accept.Config) (j : ℕ) : Array U8 32#usize :=
  .make _ (List.ofFn fun i : Fin 32 => ⟨if cfg.sealed then keys (own j) i else 0⟩)

variable {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8) (own : ℕ → ι)
  [Fintype ι] [DecidableEq ι]

noncomputable def hosted [sylvanite_core.Hasher] (k : Kind) (b : Bool) (A : M.Adv Timed (Timed.Ans Leak) Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Keys ι)).bind fun keys =>
    M.run (Prod.fst <$> serve (shipped I code (keyOf own keys) k b) (Prod.fst <$> wrap (host l slack) A {}) {})

/-! ### Two configurations -/

/-- A query of Spec/Tokens/Hide.lean with the reading of the clock. -/
abbrev TimedH := HQ × U64
abbrev TimedH.Ans (Leak : Type) (q : TimedH) : Type := q.1.Ans Leak

/-- The settings with the type taken from the table, as in `engine::new`. -/
noncomputable def completed (cfg : accept.Config) : accept.Config :=
  (val (kind.kind cfg.kind.value)).join.elim cfg fun x => { cfg with kind := x }

open Classical in
/-- `side` for the client code. -/
noncomputable def timedSide (b : Bool) : ∀ q : TimedH, List (Bytes × Bytes) →
    M.Adv Timed (Timed.Ans Leak) (q.Ans Leak × List (Bytes × Bytes))
  | (.new c₀ c₁ j, t), s => if c₁ = { c₀ with cells := c₁.cells } ∧ Admitted s (completed c₀) (completed c₁) then
      (fun ok => (ok, if ok then (digests (completed c₀)).zip (digests (completed c₁)) ++ s else s)) <$>
        call (RG := Timed.Ans Leak) (.new (if b then c₁ else c₀) j, t)
    else pure (false, s)
  | (.start n op field origin now, t), s => if op ≠ 0#u8 then
      (·, s) <$> call (RG := Timed.Ans Leak) (.start n op field origin now, t) else pure (none, s)
  | (.step n ev fault, t), s => (·, s) <$> call (RG := Timed.Ans Leak) (.step n ev fault, t)

/-! ### The same adversary in the game of Spec/Tokens/Whole.lean -/

variable (mac : Bytes → Bytes → Comp Q R Bytes) (short : Bytes → Comp Q R (Option Bytes))

/-- The event for an action of an object: the MAC of a sealing object is left to the game. -/
def offer (sealed : Bool) (ev : Event) (a : Action) : Comp Q R Event :=
  match sealed, a with
  | true, .Seal _ | true, .Check .. => pure ev
  | _, a => supply mac short (List.replicate 32 0) ev (some a)

/-- Keeps the host's rules on time, and whether each object seals and when it started. -/
noncomputable def front (k : Kind) : ∀ q : Timed, Host × List (Bool × U64) →
    M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × Host × List (Bool × U64))
  | (.new cfg j, _), (s, p) => (admitted code k cfg).elim (pure (false, s, p)) fun c =>
      (fun ok => (ok, if ok then ({ s with objs := s.objs ++ [⟨j / 3, none, 0, false⟩] }, p ++ [(cfg.sealed, 0#u64)]) else (s, p))) <$>
        call (RG := UQ.Ans Leak) (.new c j)
  | (.start n op field origin now, _), (s, p) =>
    match s.objs[n]? with
    | some o => if s.latest o.user ≤ now.val + slack then
        (fun a => (a, if a.isSome then (s.saw n o.user a now.val false, p.modify n (·.1, now)) else (s, p))) <$>
          call (RG := UQ.Ans Leak) (.start n op field origin now)
      else pure (none, s, p)
    | none => pure (none, s, p)
  | (.step n ev fault, now), (s, p) =>
    match s.objs[n]?, p[n]? with
    | some ⟨j, some a, t, d⟩, some x => if ¬ ended a ∧ Timely slack (s.latest j) t now.val d a then do
        let r ← call (RG := UQ.Ans Leak) (.step n (← alone (hon (offer mac short x.1 ev a))) fault)
        if Stale x.2 now ∧ r.2.any (timed (d || asks a)) then
          (fun _ => (([], some (.Fail .Network)), s.saw n j (some (.Fail .Network)) now.val (d || asks a), p)) <$>
            call (RG := UQ.Ans Leak) (abandon n x.2)
        else pure (([], r.2), if r.2.isSome then s.saw n j r.2 now.val (d || asks a) else s, p)
      else pure (([], none), s, p)
    | _, _ => pure (([], none), s, p)
  | (.reveal j, _), s => (·, s) <$> call (RG := UQ.Ans Leak) (.reveal j)
  | (.pair j j', _), s => (·, s) <$> call (RG := UQ.Ans Leak) (.pair j j')

noncomputable def fronted {α} (k : Kind) (A : M.Adv Timed (Timed.Ans Leak) α) : M.Adv UQ (UQ.Ans Leak) α :=
  Prod.fst <$> wrap (front slack code mac short k) A ({}, [])

/-- The client code plays the game of Spec/Tokens/Whole.lean, whose keeper then never refuses a late count. -/
def Joins [sylvanite_core.Hasher] (S : Scheme Q R Leak) (O : Bytes → Block) (H : ∀ q, R q) (M : Model Q R) : Prop :=
  Nonempty (Runs I code S H) → Shortens I code short H →
    (∀ k m, (mac k m).eval H = PMF.pure (macWith O k m)) → 3000 + 2 * slack ≤ l.skew →
    ∀ k b (A : M.Adv Timed (Timed.Ans Leak) Bool),
      hosted l slack I code own k b A = Whole.game S mac own l k b (fronted slack code mac short k A)

end Sylvanite.Tok.Engine
