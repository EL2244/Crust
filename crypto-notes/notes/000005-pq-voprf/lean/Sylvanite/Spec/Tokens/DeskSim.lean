import Sylvanite.Spec.Tokens.DeskIdeal
/-! The simulator for the ideal client of Spec/Tokens/DeskIdeal.lean, over simulated requests (Spec/Ind/Core.lean). -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads)

/-- For a refill: key and address from the list, when the count was to be raised, the open sessions, and the result. -/
structure Note where
  key : Option Entry := none
  url : Bytes := []
  asked : ℕ := 0
  opened : List ℕ := []
  result : Out := .fail .store

/-- The numbers of clients and of sessions. -/
structure Counts where
  (users starts : ℕ := 0)

variable (l : Limits) (D P : ℕ) (k : Kind) (ok : accept.Config → Prop) (code : U8) {Q : Type} {R : Q → Type} {M : Model Q R}
  {Leak Dev : Type} (one : Dev) (short : Bytes → Comp Q R (Option Bytes))

abbrev Move := Out × Phase × Note × Counts

/-- The refill ends with the result `e`: the lease is given back. -/
def ending (e : Out) (z : Note) (σ : Counts) : Move := (.put 4, .release, { z with result := e }, σ)
/-- The same, after the session is taken off the failure count. -/
def refunding (e : Out) (z : Note) (σ : Counts) : Move := (.read 3, .tally, { z with result := e }, σ)

/-- What desk.rs hands to the machine for a list, at a clock without lead. -/
noncomputable def handed (c : accept.Config) (began : ℕ) (x : Reply) : Ev :=
  plain ((val (desk.filed (completed c) (reading began 0 0) x.ev)).getD failed)

/-- The requests from number `i` on, `n` in all. -/
noncomputable def blinds (c : Client.Config L) (p : Client.Plan) (e : Entry) (broken : Option ℕ) :
    (n i : ℕ) → List Bytes → Note → Counts → Sim M Leak Dev (Except Client.Err (List Bytes) × Note × Counts)
  | 0, _, rs, z, σ => pure (.ok rs, z, σ)
  | n + 1, i, rs, z, σ => if broken = some (i + 1) then pure (.error (.oprf 0), z, σ) else do
    let r ← call (RG := Core.Ans Leak) (.start e.key p.ext (.replicate k.outputs 98))
    let σ := { σ with starts := σ.starts + 1 }
    match (plain (ofBytes r.2)).toBytes k.maxRequest with
    | .error x => pure (.error x, z, σ)
    | .ok b => blinds c p e broken n (i + 1) (rs ++ [Client.request c p e b]) { z with opened := z.opened ++ [σ.starts - 1] } σ

/-- Whether all responses are accepted. -/
noncomputable def finals : List Bytes → List ℕ → Sim M Leak Dev Bool
  | [], _ => pure true
  | _ :: _, [] => pure false
  | y :: ys, j :: js => do
    let r ← call (RG := Core.Ans Leak) (.finish j y)
    if r.2.isSome then finals ys js else pure false

noncomputable def refill (c : accept.Config) (cell began u : ℕ) (x : Reply) (b : Bool) (z : Note) (σ : Counts) :
    Phase → Sim M Leak Dev Move :=
  let c' := cfgV (completed c)
  let p := Client.plan c' 1 cell began
  let bad := x.fault.isSome
  let store : Out := .fail .store
  let unless' (stop : Prop) [Decidable stop] (no : Out → Note → Counts → Move) (o : Out) (next : Phase) : Sim M Leak Dev Move :=
    pure (if stop then no store z σ else (o, next, z, σ))
  let quit (o : Out) (z : Note) (σ : Counts) : Move := (o, .idle, z, σ)
  let stale := began + 3000 < u
  let left := began + 3600 - u
  fun
  | .marks => pure (if bad then quit store z σ else if b then quit (.count 0) z σ else (.file, .list, z, σ))
  | .list => pure (match Client.step c' {} (.list p [] []) (handed c began x) with
      | (_, .dueSwap p, _) => (.read 4, .peek, { z with key := p.key, url := p.url }, σ)
      | (_, _, .fail e) => quit (.fail e) { z with key := none } σ
      | _ => quit store { z with key := none } σ)
  | .peek => unless' (bad ∨ b) quit (.swap 4) .hold
  | .hold => unless' (bad ∨ ¬ b) quit (.put 5) .unbar
  | .unbar => unless' bad ending (.swap 0) .mark
  | .mark => if z.key = none ∧ ¬ bad ∧ b then pure (ending (.fail .noKey) z σ) else unless' (bad ∨ ¬ b) ending (.read 1) .key
  | .key => pure (if bad then ending store z σ else if b then (.read 3, .count, z, σ) else
      (.get (z.key.elim [] (Client.keyUrl c')) k.maxPublicKey left, .fetch, z, σ))
  | .fetch => match (plain x.ev).toBytes k.maxPublicKey with
    | .error e => pure (ending (.fail e) z σ)
    | .ok pk => do
      let ref := z.key.elim [] (·.key)
      let r ← call (RG := Core.Ans Leak) (.load (.full pk ref))
      if r.2.isNone then pure (ending (.fail (.oprf 0)) z σ) else do
      let s ← alone (hon (short pk))
      pure (match (plain (ofBytes s)).toBytes k.maxPublicKey with
        | .error e => ending (.fail e) z σ
        | .ok _ => (.swap 1, .keep, z, σ))
  | .keep => unless' bad ending (.read 3) .count
  | .count => pure (if bad then ending store z σ else if stale then ending (.fail .network) z σ
      else (.swap 3, .raise, { z with asked := u }, σ))
  | .raise => if z.asked + 300 < u then pure (quit store z σ) else if bad then pure (ending store z σ) else
      if x.broken = some 0 then pure (refunding (.fail (.oprf 0)) z σ) else
      (fun (r, z, σ) => match r with
        | .error e => ending (.fail e) z σ
        | .ok rs => if stale then ending (.fail .network) z σ else
            (.post z.url c'.form (if 1 < c'.count then encRequests rs else rs.headD []) (c'.count * (k.response + 3) + 8) left, .post, z, σ)) <$>
        blinds k c' p (z.key.getD ⟨0, [], 0, 0⟩) x.broken c'.count 0 [] z σ
  | .post => match Client.responses c' (plain x.ev) with
    | .error e => pure (refunding (.fail e) z σ)
    | .ok ys => (fun y => if y then (.read 2, .shelf, z, σ) else ending (.fail (.oprf 0)) z σ) <$> finals ys z.opened
  | .shelf => unless' bad refunding (.read 5) .barred
  | .barred => unless' (bad ∨ b) refunding (.swap 2) .add
  | .add => pure (refunding (if bad ∨ ¬ b then store else .count (k.outputs * c'.count)) z σ)
  | .tally => pure (if bad then ending z.result z σ else (.swap 3, .refund, z, σ))
  | .refund => pure (ending z.result z σ)
  | _ => pure (quit z.result z σ)

open Classical in
noncomputable def simulation (M : Model Q R) (Leak : Type) : Simulation M (Core Dev) (Core.Ans Leak) where
  σ := Counts × (ℕ → Note)
  init := ({}, fun _ => {})
  admits c σ := if Fits l D P ok σ.1.users c 0 ∧ (admitted code k c).isSome ∧
      val (desk.roomy c) = some true then
    (true, { σ.1 with users := σ.1.users + 1 }, σ.2) else (false, σ)
  header h ref σ := (vV ·, σ) <$> mint one ref ⟨⟨k.value, (), h.1, sha256 ref⟩, (), h.2, 0⟩
  refill h c j x b t σ := (fun o => (o.1, o.2.1, o.2.2.1.key.map (·.key), o.2.2.2, Function.update σ.2 h o.2.2.1)) <$>
    refill k short c j.1 j.2.2 (t + x.jitter) x b (σ.2 h) σ.1 j.2.1

end Sylvanite.Tok.Desk
