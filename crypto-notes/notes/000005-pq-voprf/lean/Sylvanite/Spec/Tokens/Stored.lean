import Sylvanite.Spec.Tokens.Client
import Sylvanite.Spec.Tokens.Mac
import Sylvanite.Spec.Tokens.Unlink
/-!
Client objects that run the Rust client, and helpers for the unlinkability game with the MAC: what each object shows,
and Seal and Check sent to the holder of the key.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final Final.Model machine Impl Impl.Tok

namespace Runs

/-- The object after the moves `l`, newest first; `none` after a panic. -/
noncomputable def after (c : accept.Config) : List Move → Option Run
  | [] => (val memory).map fun m => { mem := m }
  | x :: l => (after c l).bind (·.move c x)

/-- What an action asks. Of the inputs of Blind it keeps the key ids, their last 32 bytes. -/
noncomputable def asked : Action → Asked
  | .Seal t => .seal (bytesV t.val)
  | .Check t u => .check (bytesV t.val) (bytesV u.val)
  | .Validate k _ => .validate (bytesV k.val)
  | .Load k _ => .load (bytesV k.val)
  | .Blind xs _ => .blind (xs.val.map fun x => (bytesV x.val).drop (x.length - 32))
  | _ => .other

def said : Move → Said
  | .got (.Bytes _) => .bytes
  | .got (.Flag b) => .flag b
  | _ => .other

/-- Objects with the configurations `c`. -/
noncomputable def objects (c : ℕ → accept.Config) : Objects where
  Mv := Move
  Act := Action
  act i l := ((after (c i) l).map Run.act).getD (.Fail .Malformed)
  asked := asked
  said := said
  bytes b := .got (ofBytes b)
  flag b := .got (.Flag b)

end Runs

/-! ### Helpers for the unlinkability game with the MAC -/

variable {Q : Type} {R : Q → Type} {Leak α : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- For each object, whether it seals its records, and the last action shown. -/
abbrev Shown := List (Bool × Option Action)

def Shown.note (v : Shown) : ∀ q : UQ, q.Ans Leak → Shown
  | .new cfg _, ok => if ok then v ++ [(cfg.sealed, none)] else v
  | .start n .., a => a.elim v fun a => v.modify n fun x => (x.1, some a)
  | .step n .., a => a.2.elim v fun a => v.modify n fun x => (x.1, some a)
  | _, _ => v

/-- The event for a step: the adversary's, or for a Seal or Check of a sealing object the answer of the holder of the key.
`UQ.put` writes it into the query and ignores it for other queries. -/
def Shown.fill {G RG} (v : Shown) (ask : ∀ q : MacQ, M.Adv G RG q.Ans) : UQ → M.Adv G RG Event
  | .step n ev _ =>
    match v[n]? with
    | some (true, some (.Seal t)) => (ofBytes <| some ·) <$> ask (.seal (bytesV t.val))
    | some (true, some (.Check t u)) => .Flag <$> ask (.check (bytesV t.val) (bytesV u.val))
    | _ => pure ev
  | _ => pure failed

def UQ.put : (q : UQ) → Event → {q' : UQ // q'.Ans Leak = q.Ans Leak}
  | .step n _ f, ev => ⟨.step n ev f, rfl⟩
  | q, _ => ⟨q, rfl⟩

/-- Seal and Check with the key `k`. -/
def keyed {G RG} (mac : Bytes → Bytes → Comp Q R Bytes) (k : Bytes) : ∀ q : MacQ, M.Adv G RG q.Ans
  | .seal m => alone (hon (mac k m))
  | .check m tag => (fun t => decide (t = tag)) <$> alone (hon (mac k m))

end Sylvanite.Tok
