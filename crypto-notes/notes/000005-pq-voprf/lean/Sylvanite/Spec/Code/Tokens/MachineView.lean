import Sylvanite.Spec.Code.Tokens.View
import Sylvanite.Spec.Math.Tokens.Lib
import Sylvanite.Gen.Tokens.Kind
import Sylvanite.Gen.Tokens.T.Accept
import Sylvanite.Gen.Tokens.T.Machine
/-! How the values of accept.rs and machine.rs are read as values of the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

abbrev RErr := error.TokenError
abbrev V := alloc.vec.Vec U8
def vV (v : V) : Bytes := bytesV v.val
@[simp] theorem vV_eq (v : V) : vV v = bytesV v.val := rfl
def vsV (l : List V) : List Bytes := l.map vV
def asV {n : Usize} (l : List (Array U8 n)) : List Bytes := l.map fun a => bytesV a.val

/-- The parameter digest that the code uses for a type. -/
noncomputable def pd (k : ℕ) : Bytes :=
  match (kind.parameters (U16.ofNatCore (k % 65536) (Nat.mod_lt _ (by decide)))).match with
  | .ok a => a.val.flatMap fun w => be 8 w.val
  | _ => []

noncomputable abbrev L : Lib := lib pd

def errV : RErr → Err
  | .Malformed => .malformed | .Unsupported => .unsupported | .Directory => .directory | .NoKey => .noKey
  | .Extensions => .extensions | .Challenge => .challenge | .Forged => .forged | .Spent => .spent
  | .Store => .store | .Budget => .budget | .Empty => .empty | .Refused => .refused | .Network => .network
  | .Oprf n => .oprf n.val

def credV (x : record.Held) : Cred Bytes Bytes := credOf (tokenV x.token, vV x.extensions, x.ends.val)
def cellV (x : accept.Cell) : Cell := ⟨vV x.info, vV x.extensions⟩

noncomputable def cfgV (c : accept.Config) : Config L where
  kind := kindV c.kind
  issuer := vV c.issuer
  base := vV c.base
  requestUrl := vV c.request_url
  keyBase := vV c.key_base
  origins := c.origins.map fun l => vsV l.val
  cells := c.cells.val.map cellV
  batch := c.batch.val
  window := c.window.val
  period := c.period.val
  failures := c.failures.val
  sealed := c.sealed

def memV (m : machine.Memory) : Memory := ⟨m.shown, vV m.loaded⟩
def planV (p : machine.Plan) : Plan :=
  ⟨p.op.val, p.now.val, p.cell.val, p.till.val, p.key.map entryV, vV p.url, bytesV p.digest.val, vV p.extensions⟩

def endV : machine.End → End Bytes Bytes
  | .Show x => .show (credV x)
  | .Count n => .count n.val
  | .Fail e => .fail (errV e)

def atV : machine.At → At L Bytes Bytes
  | .Idle => .idle
  | .DueRead p => .dueRead (planV p)
  | .List p o n => .list (planV p) (vV o) (vV n)
  | .DueSwap p => .dueSwap (planV p)
  | .TakeRead p => .takeRead (planV p)
  | .TakeSwap x => .takeSwap (credV x)
  | .KeyRead p e => .keyRead (planV p) (entryV e)
  | .KeyCheck p e o => .keyCheck (planV p) (entryV e) (vV o)
  | .KeyOld p e o => .keyOld (planV p) (entryV e) (vV o)
  | .KeyGet p e o => .keyGet (planV p) (entryV e) (vV o)
  | .KeyNew p e o k => .keyNew (planV p) (entryV e) (vV o) (vV k)
  | .KeySeal p e o k => .keySeal (planV p) (entryV e) (vV o) (vV k)
  | .KeySwap p e => .keySwap (planV p) (entryV e)
  | .BeginRead p e n => .beginRead (planV p) (entryV e) n.val
  | .BeginSwap p e n => .beginSwap (planV p) (entryV e) n.val
  | .Nonces p e => .nonces (planV p) (entryV e)
  | .Blind p e ns r => .blind (planV p) (entryV e) (asV ns.val) (vsV r.val)
  | .Post p e ns => .post (planV p) (entryV e) (asV ns.val)
  | .Finalize p e ns ys r i => .finalize (planV p) (entryV e) (asV ns.val) (asV ys.val) (vsV r.val) i.val
  | .AddRead p g => .addRead (planV p) (g.val.map credV)
  | .AddSwap p g => .addSwap (planV p) (g.val.map credV)
  | .RefundRead t e n => .refundRead t.val (endV e) n.val
  | .RefundSwap t e n => .refundSwap t.val (endV e) n.val
  | .ForgetRead => .forgetRead
  | .ForgetSwap => .forgetSwap

def actionV : machine.Action → BAction
  | .Read r => .read r.val
  | .Swap r o n => .swap r.val (vV o) (vV n)
  | .List => .list
  | .Get u l => .get (vV u) l.val
  | .Post u f b l => .post (vV u) f.val (vV b) l.val
  | .Random n => .random n.val
  | .Seal t => .seal (vV t)
  | .Check t u => .check (vV t) (vV u)
  | .Validate k p => .validate (vV k) (vV p)
  | .Load k s => .load (vV k) (vV s)
  | .Blind xs t => .blind (vsV xs.val) (vV t)
  | .Finalize r => .finalize (vV r)
  | .Header h => .header (vV h)
  | .Count n => .count n.val
  | .Fail e => .fail (errV e)

def eventV : machine.Event → BEvent
  | .Bytes b => .bytes (vV b)
  | .Flag b => .flag b
  | .Reply s m b => .reply s.val (vV m) (vV b)
  | .Outputs l => .outputs (asV l.val)
  | .Failed e => .failed (errV e)

end Sylvanite.Impl.Tok.Cl
