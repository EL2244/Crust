import Sylvanite.Spec.Traced.Says.Forms
import Sylvanite.Spec.Traced.PasswordsPorter
/-! What the calls of code/pw declassify: tags, verdicts, names and records sent to the store, and what the host declassifies. -/
open Aeneas.Std sylvanite_pw sylvanite_core.Shipped
namespace Sylvanite.Leak.Says.Pw
open Leak.Pw
noncomputable section
variable (p : Host) (h : p.Self)

/-! What the host's methods declassify. It is not bounded. -/
def rand (n : Usize) := pubs (p.d.1 h n)
def hard (c : stretch.Stretch) (salt y : Slice U8) := pubs (p.d.2.1 h c salt y)
def shape (kref : Slice U8) := pubs (p.d.2.2.1 h kref)
def blind (k : p.Key) (tag x : Slice U8) := pubs (p.d.2.2.2.1 h k tag x)
def finalize (s : p.State) (response : Slice U8) := pubs (p.d.2.2.2.2.1 h s response)
def evaluate (k : p.Secret) (tag request : Slice U8) := pubs (p.d.2.2.2.2.2.1 h k tag request)

/-! Labels in ASCII. -/
def HARDEN := (Array.make 6#usize [104#u8, 97#u8, 114#u8, 100#u8, 101#u8, 110#u8]).to_slice
def SALT := (Array.make 4#usize [115#u8, 97#u8, 108#u8, 116#u8]).to_slice
def DECOY := (Array.make 12#usize
  [100#u8, 101#u8, 99#u8, 111#u8, 121#u8, 32#u8, 104#u8, 97#u8, 110#u8, 100#u8, 108#u8, 101#u8]).to_slice
/-- `w` of the hash of a label and strings. -/
def hashed (label : Slice U8) (xs : List (Slice U8)) (n : Usize) (w : Bytes → Pubs) :=
  given (hashing.frame label) fun f => xs.foldr (fun x k f => given (f.put x) k) (fun f => given (f.hash n) w) f
abbrev first {α} (v : alloc.vec.Vec α) := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize
def good {α} (r : Res α) : Bool := match r with | .Ok _ => true | .Err _ => false

/-! The service. -/
section
variable (c : Cache) (t : Table) (keys : Slice (host.Named p.Secret)) (tag : Slice U8) (asks : Slice gate.Ask)

def plan (cache : c.Self) := each (fun (work, status, i) => gate.plan_loop.body p.inst c.inst h keys cache tag asks work status i)
  (fun (_, status, i) => if good status ∧ i < asks.len then given (asks.index_usize i) fun a =>
    givenSome (gate.find keys a.kref.deref) fun _ => shape p h a.kref.deref else []) (.new _, .Ok (), 0#usize)
def answers (work : Slice gate.Work) :=
  each (fun (h, all, fresh, valid, i) => gate.answers_loop.body p.inst keys tag asks work h all fresh valid i)
    (fun (h, _, _, valid, i) => if valid ∧ i < work.len then given (asks.index_usize i) fun a => given (work.index_usize i) fun w =>
      if w.seen.isSome then [] else given (keys.index_usize w.key) fun k => evaluate p h k.key tag a.request.deref else [])
    (h, .new _, .new _, true, 0#usize)
def serve (cache : c.Self) (rates : Array quota.Rate 2#usize) (tenant msg : Slice U8) (now : U64) (table : t.Self) :=
  givenOk (strings.take msg 32#usize) fun x => givenOk (strings.field8 x.2) fun y => givenOk (gate.requests y.1 y.2) fun asks =>
  givenOk (hashing.tag HARDEN tenant x.1) fun tag =>
    let a : quota.Allowance t.Self := ⟨table, rates, tag, now⟩
    plan p h c keys tag.deref asks.deref cache ++ givenOk (gate.plan p.inst c.inst h keys cache tag.deref asks.deref) fun work =>
    given (gate.unseen work.deref) fun n =>
    givenOk₂ (gate.spend (quota.Allowance.Insts.Sylvanite_pwGateBudget t.inst) a n false) fun _ a =>
    answers p h keys tag.deref asks.deref work.deref
end

/-! The web server. -/
section
variable (w : harden.Web p.Key)

/-- For each of `n` sessions, the tag between two calls of the host. -/
def start (x : Bytes) (r : harden.Record) (n : Usize) :=
  givenSome (gate.find w.keys.deref r.kref.deref) fun j => givenOk (hashing.tag HARDEN w.tenant.deref r.handle.deref) fun tag =>
  givenOk₂ (strings.put8 r.handle r.kref.deref) fun _ msg =>
  given (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) w.keys j) fun k =>
    each (fun (h, out, all, status, i) => session.ask_n_loop.body p.inst k tag.deref x.deref n h out all status i)
      (fun (h, _, _, status, i) => if good status ∧ i < n then shape p h k.kref.deref ++
        givenSome (p.inst.shape h k.kref.deref) fun _ => whole tag.val ++ blind p h k.key tag.deref x.deref else [])
      (h, msg, .new _, .Ok (), 0#usize)
def enrolment (handle : Bytes) (x : (Bytes → Pubs) → Pubs) := given (harden.blank w handle) fun r =>
  shape p h r.kref.deref ++ givenOk (session.enrolment p.inst h r.kref.deref) fun n => x fun x => start p h w x r n
def enrol (password : Slice U8) (keep : Option Bytes) :=
  (if keep.isSome then [] else rand p h 32#usize) ++ givenOk₂ (harden.or_random p.inst h keep 32#usize) fun _ h =>
  rand p h 32#usize ++ givenOk₂ (p.inst.rand h 32#usize) fun handle h => enrolment p h w handle (given (hashing.input password))
def rekey (o : harden.Opened) := enrolment p h w o.handle (o.stale.elim [])
def verify (account password : Slice U8) (record : Option (Slice U8)) :=
  hashed DECOY [w.decoy.deref, account] 32#usize fun handle => given (harden.blank w handle) fun decoy =>
  givenOk (harden.or_decoy record decoy) fun r => given (first w.keys) fun _ =>
  given (hashing.input password) fun x => start p h w x r 1#usize
end

/-- Whether the strings differ from `y₀`, up to the first that does. -/
def alike (y₀ : Bytes) : List Bytes → Pubs
  | [] => []
  | y :: ys => differ y.val y₀.val ++ if y.val = y₀.val then alike y₀ ys else []
/-- Finalize on each part of the response, and whether the outputs, one for each session, differ from the first. -/
def agree (sessions : alloc.vec.Vec (Option (session.Pending p.State))) (b : Slice U8) :=
  each (fun (h, sessions, out, pos, status, i) => session.finalize_loop.body p.inst b h sessions out pos status i)
    (fun (h, sessions, _, pos, status, i) => if good status ∧ i < sessions.len then
      given (session.claim sessions i) fun x => x.1.elim [] fun s => given (b.len - pos) fun left => if s.len ≤ left then
        given (pos + s.len) fun next =>
        given (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨pos, next⟩) (finalize p h s.state)
      else [] else []) (h, sessions, .new _, 0#usize, .Ok (), 0#usize) ++
  givenOk₂ (session.finalize p.inst h sessions b) fun (ys, pos) _ =>
    if pos = b.len then ys.val.head?.elim [] (alike · (ys.val.take sessions.length)) else []

section
variable (s : harden.Waiting p.State) (y : Slice U8)
/-- Argon2id, and `w` of the key that it gives. -/
def keyed (w : Bytes → p.Self → Pubs) :=
  hashed SALT [s.record.kref.deref, s.tag.deref] 32#usize (fun salt => hard p h s.record.stretch salt.deref y) ++
  givenOk₂ (envelope.rw p.inst h s.record.stretch s.record.kref.deref s.tag.deref s.x.deref y) w
def sealed := keyed p h s y fun _ h => rand p h 32#usize
/-- One comparison of the envelope's tag, after its first 64 bytes, with the whole MAC. -/
def opened := keyed p h s y fun key _ => let e := s.record.envelope.deref
  if e.len = envelope.ENVELOPE then given (alloc.slice.Slice.to_vec core.clone.CloneU8 HARDEN) fun label =>
    given (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) e ⟨64#usize⟩) fun body =>
    given (envelope.mac key.deref body (Array.make 2#usize [label, s.account]).to_slice) fun mac => differ mac.val (e.val.drop 64)
  else []

variable (response : Slice U8) (last : p.Self → Slice U8 → Pubs)
/-- harden.rs: `agree`, then the last step. -/
def finish := agree p h s.states response ++ givenOk₂ (session.agree p.inst h s.states response) fun y h => last h y.deref
/-- limit.rs: `agree` between two uses of the ledger, then the last step. -/
def limited (g : Ledger) (l : limit.Limit g.Self) := givenOk₂ (limit.reserve g.inst l 0#usize) fun _ l =>
  agree p h s.states response ++ given (session.agree p.inst h s.states response) fun x =>
  given (limit.bad x.1) fun bad => given (limit.settle g.inst l 0#usize bad) fun _ => whenOk x.1 fun y => last x.2 y.deref
end

/-! porter.rs -/
section
variable (g : Ledger) (l : limit.Limit g.Self) (f : Files) (files : f.Self) (w : harden.Web p.Key)

/-- The name that goes to the store, and `k` of the record. -/
def stored (account : Slice U8) (k : Option Bytes → Pubs) :=
  whole account.val ++ givenOk₂ (f.inst.get files account) fun r _ => k r
def test (account password : Slice U8) := stored f files account fun r => r.elim (verify p h w account password none) fun b =>
  givenOk (porter.stored b.deref) fun r => given (gate.find w.keys.deref r.kref.deref) fun known =>
    if known.isSome then verify p h w account password (some b.deref) else
    given (alloc.vec.from_elem core.clone.CloneU8 0#u8 envelope.ENVELOPE) fun zeros => given (first w.keys) fun k =>
    givenOk (harden.Record.bytes ⟨k.kref, r.handle, w.stretch, zeros⟩) fun b => verify p h w account password (some b.deref)
def begin (v : porter.Visit) := givenOk (porter.sized v) fun _ => givenOk₂ (ready.ready g.inst l 0#usize) fun _ _ =>
  match v with
  | .Enrol account password => stored f files account.deref fun r => if r.isSome then [] else enrol p h w password.deref none
  | .Check account password | .Change account password _ => test p h f files w account.deref password.deref
def renew (n : porter.Renewal) := givenOk₂ (ready.ready g.inst l 0#usize) fun _ _ =>
  n.handle.elim (enrol p h w n.password.deref (some n.secret)) fun handle => rekey p h w ⟨n.secret, n.account, handle, n.stale⟩
/-- After a check, the name and whether the record has changed; else the name and the new record. -/
def resume (e : porter.Errand p.State) (answer : Res Bytes) := givenOk (porter.heard answer) fun b =>
  match e with
  | .Check s record _ _ moves => limited p h s b.deref (opened p · s) g l ++
      given (limit.verified p.inst g.inst h l s moves b.deref) fun x => givenOk (porter.taken x.1) fun o =>
      record.elim [] fun old => stored f files o.account.deref (·.elim [] (differ ·.val old.val))
  | .Set s secret _ => limited p h s b.deref (sealed p · s) g l ++
      given (limit.enrolled p.inst g.inst h l s secret.deref b.deref) fun x => givenOk (porter.taken x.1) fun new =>
      whole s.account.val ++ whole new.val
def «local» (k : Drawer) (cell : k.Self) := givenOk₂ (k.inst.read cell) fun x _ => if x.isSome then [] else rand p h 32#usize
end

end
end Sylvanite.Leak.Says.Pw
