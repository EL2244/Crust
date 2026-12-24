import Refine.Freshet.Statement.Prepare.Forms
/-! # The processes of the game from Hello on, their calls of the crate, and the sessions that they serve -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padBytes)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut Scores)
open freshet.prepare

inductive Proc
  | idle | greeted (x : party.Greeted) | joined (x : party.Joined) | dealt (x : party.Dealt) | checked (x : party.Checked)
  | echoed (x : party.DealEchoed) | spared (x : party.Spared) | planned (x : party.PlanEchoed) | opened (x : party.Opened)
  | voter (T : table.Table) (h : holding.Holding) | gone
inductive Local
  | idle | greeted (x : Greeted) | joined (x : Joined) | dealt (x : Dealt) | checked (x : Checked) | echoed (x : DealEchoed)
  | spared (x : Spared) | planned (x : PlanEchoed) | opened (x : Prepare.Opened) | voter (T : Table) (h : Holding) | gone
def Proc.read : Proc → Local
  | idle => .idle | greeted x => .greeted (greetedOf x) | joined x => .joined (joinedOf x) | dealt x => .dealt (dealtOf x)
  | checked x => .checked (checkedOf x) | echoed x => .echoed (echoedOf x) | spared x => .spared (sparedOf x)
  | planned x => .planned (plannedOf x) | opened x => .opened (Prepare.openedOf x) | voter T h => .voter (tableOf T) (holdingOf h) | gone => .gone
inductive Ask
  | hello | join (h : ℕ) (lives : Slice U8) | deal (req : Slice U8) | take (i : Usize) (front parcel : Slice U8) | check
  | echoDeal (req : Slice U8) | spares (tags : Slice U8) | «show» (dealers : Slice U8) | echoPlan (req : Slice U8) | «open» (tags : Slice U8)
  | vouch (req : Slice U8) (columns : Strings) | notarize (M : Slice U8) | finalize (M b : Slice U8) | pass (final : Bool) (view : U64)
/-- The strings of both echoes, spares, show and open and the columns of a vouch have under 2^61 bytes, and messages under 2^60. -/
def Ask.Fits : Ask → Prop
  | .echoDeal x | .spares x | .show x | .echoPlan x | .open x => Short x.val
  | .vouch _ columns => ∀ c ∈ columns.val, Short c.val
  | .notarize M | .finalize M _ => M.val.length < 2 ^ 60
  | _ => True
/-- The strings of a reply with the string that the identity key signs, or a refusal, or none if the state does not offer the call. -/
abbrev Told := Option (Except Spec.Abort (List Bytes × Option Bytes))
/-- A call that returns a value goes on with f. A refusal leaves the process p. -/
def onward {α : Type} (p : Proc) (r : Result (core.result.Result α freshet.Abort)) (f : α → Result (Proc × Told)) : Result (Proc × Told) :=
  r >>= fun | .Ok y => f y | .Err e => ok (p, some (.error e))
def tell (p : Proc) (reply : List Bytes) : Result (Proc × Told) := ok (p, some (.ok (reply, none)))
section Run
variable [Ext] (grp : shape.Group) (sh : shape.Shape) (me : Usize) (seed : A64) (lasting : A32)
/-- The reply, and the string that FIPS 204 signs for the body. -/
def tellSigned (p : Proc) (reply : List Bytes) (body : alloc.vec.Vec U8) : Result (Proc × Told) :=
  grp.members.message me body.deref >>= fun m => ok (p, some (.ok (reply, some (Nilas.formatted [] (bytes m.val)))))
/-- One call of the crate. Each step of the preparation but take and show consumes its state, so its refusal ends the process. -/
def run : Proc → Ask → Result (Proc × Told)
  | .idle, .hello => onward .gone (party.hello grp me seed lasting) fun y => tell (.greeted y.1) [bytes y.2.val]
  | .greeted x, .join _ lives => onward .gone (x.join grp sh lives seed lasting) fun y => tellSigned grp me (.joined y.1) [bytes y.2.1.val] y.2.2
  | .joined x, .deal req => onward .gone (x.deal grp req seed lasting) fun y =>
      tell (.dealt y.1) (bytes y.2.front.val :: bytes y.2.back.val :: owned y.2.parcels.val)
  | .dealt x, .take i front pc => x.take grp i front pc >>= fun y => onward (.dealt y.2) (ok y.1) fun v => tell (.dealt y.2) [[byte v]]
  | .dealt x, .check => x.check >>= fun y => tell (.checked y.1) [bytes y.2.val]
  | .checked x, .echoDeal req => onward .gone (x.echo grp req) fun y => tell (.echoed y.1) [bytes y.2.val]
  | .echoed x, .spares tags => onward .gone (x.spares grp tags) fun y => tell (.spared y.1) (bytes y.2.1.val :: owned y.2.2.val)
  | .spared x, .show dealers => onward (.spared x) (party.Spared.«show» x grp dealers) fun y => tell (.spared x) [bytes y.val]
  | .spared x, .echoPlan req => onward .gone (x.echo grp req) fun y => tell (.planned y.1) [bytes y.2.val]
  | .planned x, .open tags => onward .gone (party.PlanEchoed.open x grp tags) fun y => tell (.opened y.1) [bytes y.2.val]
  | .opened x, .vouch req columns => onward .gone (x.vouch grp req columns seed lasting) fun y =>
      onward .gone (holding.Holding.load y.table y.holding) fun h => tellSigned grp me (.voter y.table h) [bytes y.table.bytes.val] y.body
  | .voter T h, .notarize M => h.notarize T M >>= fun y => onward (.voter T y.2) (ok y.1) fun vote =>
      vec ((bytes vote.val).take 32) >>= fun c => notarization.statement T.tab c.deref M >>= tellSigned grp me (.voter T y.2) [bytes vote.val]
  | .voter T h, .finalize M b => onward (.voter T h) (notarization.Claim.check grp.setting grp.members M b) fun o =>
      h.finalize T M o >>= fun y => onward (.voter T y.2) (ok y.1) fun vote => tell (.voter T y.2) [bytes vote.val]
  | .voter T h, .pass final view => (if final then h.pass_final T view else h.pass T view) >>= fun y =>
      onward (.voter T y.2) (ok y.1) fun _ => tell (.voter T y.2) []
  | p, _ => ok (p, none)
end Run

variable [Lock] {Y : Setting}
/-- The processes of the sessions, those that have greeted and wait, and the names of the sessions. -/
structure Hall (Y : Setting) (α : Type) where
  (proc : Fin Y.U → Party Y → α) (pool : List (Party Y × α)) (names : Fin Y.U → Option Bytes)
namespace Hall
variable {α : Type} (H : Hall Y α) (rd : α → Local) (idle gone : α) (κ : Fin Y.U) (l : Party Y)
/-- The process that serves a call. Hello starts one, and Join takes the waiting process h into a free place. -/
def enter : Ask → α
  | .hello => idle
  | .join h _ => if rd (H.proc κ l) = .idle then ((H.pool[h]?.filter (·.1 = l)).map (·.2)).getD gone else gone
  | _ => H.proc κ l
/-- A process that joins brings the name of its session, which no other session bears. -/
def Admits : Ask → Local → Prop
  | .join .., .joined y => (∀ κ' ≠ κ, H.names κ' ≠ some y.session.sid) ∧ ∀ x ∈ H.names κ, x = y.session.sid
  | _, _ => True
def put (p : α) : Hall Y α := { H with proc := update H.proc κ (update (H.proc κ) l p) }
/-- The hall after the call left the process p. -/
def leave (p : α) : Ask → Hall Y α
  | .hello => { H with pool := H.pool ++ [(l, p)] }
  | .join h _ => if rd (H.proc κ l) = .idle ∧ ∃ e ∈ H.pool[h]?, e.1 = l then
      let H' := { H with pool := H.pool.set h (l, gone) }
      match rd p with | .joined y => { H'.put κ l p with names := update H.names κ (some y.session.sid) } | _ => H'
    else H
  | _ => H.put κ l p
end Hall

end Refine.Freshet.Whole
