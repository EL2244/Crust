import Refine.RimeEarned.Statement.Calls
import RimeEarned.Statement.Credit
/-! # The translated calls keep the machine of credits

The processes of one party bear names of any type U, and a restart puts a new process under a name. The calls below are all
public calls of a process and of states that take a process to change it. The states that they take are any states that calls
made within the premises of Calls, so a state may come from another process, or twice, and each passed call of Open counts K attempts. That a state is used
once rests on Rust's moves, which no claim reads. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned Function Relation
open Fips204 (Bytes)
namespace Refine.RimeEarned
open _root_.RimeEarned (Credit.World Credit.Step)
variable [rime_earned.Ext] {U : Type}

/-- The processes, and under each gid the credit of each process and account as the machine of credits keeps it, the attempts that
passed Open and the responses that were paid. -/
structure World (U : Type) where (proc : U → process.Process) (credit : Bytes → U × Bytes → ℕ) (att res : Bytes → ℕ)
namespace World
variable (w : World U) (u : U) (y : process.Process)
/-- The process u is now y. -/
def put : World U := { w with proc := update w.proc u y }
/-- The acts of the machine under the key and the row of the state n, for the account c. -/
def earn (n : Name) (c : Bytes) : World U := { w with
  credit := update w.credit n.gid (update (w.credit n.gid) (u, c) (min n.ρ.C (w.credit n.gid (u, c) + n.ρ.K)))
  att := update w.att n.gid (w.att n.gid + n.ρ.K) }
def pay (n : Name) (c : Bytes) (count : ℕ) : World U := { w with
  credit := update w.credit n.gid (update (w.credit n.gid) (u, c) (w.credit n.gid (u, c) - count * n.ρ.D))
  res := update w.res n.gid (w.res n.gid + count) }
/-- All credits of the process u are lost. -/
def lose : World U := { w with credit := fun gid x => if x.1 = u then 0 else w.credit gid x }
/-- The books under the name n as a point of the machine, with no copy. -/
def books (n : Bytes) : Credit.World Unit (U × Bytes) := ⟨fun x => w.credit n x.2, fun _ => w.att n, fun _ => w.res n, 0⟩
end World
/-- The first value if the call passed, and else the second. -/
def passed {α ε β : Type} : core.result.Result α ε → β → β → β | .Ok _, a, _ => a | .Err _, _, b => b
/-- One call at the process u. Each name of a key has the one row that rowOf gives, and a process holds fewer than 2^30 accounts
and keys before it takes one more. -/
inductive Call (S : States) (rowOf : Bytes → Row) : World U → World U → Prop
  | new (w u machine label y) : process.Process.new machine label = ok y → Call S rowOf w ((w.lose u).put u y)
  | «admit» (w u account y) : (w.proc u).accounts.length < 2 ^ 30 → (w.proc u).admit account = ok y → Call S rowOf w (w.put u y)
  | takeUp (w u x a date b y) : IsSigner x a → a.g.ρ = rowOf a.g.gid → (w.proc u).keys.length < 2 ^ 30 →
      (w.proc u).take_up x date = ok (b, y) → Call S rowOf w (w.put u y)
  | commit (w u account fresh b r y) : session.Process.commit (w.proc u) account fresh b = ok (r, y) → Call S rowOf w (w.put u y)
  | «open» (w u s d account f F set b r y) : S.committed s d → d.owner.ρ = rowOf d.owner.gid → S.file f F →
      session.Committed.open s (w.proc u) account f set b = ok (r, y) →
      Call S rowOf w ((passed r (w.earn u d.owner (bytes account.val)) w).put u y)
  | respond (w u s d account) (b : Slice U8) (r y) : S.flagged s d → d.owner.ρ = rowOf d.owner.gid →
      session.Flagged.respond s (w.proc u) account b = ok (r, y) →
      Call S rowOf w ((passed r (w.pay u d.owner (bytes account.val) ((b.length - 73) / 2)) w).put u y)
/-- From new processes on, the processes show the credits that these acts give. Under each gid the machine reaches the books with no
copy, so D times the responses are at most the opened attempts, and each further call is a run of the machine from these books to
the next, so its charge is covered. The machine does not read the cap. -/
def CreditClaim (S : States) : Prop := ∀ (U : Type) (rowOf : Bytes → Row) (start : U → process.Process) (w : World U),
  (∀ u, ∃ machine label, process.Process.new machine label = ok (start u)) → ReflTransGen (Call S rowOf) ⟨start, 0, 0, 0⟩ w →
  ∀ gid : Array U8 64#usize, let n := bytes gid.val; let ρ := rowOf n; let Runs := ReflTransGen (Credit.Step ρ.K ⟨ρ.D, ρ.C, 4⟩)
    (∀ u account, (w.proc u).credit gid account ⦃ (·.val = w.credit n (u, bytes account.val)) ⦄) ∧
    Runs ⟨0, 0, 0, 0⟩ (w.books n) ∧ ρ.D * w.res n ≤ w.att n ∧ ∀ w', Call S rowOf w w' → Runs (w.books n) (w'.books n)
/-- In the specification, Sign leaves a state that has given no response. A reply to Respond holds the responses to
(length - 73) / 2 flagged attempts (on a fixed set, the fit bits and the responses that fit), which it erases, and a state gives four responses at most. -/
def Once : Prop := (∀ φ p account (v : Revealed) b f reply, (v.sign φ p account b).1 = .next f reply → f.given = 0) ∧
  ∀ φ p account (f f' : Flagged) b reply, (f.respond φ p account b).1 = .next f' reply →
    ∃ l : List ℕ, l.Nodup ∧ l.length = (b.length - 73) / 2 ∧ f'.given = f.given + l.length ∧ f'.given ≤ 4 ∧
      (∃ x ∈ p.key f.owner.gid, x.a.responses φ f.set f.vw f.Z (l.map fun j => (j, (f.ready j).getD default)) = some (reply.drop 16)) ∧
      ∀ j, (j ∈ l → (f.ready j).isSome ∧ f'.ready j = none) ∧ (j ∉ l → f'.ready j = f.ready j)
end Refine.RimeEarned
