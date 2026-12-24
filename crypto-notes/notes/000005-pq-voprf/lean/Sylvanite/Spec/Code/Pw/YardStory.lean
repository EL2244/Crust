import Sylvanite.Spec.Code.Pw.YardPlay
import Sylvanite.Spec.Code.Pw.WorksHarden
import Sylvanite.Spec.Passwords.YardStory
/-! The story of Spec/Passwords/YardStory, told by code/pw/src/porter.rs. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.YardStory
open Sylvanite.Pw HardenPlay YardPlay
open WebPlay (flaky ledger)
open AccountPlay (shelf nextV)
open HardenWorks (web)

structure Home where
  ledger : U64
  records : Bytes → Option Buf
  quota : Bytes → Array U64 2#usize
def Home.view (s : Home) : Yard.Home := ⟨s.ledger.val, fun a => (s.records a).map bV, mapTable_spec.view (s.quota, false)⟩
def Home.Wf (s : Home) : Prop := ∀ a, ∀ x ∈ s.records a, Small x.val
abbrev Tale (η : Type) := StateT Home (RunE η)

section
variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (rate : quota.Rate)
  (rates : Array quota.Rate 2#usize) (tenant : Bytes) (keys : List (Key SK)) (t : ℕ × ℕ)

def act (now : ℕ) (p : Entry η St) : Tale η (porter.Next St) := fun s => .mk fun h =>
  let d := Yard.holding (rateV rate) now s.ledger.val ⟨rateV rate, now, [], .works, .works, [], fun _ => none, [], false⟩
  (Code.value (p (h, []) ⟨(d.ledger.map (·.map u64), []), rate, u64 now⟩ ⟨.works, .works, s.records, false⟩)).map
    fun (a, h, l, r) => (((nextV a).mapError (·.getD .oprf)).map fun _ =>
      (a, { s with ledger := l.ledger.2.getLastD s.ledger, records := r.records }), h.1)

def answer (msg : Buf) : Tale η Buf := fun s => do
  let o ← .mk (Run.call fun h => harden.serve I mapCache mapTable h (vecOf (keys.map named)).deref (fun _ => none) rates
    (str tenant) msg.deref (u64 t.1) (s.quota, false))
  pure (← o.1.elim (throw .oprf) pure, { s with quota := o.2.2.1 })

def visit (first : Entry η St) : Tale η (porter.Next St) := do
  let .Send m job ← act rate t.2 first | throw .malformed
  let y ← answer I rates tenant keys t m
  act rate t.2 (porter.resume (flaky I) ledger shelf · · · job (.Ok y))

def story (t : ℕ → ℕ × ℕ) (account decoy pw pw' : Bytes) (old new : Login.Both K SK) (s : Home) : RunE η Prop :=
  let (a, b) : Key K × Key K := ((old.kref, old.pk), (new.kref, new.pk))
  let (x, y) : Key SK × Key SK := ((old.kref, old.sk), (new.kref, new.sk))
  let (w₁, w₂, w₃) := (web tenant [a] old.stretch decoy, web tenant [b, a] new.stretch decoy,
    web tenant [b] new.stretch decoy)
  let (u, p, p') := (buf account, buf pw, buf pw')
  StateT.run' (s := s) do
    let .Done (.Ok k) ← visit I rate rates tenant [x] (t 0) (State.visit I (.Enrol u p) w₁) | pure False
    let .Done (.Ok k₁) ← visit I rate rates tenant [x] (t 1) (State.visit I (.Check u p) w₁) | pure False
    let .Passed n ← visit I rate rates tenant [y, x] (t 2) (State.visit I (.Check u p) w₂) | pure False
    let .Done (.Ok k₃) ← visit I rate rates tenant [y, x] (t 3) (State.renew I n w₂) | pure False
    let moved := ((← get).view.records account).bind (Harden.Record.read.all · |>.toOption)
    let .Passed n' ← visit I rate rates tenant [y] (t 4) (State.visit I (.Change u p p') w₃) | pure False
    let .Done (.Ok k₅) ← visit I rate rates tenant [y] (t 5) (State.renew I n' w₃) | pure False
    let .Done (.Ok k₆) ← visit I rate rates tenant [y] (t 6) (State.visit I (.Check u p') w₃) | pure False
    let s' ← get
    pure ((∀ z ∈ [bV k₁, bV n.secret, bV k₃, bV n'.secret, bV k₅, bV k₆], z = bV k) ∧ (n.handle.map bV).isSome ∧
      n'.handle.map bV = none ∧ (∃ m ∈ moved, m.kref = new.kref ∧ m.stretch = new.stretch) ∧
      s'.view.ledger = max s.view.ledger (t 6).2 ∧ ∀ z ≠ account, s'.view.records z = s.view.records z)
end

end Sylvanite.Impl.Pw.YardStory
