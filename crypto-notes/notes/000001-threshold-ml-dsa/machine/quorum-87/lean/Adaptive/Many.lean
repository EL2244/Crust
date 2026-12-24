import Adaptive.Stmt
import Model.PM.Sis
/-! Strong unforgeability, by a count of requests. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y Mat Sis advMLWE succSTM succSIS sisWide sisStd)

/-- A request: committee, task of the batch, nonces of its session, pk and t of the stored share, and the input with masks and items. -/
structure Req where
  d : Num
  (task nonces key inp : Bytes)
abbrev Reqs := List (Id × Req × Bytes)
variable {Q σ : Type} (m : Machine Q σ)
def Proc.req (P : Proc σ) (inp : Bytes) : Req :=
  ⟨P.who.1, P.task.inp, (((P.calls.find? (·.e = .first)).map (·.inp)).getD []).take (64 * (setOf P.task.inp).length), (P.task.msg.drop 1632).take 8736, inp⟩
/-- Party, request and M' of a call that begins a phase. -/
def begins (w : World σ) (c : Cmd Q) (w' : World σ) : Reqs :=
  match c with
  | .call h _ inp msg => if w'.begun.length = w.begun.length then [] else w.procs[h]?.toList.map fun P => (P.who, P.req inp.nat, msg.nat)
  | _ => []
/-- The game, with the list of these calls. -/
noncomputable def stepM (W : Num → Com) (s : World σ × Reqs) (c : Cmd Q) : Prog Q Y (Ans × World σ × Reqs) :=
  (step m W s.1 c).map fun r => (r.1, r.2, begins s.1 c r.2 ++ s.2)
noncomputable def stepMA := adaptive some (stepM m)
/-- All honest ones among enough holders to bind a request, T or more of them asked to approve, have begun x on M' under pk. -/
def Launched (s : State σ Reqs) (pk M : Bytes) (x : Req) : Prop := x.key.take 2592 = pk ∧ ∃ L, Quorum s.1 x.d (asked x.inp) L ∧
  L ⊆ holders x.task ∧ (holders x.task).length + (s.1 x.d).b ≤ 2 * L.length ∧ ∀ i ∈ L, Honest s.1 (x.d, i) → ((x.d, i), x, M) ∈ s.2.2
def Covers (s : State σ Reqs) (pk M : Bytes) (k : Nat) : Prop := ∃ l : List Req, l.Nodup ∧ k ≤ l.length ∧ ∀ x ∈ l, Launched s pk M x
/-- Public key, M' and signatures. -/
abbrev Many := Octets × Octets × List Octets
/-- The flag is set; or every session has a good party, the key was reported, ok holds, and the verifier takes each of the distinct signatures (on the empty M' it takes none). -/
noncomputable def wonM {τ : Type} (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (ok : Prop) (o : Many) (s : State σ τ) : Prog Q Y Bool :=
  if s.2.1.flag then .ret true
  else if ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born m o.1.nat ∧ o.2.2.Nodup ∧ ok then
    (o.2.2.mapM fun x => verify o.1.nat o.2.1.nat x.nat).map (·.all (· != some false))
  else .ret false
/-- At most l signatures, more than requests were launched; two signatures with one c̃. -/
def More (l : Nat) (o : Many) (s : State σ Reqs) : Prop := o.2.2.length ≤ l ∧ ¬ Covers s o.1.nat o.2.1.nat o.2.2.length
def Twin (o : Many) : Prop := ∃ a b, o.2.2 = [a, b] ∧ a.take 64 = b.take 64

structure RedM : Type 1 extends RedA where
  sis : Mat → List Fields.Fq → Dist Sis
def BoundsM (x : Rat) (B : RedM) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Bounds x (z.g * (34 / 25 * succSIS sisWide B.sis + z.n / 2 ^ 242)) B.toRedA z ν γ
def BelowS (x : Rat) (B : (Mat → List Fields.Fq → Dist Sis) × KemA) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Below x (z.g * (succSIS sisStd B.1 + (z.all 0 : Rat) ^ 2 / 2 ^ 512 + seeds (z.all 0) z.n) + checks z ν) B.2 z 0 γ
variable (code : Entry → Lang.Proc)
/-- k distinct signatures on M' need k requests. -/
def StrongA (red : (Num → Com) → AdvA (Cmd XQ) Many → Size → RedM) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  BoundsM (chance (stepMA (codeMachine code)) (W, start _, [])
    (fun o s => wonM (codeMachine code) Fips.verify (More (z.n + 1) o s) o s) A) (red W A z) z ν γ
/-- One signature needs one request, with the bound of SecureA. -/
def BoundA (red : (Num → Com) → AdvA (Cmd XQ) Many → Size → RedA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Bounds (chance (stepMA (codeMachine code)) (W, start _, []) (fun o s => wonM (codeMachine code) Fips.verify (More 1 o s) o s) A)
    0 (red W A z) z ν γ
/-- No two signatures on M' have one c̃. -/
def SingleA (red : (Num → Com) → AdvA (Cmd XQ) Many → Size → (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop := ∀ W A z ν γ,
  Within some W A z ν γ → BelowS (chance (stepMA (codeMachine code)) (W, start _, [])
    (fun o s => wonM (codeMachine code) Fips.verify (Twin o) o s) A) (red W A z) z ν γ
end Threshold.Moulin
