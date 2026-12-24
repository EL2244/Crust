import Sylvanite.Spec.Uc.QSim
import Sylvanite.Spec.Uc.QWrap
/-!
The program of `lifted` from Spec/Uc/QWrap over any way to run the POPRF simulator, with pieces for running it as a
quantum program. These are where a value of the ideal oracle is read, the simulator's register over the ideal oracle,
and the function that its queries read: its own table, and for the random function the points of the ideal oracle.
-/
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)

/-! ### The program of `lifted`, over any way `eng` to run the POPRF simulator -/
section
variable {M : Model Q R} {W : World Q R O} {ι : Type}
  (eng : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι × Purse O →
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι × Purse O)))

def withBook (s : ι × Purse O) (b : Book) : ι × Purse O := (s.1, { s.2 with book := b })

noncomputable def lowOn : ∀ q : Low, ι × Purse O → SimProg W (q.Ans Leak × (ι × Purse O))
  | .key src, s => (fun o => (o.1, withBook o.2 (S.note o.2.2.book (.key src) o.1))) <$>
      eng (.inr (.key src)) s
  | .corrupt i, s => eng (.inr (.corrupt i)) (withBook s (S.note s.2.book (.corrupt i) none))
  | .upkeep i, s => eng (.inr (.upkeep i)) s
  | .accept i t req, s => eng (.inr (.accept i t req)) s
  | .respond i t req, s => eng (.inr (.respond i t req)) (withBook s (s.2.book.answer (i, t, S.reqId req)))
  | .test p y, s => do
    let ((_, ok), s) ← eng (.inr (.permit p.1 p.2.1 p.2.2.length)) s
    let b := ok && decide (W.bytes (← peek s.2 p) = y)
    (fun o => (b, o.2)) <$> eng (.inr (.verdict p.1 p.2.1 p.2.2.length y.length b)) s
  | .hide p, s => pure ((), s.1,
      if p.1 ∈ s.2.book.corrupt then s.2 else { s.2 with hidden := p :: s.2.hidden })

noncomputable def coreOn (q : SimQ) (s : Core S × ι × Purse O) :
    SimProg W (q.Ans Leak × (Core S × ι × Purse O)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (core (M := M) K q s.1).sim (fun
    | .inl q, t => eng (.inl q) t
    | .inr q, t => lowOn (S := S) eng q t) s.2

noncomputable def permitsOn (i : ℕ) (t : Bytes) : List ℕ → ι × Purse O → SimProg W (ι × Purse O)
  | [], s => pure s
  | n :: ns, s => eng (.inr (.permit i t n)) s >>= fun o => permitsOn i t ns o.2

noncomputable def callOn : ∀ q : SimQ, Core S × ι × Purse O →
    SimProg W (q.Ans Leak × (Core S × ι × Purse O))
  | .permit i t n, s => (fun o => (o.1, s.1, o.2)) <$> eng (.inr (.permit i t n)) s.2
  | .verdict i t n m b, s => (fun o => (o.1, s.1, o.2)) <$> eng (.inr (.verdict i t n m b)) s.2
  | .finish j resp, s => do
    let (r, s) ← coreOn K eng (.finish j resp) s
    match r.2, s.1.sessions.lookup j with
    | some _, some e => (fun t => (r, s.1, t)) <$> permitsOn eng e.i e.tag (e.lens.take S.nOut) s.2
    | _, _ => pure (r, s)
  | q, s => coreOn K eng q s
end

/-! ### Reading the ideal oracle for a quantum POPRF simulator -/

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} (X : Final.QSim R R' M Leak)

/-- Where the value at `p` is read. -/
def site (b : Purse O) (p : Triple) : Point := if p ∈ b.hidden then spare p else (.own p.1, p.2)

open Classical in
/-- The register of `X`, over the ideal oracle. -/
@[reducible] noncomputable def regOf : Reg (Q ⊕ Point) where
  W := X.reg.W
  D := X.reg.D.toRight.biUnion fun p => {.inr (spare p), .inr (.own p.1, p.2)}
  init := X.reg.init

/-- The function that a query of `X` reads: the table `T`, and the points of the keys `cs`. -/
def shown (bytes : O → Bytes) (cs : List ℕ) (b : Purse O) (T : ∀ q : Q' ⊕ Triple, SimR R' q)
    (ω : ∀ x, XR R O x) : ∀ q, SimR R' q
  | .inl q => T (.inl q)
  | .inr p => if p.1 ∈ cs then some (bytes (ω (.inr (site b p)))) else none

end Sylvanite.Final.Uc.Wrap
