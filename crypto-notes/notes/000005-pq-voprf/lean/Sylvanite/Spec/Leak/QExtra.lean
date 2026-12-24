import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Spec.Final.RedSlim
/-! Quantum simulators for `S.addLeak E`. -/
namespace Sylvanite.Final
open Model Scheme Tell Quantum
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type}
  (E : View → Comp Q R (Leak → Leak'))

/-- `Simulator.addLeak`, as a program in front of the simulator. -/
def telling : ∀ q : Q ⊕ SimQ, Srvs → Front R Leak (SumR R (SimQ.Ans Leak') q × Srvs)
  | .inl q, s => (·, s) <$> hashed (Comp.ask q)
  | .inr (.corrupt i), s => (·, s) <$> inner (.corrupt i)
  | .inr (.respond i t r), s => (·, s) <$> inner (.respond i t r)
  | .inr (.accept i t r), s => do
    let fs ← hashed ([.request (s.key i).1 t r].mapM E)
    (fun o => ((fill fs o.1, o.2), s)) <$> inner (.accept i t r)
  | .inr (.key src), s => do
    let r ← inner (.key src)
    (fun fs => ((fill fs r.1, r.2), s.1 ++ [r.2], s.2)) <$> hashed ([.keyGen].mapM E)
  | .inr (.upkeep i), s => do
    let r ← inner (.upkeep i)
    (fun fs => ((fill fs r.1, r.2), s)) <$> hashed ([.upkeep (s.key i).1 (s.key i).2].mapM E)
  | .inr (.permit i t n), s => do
    let r ← inner (.permit i t n)
    (fun fs => ((fill fs r.1, r.2), s)) <$> hashed ([.value t.length n].mapM E)
  | .inr (.verdict i t n m b), s => do
    let r ← inner (.verdict i t n m b)
    (fun fs => (fill fs r, s)) <$> hashed ([.check t.length n m].mapM E)
  | .inr (.session i t l), s => do
    let r ← inner (.session i t l)
    (fun fs => ((fill fs r.1, r.2), s)) <$> hashed ((session s i t l r.2.1 r.2.2.1).mapM E)
  | .inr (.start i t l), s => do
    let r ← inner (.start i t l)
    (fun fs => ((fill fs r.1, r.2), s.1, started t l r.2 s.2)) <$> hashed ((opening s i t l).mapM E)
  | .inr (.finish j resp), s => do
    let r ← inner (.finish j resp)
    (fun fs => ((fill fs r.1, r.2), s.1, closed j r.1 s.2)) <$> hashed ((closing j resp s.2).mapM E)

/-- The simulator that completes its leakage. -/
def QSim.addLeak {M : Reg Q} (X : QSim R R' M Leak) : QSim R R' M Leak' :=
  { X with
    σ := Srvs × X.σ
    init := (([], []), X.init)
    corrupt := fun s => X.corrupt s.2
    wake := fun s => (s.1, ·) <$> X.wake s.2
    query := fun q s => (s.1, ·) <$> X.query q s.2
    call := fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (telling E q s.1).sim X.call s.2
    wake_local := fun _ K => (X.wake_local _ K).map _
    query_local := fun q _ K h => (X.query_local q _ K h).map _
    call_local := fun _ _ K => (commutes_sim X K ..).map _ }

end Sylvanite.Final
