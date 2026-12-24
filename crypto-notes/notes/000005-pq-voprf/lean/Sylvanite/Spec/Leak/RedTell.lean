import Sylvanite.Spec.Final.RedSlim
/-!
An adversary that expects more leakage than the servers give, completing it from the leakage of
KeyGen and from public values; and the simulator that does the same. It is used on slim adversaries only
(Spec/Final/RedSlim.lean), for whose remaining call, `eval`, the leakage is the constant `other`.
-/
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type}

variable (Q R Leak Leak') in
/-- How leakage is completed. `look` runs before a direct evaluation, on the key reference, the
tag and the length of the input. -/
structure Retell where
  Γ : Type
  key : Leak → Leak'
  /-- From what KeyGen showed. -/
  upkeep : Leak → Leak'
  other : Leak'
  look : (ref tag : Bytes) → ℕ → Comp Q R Γ
  value : Γ → (defined : Bool) → Leak'

namespace Retell
variable (ρ : Retell Q R Leak Leak') {M : Model Q R} {α : Type}

/-- The answers to the calls of `key`. -/
abbrev Keys (Leak : Type) := List (Given Leak)

def given (r : Given Leak) : Given Leak' := (r.1.map ρ.key, r.2)
def kept (s : Keys Leak) (i : ℕ) (l : List Leak) : List Leak' :=
  List.zipWith (fun a _ => ρ.upkeep a) (s.getD i ([], none)).1 l
def rest (l : List Leak) : List Leak' := l.map fun _ => ρ.other
def looked (s : Keys Leak) (i : ℕ) (t : Bytes) (n : ℕ) : Comp Q R (Option ρ.Γ) :=
  (s.getD i ([], none)).2.elim (pure none) fun k => some <$> ρ.look k.2 t n
def valued (γ : Option ρ.Γ) (l : List Leak) (b : Bool) : List Leak' :=
  l.map fun _ => γ.elim ρ.other (ρ.value · b)

def step : ∀ q : Srv, Keys Leak → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak' × Keys Leak)
  | .key src, s => (fun r => (ρ.given r, s ++ [r])) <$> srv (.key src)
  | .corrupt i, s => (·, s) <$> srv (.corrupt i)
  | .upkeep i, s => (fun r => ((ρ.kept s i r.1, r.2), s)) <$> srv (.upkeep i)
  | .value i t x, s => alone (hon (ρ.looked s i t x.length)) >>= fun γ =>
      (fun r => ((ρ.valued γ r.1 r.2.isSome, r.2), s)) <$> srv (.value i t x)
  | .check i t x y, s => alone (hon (ρ.looked s i t x.length)) >>= fun _ =>
      (fun r => ((ρ.rest r.1, r.2), s)) <$> srv (.check i t x y)
  | .eval i t req, s => (fun r => ((ρ.rest r.1, r.2), s)) <$> srv (.eval i t req)
  | .session i t xs b, s => (fun r => ((ρ.rest r.1, r.2), s)) <$> srv (.session i t xs b)
  | .start i t xs, s => (fun r => ((ρ.rest r.1, r.2), s)) <$> srv (.start i t xs)
  | .finish j resp, s => (fun r => ((ρ.rest r.1, r.2), s)) <$> srv (.finish j resp)

/-- The adversary `A`, once the keys `s` have been made. -/
def tell (s : Keys Leak) (A : M.Adv Srv (Srv.Ans Leak') α) : M.Adv Srv (Srv.Ans Leak) α :=
  Prod.fst <$> wrap ρ.step A s

/-- What is left of an adversary that makes its keys first. -/
def after (A : Keys Leak' → M.Adv Srv (Srv.Ans Leak') α) (s : Keys Leak) :
    M.Adv Srv (Srv.Ans Leak) α := ρ.tell s (A (s.map ρ.given))

/-- The calls of the game, in terms of the calls of a simulator with less leakage. -/
def front : ∀ q : Q ⊕ SimQ, Keys Leak → Front R Leak (SumR R (SimQ.Ans Leak') q × Keys Leak)
  | .inl q, s => (·, s) <$> Comp.ask (Q := Q ⊕ SimQ) (R := SumR R (SimQ.Ans Leak)) (.inl q)
  | .inr (.key src), s => (fun r => (ρ.given r, s ++ [r])) <$> inner (.key src)
  | .inr (.corrupt i), s => (·, s) <$> inner (.corrupt i)
  | .inr (.respond i t r), s => (·, s) <$> inner (.respond i t r)
  | .inr (.upkeep i), s => (fun r => ((ρ.kept s i r.1, r.2), s)) <$> inner (.upkeep i)
  | .inr (.permit i t n), s => hashed (ρ.looked s i t n) >>= fun γ =>
      (fun r => ((ρ.valued γ r.1 r.2, r.2), s)) <$> inner (.permit i t n)
  | .inr (.verdict i t n m b), s => (fun r => (ρ.rest r, s)) <$> inner (.verdict i t n m b)
  | .inr (.accept i t r), s => (fun r => ((ρ.rest r.1, r.2), s)) <$> inner (.accept i t r)
  | .inr (.session i t l), s => (fun r => ((ρ.rest r.1, r.2), s)) <$> inner (.session i t l)
  | .inr (.start i t l), s => (fun r => ((ρ.rest r.1, r.2), s)) <$> inner (.start i t l)
  | .inr (.finish j r), s => (fun r => ((ρ.rest r.1, r.2), s)) <$> inner (.finish j r)

variable {Q' : Type} {R' : Q' → Type}

open Quantum in
/-- The simulator with the completed leakage. -/
def sim {M : Reg Q} (X : QSim R R' M Leak) : QSim R R' M Leak' :=
  { X with
    σ := Keys Leak × X.σ
    init := ([], X.init)
    corrupt := fun s => X.corrupt s.2
    wake := fun s => (s.1, ·) <$> X.wake s.2
    query := fun q s => (s.1, ·) <$> X.query q s.2
    call := fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (ρ.front q s.1).sim X.call s.2
    wake_local := fun _ K => (X.wake_local _ K).map _
    query_local := fun q _ K h => (X.query_local q _ K h).map _
    call_local := fun _ _ K => (commutes_sim X K ..).map _ }

end Retell
end Sylvanite.Final
