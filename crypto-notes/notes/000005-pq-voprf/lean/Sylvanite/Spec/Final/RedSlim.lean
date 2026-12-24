import Sylvanite.Spec.Final.RedForger
import Sylvanite.Spec.Final.QuantumSim
/-!
From any POPRF adversary to one that makes its keys first and then calls only `corrupt`, `upkeep`,
`eval` and `value`, and from a simulator for such adversaries to a simulator for all.
-/
namespace Sylvanite.Final
open Model
namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}
  (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

/-- The answer to a call of `key`. -/
abbrev Given (Leak : Type) := List Leak × Option (Bytes × Bytes)

structure Slim where
  /-- The public key and reference of each key that the adversary has been given. -/
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  sessions : List (Option X.St) := []
  /-- The simulated requests with their responses. -/
  replies : List (Triple × Bytes) := []

variable {S X}
def Slim.key (s : S.Slim X) (i : ℕ) : Option (Bytes × Bytes) := s.live.getD i none

def Slim.give (made : List (Given Leak)) (src : Option (ℕ × Bytes)) (s : S.Slim X) :
    Given Leak × S.Slim X :=
  let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
  (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
variable (S X)

/-- A simulated request, with the response that the server would give. -/
def slimRequest (i : ℕ) (t : Bytes) (lens : List ℕ) (k : Bytes × Bytes) (s : S.Slim X) :
    Comp Q R ((List Leak × Option (Bytes × X.St × Bytes)) × S.Slim X) := do
  let (l₀, ck) ← S.validate k.1 (some k.2)
  let some ck := ck | pure (([l₀], none), s)
  let (l₁, o) ← X.start ck t lens
  let some (req, st) := o | pure (([l₀, l₁], none), s)
  let resp ← E.reply st
  pure (([l₀, l₁], some (req, st, resp)),
    { s with replies := ((i, t, S.reqId req), resp) :: s.replies })

/-- A simulated session up to the verdict. -/
def slimSession (i : ℕ) (t : Bytes) (lens : List ℕ) (k : Bytes × Bytes) (s : S.Slim X) :
    Comp Q R ((List Leak × Option Bytes × Option Bytes × Bool) × S.Slim X) := do
  let ((l, o), s) ← S.slimRequest X E i t lens k s
  let some (req, st, resp) := o | pure ((l, none, none, false), s)
  let (l₂, resp) ← E.again k.1 t req resp
  let some resp := resp | pure ((l ++ [l₂], some req, none, false), s)
  let ((l₃, d), _) ← X.finish st resp
  pure ((l ++ [l₂, l₃], some req, some resp, d.isSome), s)

def slimStart (i : ℕ) (t : Bytes) (lens : List ℕ) (s : S.Slim X) :
    Comp Q R ((List Leak × Option Bytes) × S.Slim X) :=
  (fun o => ((o.1.1, o.1.2.map Prod.fst),
      { o.2 with sessions := o.2.sessions ++ [o.1.2.map fun a => a.2.1] })) <$>
    (s.key i).elim (pure (([], none), s)) fun k => S.slimRequest X E i t lens k s

def slimFinish (j : ℕ) (resp : Bytes) (s : S.Slim X) : Comp Q R ((List Leak × Bool) × S.Slim X) :=
  match s.sessions[j]? with
  | some (some st) => (fun o => (([o.1.1], o.1.2.isSome),
      { s with sessions := s.sessions.set j (some o.2) })) <$> X.finish st resp
  | _ => pure (([], false), s)

def srv (q : Srv) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak) := call (RG := Srv.Ans Leak) q

def values (i : ℕ) (t : Bytes) : List Bytes → M.Adv Srv (Srv.Ans Leak) (List (Option Bytes))
  | [] => pure []
  | x :: xs => do let y ← srv (.value i t x); (y.2 :: ·) <$> values i t xs

def slimCall (made : List (Given Leak)) : ∀ q : Srv, S.Slim X →
    M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × S.Slim X)
  | .key src, s => pure (s.give made src)
  | .corrupt i, s => if i < s.live.length then
      (fun r => ((s.key i).bind fun _ => r, s)) <$> srv (.corrupt i) else pure (none, s)
  | .upkeep i, s => (s.key i).elim (pure (([], none), s)) fun _ => (·, s) <$> srv (.upkeep i)
  | .eval i t req, s => (s.key i).elim (pure (([], none), s)) fun k =>
    (s.replies.lookup (i, t, S.reqId req)).elim ((·, s) <$> srv (.eval i t req)) fun resp =>
      (fun r => (([r.1], r.2), s)) <$> alone (hon (E.again k.1 t req resp))
  | .value i t x, s => (s.key i).elim (pure (([], none), s)) fun _ => (·, s) <$> srv (.value i t x)
  | .check i t x y, s => (s.key i).elim (pure (([], false), s)) fun k => do
    let v := decide ((← srv (.value i t x)).2 = some y)
    (fun l => (([l], v), s)) <$> alone (hon (L.verdict k.2 t x.length y.length v))
  | .session i t xs shown, s => (s.key i).elim (pure (([], none, none, none), s)) fun k => do
    let ((l, req, resp, ok), s) ← alone (hon (S.slimSession X E i t (xs.map List.length) k s))
    if !ok then pure ((l, req, resp, none), s) else
    (fun ys => ((l, req, resp, if ys.all Option.isSome && shown then some (ys.map (·.getD []))
      else none), s)) <$> values i t xs
  | .start i t xs, s => alone (hon (S.slimStart X E i t (xs.map List.length) s))
  | .finish j resp, s => alone (hon (S.slimFinish X j resp s))

/-- `u` keys from fresh seeds. -/
def newKeys : ℕ → M.Adv Srv (Srv.Ans Leak) (List (Given Leak))
  | 0 => pure []
  | u + 1 => do let ks ← newKeys u; (fun r => ks ++ [r]) <$> srv (.key none)

def slimRest (A : M.Adv Srv (Srv.Ans Leak) α) (made : List (Given Leak)) :
    M.Adv Srv (Srv.Ans Leak) α := Prod.fst <$> wrap (S.slimCall L X E made) A {}

/-- The slim form of an adversary that asks for at most `u` keys. -/
def slim (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) : M.Adv Srv (Srv.Ans Leak) α :=
  newKeys u >>= S.slimRest L X E A

/-- The calls that a slim adversary does not make once it has its keys. -/
def _root_.Sylvanite.Final.Srv.wFat : Srv → ℕ
  | .corrupt _ | .upkeep _ | .eval .. | .value .. => 0
  | _ => 1

/-! ### The simulator -/

/-- Programs that call a simulator. -/
abbrev Front (R : Q → Type) (Leak : Type) := Comp (Q ⊕ SimQ) (SumR R (SimQ.Ans Leak))

def inner (q : SimQ) : Front R Leak (q.Ans Leak) :=
  Comp.ask (Q := Q ⊕ SimQ) (R := SumR R (SimQ.Ans Leak)) (.inr q)

/-- An honest program whose hash queries go to the simulator. -/
def hashed {β} (c : Comp Q R β) : Front R Leak β :=
  c.subst fun q => Comp.ask (Q := Q ⊕ SimQ) (R := SumR R (SimQ.Ans Leak)) (.inl q)

def permits (i : ℕ) (t : Bytes) : List ℕ → Front R Leak Bool
  | [] => pure true
  | n :: ns => do let y ← inner (.permit i t n); (y.2 && ·) <$> permits i t ns

def innerKeys : ℕ → Front R Leak (List (Given Leak))
  | 0 => pure []
  | u + 1 => do let ks ← innerKeys u; (fun r => ks ++ [r]) <$> inner (.key none)

/-- The state of `slim`, and the response to the simulated request that is being repeated. -/
abbrev Outer := S.Slim X × Option Bytes

def front (made : List (Given Leak)) : ∀ q : Q ⊕ SimQ, S.Outer X →
    Front R Leak (SumR R (SimQ.Ans Leak) q × S.Outer X)
  | .inl q, s => (·, s) <$> Comp.ask (Q := Q ⊕ SimQ) (R := SumR R (SimQ.Ans Leak)) (.inl q)
  | .inr (.key src), s => pure (Prod.map id (·, s.2) (s.1.give made src))
  | .inr (.corrupt i), s => if i < s.1.live.length then
      (fun r => ((s.1.key i).bind fun _ => r, s)) <$> inner (.corrupt i) else pure (none, s)
  | .inr (.upkeep i), s =>
      (s.1.key i).elim (pure (([], none), s)) fun _ => (·, s) <$> inner (.upkeep i)
  | .inr (.accept i t req), s => (s.1.key i).elim (pure (([], false), s)) fun k =>
    (s.1.replies.lookup (i, t, S.reqId req)).elim ((·, s.1, none) <$> inner (.accept i t req))
      fun resp => (fun r => (([r.1], r.2.isSome), s.1, r.2)) <$> hashed (E.again k.1 t req resp)
  | .inr (.respond i t req), s => s.2.elim ((·, s) <$> inner (.respond i t req)) fun r => pure (r, s)
  | .inr (.permit i t n), s =>
      (s.1.key i).elim (pure (([], false), s)) fun _ => (·, s) <$> inner (.permit i t n)
  | .inr (.verdict i t n m b), s =>
      (s.1.key i).elim (pure ([], s)) fun k => (fun l => ([l], s)) <$> hashed (L.verdict k.2 t n m b)
  | .inr (.session i t lens), s => (s.1.key i).elim (pure (([], none, none, false), s)) fun k => do
    let ((l, req, resp, ok), s') ← hashed (S.slimSession X E i t lens k s.1)
    if !ok then pure ((l, req, resp, false), s', s.2) else
    (fun b => ((l, req, resp, b), s', s.2)) <$> permits i t lens
  | .inr (.start i t lens), s => Prod.map id (·, s.2) <$> hashed (S.slimStart X E i t lens s.1)
  | .inr (.finish j resp), s => Prod.map id (·, s.2) <$> hashed (S.slimFinish X j resp s.1)

/-- The keys, made at the first use. -/
def boot (u : ℕ) (made : Option (List (Given Leak))) : Front R Leak (List (Given Leak)) :=
  made.elim (innerKeys u) pure

/-- One call: the keys are made if they are not yet, then the call is answered. -/
def fronted (u : ℕ) (q : Q ⊕ SimQ) (s : Option (List (Given Leak)) × S.Outer X) :
    Front R Leak (SumR R (SimQ.Ans Leak) q × (Option (List (Given Leak)) × S.Outer X)) := do
  let made ← boot u s.1
  Prod.map id (some made, ·) <$> S.front L X E made q s.2

variable {Q' : Type} {R' : Q' → Type}

open Quantum in
theorem commutes_sim {M : Reg Q} (X₀ : QSim R R' M Leak) (K) {β} (c : Front R Leak β) (s) :
    Prog.Commutes (onLeft X₀.e K) (c.sim X₀.call s) := by
  induction c generalizing s with
  | pure a => exact .pure _
  | query q k ih => exact (X₀.call_local q s K).bind fun o => ih _ _
  | sample p k ih => exact .sample _ _ fun b => ih b s

open Quantum in
/-- The simulator for all adversaries with at most `u` keys, from one for slim adversaries. -/
def extend (u : ℕ) {M : Reg Q} (X₀ : QSim R R' M Leak) : QSim R R' M Leak :=
  { X₀ with
    σ := (Option (List (Given Leak)) × S.Outer X) × X₀.σ
    init := ((none, {}, none), X₀.init)
    corrupt := fun s => X₀.corrupt s.2
    wake := fun s => (boot u s.1.1).sim X₀.call s.2 >>= fun o =>
      (((some o.1, s.1.2), ·)) <$> X₀.wake o.2
    query := fun q s => (boot u s.1.1).sim X₀.call s.2 >>= fun o =>
      (((some o.1, s.1.2), ·)) <$> X₀.query q o.2
    call := fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (S.fronted L X E u q s.1).sim X₀.call s.2
    wake_local := fun _ K => (commutes_sim X₀ K ..).bind fun _ => (X₀.wake_local _ K).map _
    query_local := fun q _ K h => (commutes_sim X₀ K ..).bind fun _ => (X₀.query_local q _ K h).map _
    call_local := fun _ _ K => (commutes_sim X₀ K ..).map _ }

end Scheme
end Sylvanite.Final
