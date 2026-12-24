import Sylvanite.Spec.Final.Scheme
/-!
Honest servers with many keys, and the games against them: one-more unforgeability and POPRIV1.
Deviations from the published games are listed in the paper.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- What the adversary may ask, at any time and in any order. Keys are numbered by the calls of
`key`. -/
inductive Srv
  /-- A new key, from a fresh seed or from master secret `j` under a label. -/
  | key (src : Option (ℕ × Bytes))
  | corrupt (i : ℕ)
  | upkeep (i : ℕ)
  | eval (i : ℕ) (tag req : Bytes)
  /-- Direct evaluation. -/
  | value (i : ℕ) (tag input : Bytes)
  /-- Direct evaluation that only tells whether the output is `out`. -/
  | check (i : ℕ) (tag input out : Bytes)
  /-- An honest client and the server run a session in view; `shown` asks for its outputs. -/
  | session (i : ℕ) (tag : Bytes) (inputs : List Bytes) (shown : Bool)
  /-- An honest client starts a session, and the adversary carries its messages. It sees the
  verdict. These sessions are numbered by the calls of `start`. -/
  | start (i : ℕ) (tag : Bytes) (inputs : List Bytes)
  | finish (j : ℕ) (resp : Bytes)

/-- Answers. The list holds the leakage of the calls that ran. -/
abbrev Srv.Ans (Leak : Type) : Srv → Type
  | .key _ => List Leak × Option (Bytes × Bytes)
  | .corrupt _ => Option Bytes
  | .upkeep _ => List Leak × Option Bytes
  | .eval .. => List Leak × Option Bytes
  | .value .. => List Leak × Option Bytes
  | .check .. => List Leak × Bool
  | .session .. => List Leak × Option Bytes × Option Bytes × Option (List Bytes)
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Bool

def Srv.wKey : Srv → ℕ | .key _ => 1 | _ => 0
def Srv.wEval : Srv → ℕ | .eval .. => 1 | _ => 0
def Srv.wValue : Srv → ℕ | .value .. => 1 | _ => 0
def Srv.wCheck : Srv → ℕ | .check .. => 1 | _ => 0
def Srv.wUpkeep : Srv → ℕ | .upkeep _ => 1 | _ => 0
/-- Sessions of honest clients, of either kind. -/
def Srv.wSession : Srv → ℕ | .session .. => 1 | .start .. => 1 | _ => 0
def Srv.wFinish : Srv → ℕ | .finish .. => 1 | _ => 0

/-- A key number, a tag and a string. -/
abbrev Triple := ℕ × Bytes × Bytes

/-- What the winning conditions depend on. It is a function of the calls and their answers. -/
structure Book where
  keys : ℕ := 0
  corrupt : List ℕ := []
  /-- The requests answered so far, and those of honest clients. -/
  seen : List Triple := []
  /-- The number of new requests of the adversary that were answered, per key and tag. -/
  cnt : ℕ → Bytes → ℕ := fun _ _ => 0
  /-- The inputs whose outputs were asked for, whether or not the call returned them, and those that were tested. -/
  given : List Triple := []
  tested : List Triple := []

/-- An answered request counts unless it repeats an earlier one or is an honest client's. -/
def Book.answer (b : Book) (r : Triple) : Book :=
  if r ∈ b.seen then b else
  { b with
    seen := r :: b.seen
    cnt := fun i t => b.cnt i t + if (i, t) = (r.1, r.2.1) then 1 else 0 }

/-- The secret and public keys, the master secrets, the labels used, and the sessions that honest
clients have started. -/
structure Servers (SK St : Type) where
  keys : List (Option (SK × Bytes)) := []
  masters : Log ℕ fun _ => Bytes := []
  labels : List (ℕ × Bytes) := []
  sessions : List (Option St) := []

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

def note (b : Book) : ∀ q : Srv, q.Ans Leak → Book
  | .key _, _ => { b with keys := b.keys + 1 }
  | .corrupt i, _ => if i < b.keys then { b with corrupt := i :: b.corrupt } else b
  | .eval i t req, r => if r.2.isSome then b.answer (i, t, S.reqId req) else b
  | .value i t x, _ => { b with given := (i, t, x) :: b.given }
  | .check i t x _, _ => { b with tested := (i, t, x) :: b.tested }
  | .session i t xs shown, r =>
    { b with
      seen := r.2.1.toList.map (fun q => (i, t, S.reqId q)) ++ b.seen
      given := (if shown then xs.map (i, t, ·) else []) ++ b.given }
  | .start i t _, r => { b with seen := r.2.toList.map (fun q => (i, t, S.reqId q)) ++ b.seen }
  | _, _ => b

/-- One call, entered in the book. -/
def noted (q : Srv) (b : Book) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Book) :=
  (fun r => (r, S.note b q r)) <$> call q

/-! ### The real servers -/

abbrev Servers := Final.Servers S.SK S.St

/-- The seed of a new key. A label is used once per master secret. -/
noncomputable def newSeed : Option (ℕ × Bytes) → S.Servers → Comp Q R (Option Bytes × S.Servers)
  | none, s => (some ·, s) <$> Comp.coin S.seed
  | some (j, label), s => if (j, label) ∈ s.labels then pure (none, s) else do
    let (m, ms) ← Comp.coin (ro (fun _ => S.master) j s.masters)
    let seed ← S.derive m label
    pure (some seed, { s with masters := ms, labels := (j, label) :: s.labels })

/-- Validate and Blind. -/
def request (sk : S.SK) (pk tag : Bytes) (xs : List Bytes) :
    Comp Q R (List Leak × Option (Bytes × S.St)) := do
  let (l₀, ck) ← S.validate pk (some (S.ref sk))
  let some ck := ck | pure ([l₀], none)
  (fun r => ([l₀, r.1], r.2)) <$> S.blind ck tag xs

/-- Validate, Blind, BlindEvaluate, Finalize. -/
def session (sk : S.SK) (pk tag : Bytes) (xs : List Bytes) :
    Comp Q R (List Leak × Option Bytes × Option Bytes × Option (List Bytes)) := do
  let (l, o) ← S.request sk pk tag xs
  let some (req, st) := o | pure (l, none, none, none)
  let (l₂, resp) ← S.blindEval sk tag req
  let some resp := resp | pure (l ++ [l₂], some req, none, none)
  let ((l₃, out), _) ← S.finalize st resp
  pure (l ++ [l₂, l₃], some req, some resp, out)

/-- Runs `c` on key `i`, or returns `d` if there is none. -/
def onKey {β} (s : S.Servers) (i : ℕ) (d : β) (c : S.SK → Bytes → Comp Q R β) :
    Comp Q R (β × S.Servers) :=
  match s.keys[i]? with
  | some (some k) => (·, s) <$> c k.1 k.2
  | _ => pure (d, s)

noncomputable def servers : ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)
  | .key src, s => do
    let (seed, s) ← S.newSeed src s
    let some seed := seed | pure (([], none), { s with keys := s.keys ++ [none] })
    let (l, k) ← S.keyGen seed
    pure (([l], k.map fun k => (k.2, S.ref k.1)), { s with keys := s.keys ++ [k] })
  | .corrupt i, s => S.onKey s i none fun sk _ => pure (some (S.secret sk))
  | .upkeep i, s => S.onKey s i ([], none) fun sk _ => (fun r => ([r.1], r.2)) <$> S.upkeep sk
  | .eval i t req, s => S.onKey s i ([], none) fun sk _ =>
      (fun r => ([r.1], r.2)) <$> S.blindEval sk t req
  | .value i t x, s => S.onKey s i ([], none) fun sk _ =>
      (fun r => ([r.1], r.2)) <$> S.evaluate sk t x
  | .check i t x y, s => S.onKey s i ([], false) fun sk _ =>
      (fun r => ([r.1], r.2)) <$> S.verify sk t x y
  | .session i t xs shown, s => S.onKey s i ([], none, none, none) fun sk pk =>
      (fun r => (r.1, r.2.1, r.2.2.1, if shown then r.2.2.2 else none)) <$> S.session sk pk t xs
  | .start i t xs, s => do
    let ((l, o), s) ← S.onKey s i ([], none) fun sk pk => S.request sk pk t xs
    pure ((l, o.map Prod.fst), { s with sessions := s.sessions ++ [o.map Prod.snd] })
  | .finish j resp, s =>
    match s.sessions[j]? with
    | some (some st) => (fun o => (([o.1.1], o.1.2.isSome),
        { s with sessions := s.sessions.set j (some o.2) })) <$> S.finalize st resp
    | _ => pure (([], false), s)

/-- The output of `A` against the real servers. -/
noncomputable def real (A : M.Adv Srv (Srv.Ans Leak) α) : PMF α :=
  M.run (Prod.fst <$> serve S.servers A {})

/-! ### One-more unforgeability, per key and tag -/

/-- A key number, a tag, and pairs of input and output. -/
abbrev Forgery := ℕ × Bytes × List (Bytes × Bytes)

/-- The key is not corrupt, and there is one more distinct input than the answered requests
allow, none of them `given`. -/
def OneMore (b : Book) (f : Forgery) : Prop :=
  f.1 ∉ b.corrupt ∧ f.2.2.length = b.cnt f.1 f.2.1 * S.nOut + 1 ∧ (f.2.2.map Prod.fst).Nodup ∧
    ∀ io ∈ f.2.2, (f.1, f.2.1, io.1) ∉ b.given

open Classical in
noncomputable def omu (A : M.Adv Srv (Srv.Ans Leak) Forgery) : M.Adv Srv (Srv.Ans Leak) Bool := do
  let (f, b) ← wrap S.noted A {}
  if S.OneMore b f then
    every (f.2.2.map fun io => Prod.snd <$> call (RG := Srv.Ans Leak) (.check f.1 f.2.1 io.1 io.2))
  else pure false

noncomputable def omuAdv (A : M.Adv Srv (Srv.Ans Leak) Forgery) : ℝ≥0∞ := S.real (S.omu A) true

/-! ### POPRIV1 -/

/-- The servers' oracles, `corrupt` among them, and a pair of honest sessions. -/
inductive Pop1
  | srv (q : Srv)
  | trans (i : ℕ) (tag : Bytes) (x₀ x₁ : List Bytes)

/-- The leakage, request and response of one session. -/
abbrev Seen (Leak : Type) := List Leak × Option Bytes × Option Bytes

abbrev Pop1.Ans (Leak : Type) : Pop1 → Type
  | .srv q => q.Ans Leak
  | .trans .. => Option (Seen Leak × Seen Leak × Option (List Bytes × List Bytes))

/-- Both outputs, in the order of the inputs, if both exist. `y` belongs to `x_b`. -/
def inOrder (b : Bool) (y y' : Option (List Bytes)) : Option (List Bytes × List Bytes) :=
  y.bind fun y => y'.map fun y' => if b then (y', y) else (y, y')

/-- The first session shown is that of `x_b`. -/
def trans (b : Bool) : ∀ q : Pop1, Unit → M.Adv Srv (Srv.Ans Leak) (Pop1.Ans Leak q × Unit)
  | .srv q, u => (·, u) <$> call q
  | .trans i t x₀ x₁, u => if ¬ SameLengths x₀ x₁ then pure (none, u) else do
    let r ← call (RG := Srv.Ans Leak) (.session i t (if b then x₁ else x₀) true)
    let r' ← call (RG := Srv.Ans Leak) (.session i t (if b then x₀ else x₁) true)
    pure (some ((r.1, r.2.1, r.2.2.1), (r'.1, r'.2.1, r'.2.2.1), inOrder b r.2.2.2 r'.2.2.2), u)

noncomputable def popriv1Adv (A : M.Adv Pop1 (Pop1.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (S.real (Prod.fst <$> wrap (trans false) A ())) (S.real (Prod.fst <$> wrap (trans true) A ()))

end Scheme
end Sylvanite.Final
