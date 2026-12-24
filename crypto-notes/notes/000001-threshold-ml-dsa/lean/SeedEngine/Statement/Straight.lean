import SeedEngine.Statement.Simulator

/-! # The engine on seeds: the calls of the simulator

The simulator acts on the side of the adversary only, and it calls the hash no more often than the honest parties do. One count
serves both worlds. It reads what a run shows of itself (the request, the view and the lists that were sent) and whether the party
stops. The engine makes exactly this many calls, and the simulator makes at most this many. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

/-- On each path, the result `a` and the number `n` of calls that `o` marks meet `P a n`. -/
def Counted {Q α : Type} {R : Q → Type} (o : Q → Bool) : Prog Q R α → (α → ℕ → Prop) → Prop
  | .ret a, P => P a 0
  | .draw _ k, P => ∀ b, Counted o (k b) P
  | .ask x k, P => ∀ r, Counted o (k r) fun a n => P a (n + (o x).toNat)

namespace Setting
variable {G : Setting} [G.Chosen]

/-- The call on the side of honest parties that a call of the environment holds. -/
def Call.user : G.Call → Option G.User
  | .store k l v y => some (.store k l v y)
  | .draw i => some (.draw i)
  | .start i x priv => some (.start i x priv)
  | .join i n _ entry => some (.give i n entry)
  | .reply i n _ entry => some (.give i n fun _ => entry)
  | .result i n => some (.result i n)
  | .peek i n late => some (.peek i n late)
  | _ => none

/-- What a run of the engine shows of itself. -/
def Run.mirror : G.Run → G.Mirror
  | .unused => .unused
  | .joining L => .joining ⟨L.req, L.view, L.sent, L.got⟩
  | .live L => .live ⟨L.req, L.view, L.sent, L.got⟩
  | _ => .over

/-- The calls of the hash with which `j` takes a string as the reply to the round after the view. There is none if it cannot read the
string or an own list does not stand. Else there is one for the chain, one for an opened coin, and one for each part of each tree. -/
def takes (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) : ℕ :=
  let r := v.len + 1
  match X.read P r e with
  | none => 0
  | some m =>
    if ∃ x, P.when x = r ∧ P.owner x = some j ∧ P.keep r m x ≠ sent x then 0 else
      1 + (if P.Linked ∧ (r = P.tied + 1 ∨ r = P.tied + 3) then 1 else 0) +
        if r = P.tied + 4 then ∑ l ∈ P.dealers, parts (P.layers l) else 0

/-- The calls of the hash with which `j` sends after `n` replies: one for each part of its own tree. -/
def spends (P : G.Program) (j : G.H) (n : ℕ) : ℕ :=
  if n < P.last ∧ n + 1 = P.tied + 4 ∧ j ∈ P.dealers then parts (P.layers j) else 0

/-- The calls of the hash in the answer `a` to a call, given what the runs show. -/
def cost (X : G.Profile) (runs : G.H → ℕ → G.Mirror) : (c : G.Call) → Call.Ans G c → ℕ
  | .hash _, _ => 1
  | .start .., a => if a.isSome then 1 else 0
  | .join i n .., a =>
    match runs i n with
    | .joining L => if a = .stop then 0 else spends L.req.prog i L.view.len
    | _ => 0
  | .reply i n e _, a =>
    match runs i n with
    | .live L => if L.view.len < L.req.prog.last then
        takes X L.req.prog i L.view L.sent e + if a = .stop then 0 else spends L.req.prog i (L.view.len + 1) else 0
    | _ => 0
  | _, _ => 0

end Setting
open Setting

/-- **The simulator stays on its side.** A program of the simulator makes no call on the side of honest parties. The answer of the
ideal world to a call makes at most one such call, the one that the call of the environment holds. -/
def OneSide : Prop := ∀ (G : Setting) [G.Chosen],
  (∀ (α : Type) (p : G.Acts α), (acts p).Calls Sum.isLeft 0) ∧
  ∀ (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim), (front X M c s).Calls Sum.isLeft 1 ∧
    (front X M c s).Calls (fun | .inl u => decide (c.user ≠ some u) | .inr _ => false) 0

/-- **Calls of the hash are handed on.** A call of the environment goes to the oracle and leaves the states of simulator and
functionality as they are. -/
def HandsOn : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (z : G.Hash) (s : (ideal X M).σ),
  (ideal X M).answer (.hash z) s = (G.oracle.answer z s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)

/-- **The count of the engine.** On each path the honest parties make exactly `cost` calls of the hash. -/
def EngineCalls : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (c : G.Call) (s : G.Real),
  Counted (fun _ => true) (engine X c s) fun r n => n = cost X (fun i k => (s.runs i k).mirror) c r.1

/-- **The count of the simulator.** On each path the ideal world makes at most `cost` calls of the hash on the side of the
adversary, and none at a start. -/
def SimulatorCalls : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
  Counted (fun | .inr (.hash _) => true | _ => false) (front X M c s) fun r n =>
    n ≤ cost X s.runs c r.1 ∧ ∀ i x priv, c = .start i x priv → n = 0

/-- **The count of the functionality.** It calls the hash at most once at a start, once for each call of the hash by the adversary,
and nowhere else. -/
def FunctionalityCalls : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (s : G.Func),
  (∀ c, (user X c s).Calls (fun _ => true) (match c with | .start .. => 1 | _ => 0)) ∧
  ∀ c, (adversary M c s).Calls (fun _ => true) (match c with | .hash _ => 1 | _ => 0)

/-- **The count in the bound.** If no tree of a dealer is deeper than the setting allows, `cost` is at most the count for a step in
`Counts.calls`. -/
def CostFits : Prop := ∀ (G : Setting) (X : G.Profile) (runs : G.H → ℕ → G.Mirror) (c : G.Call) (a : Call.Ans G c),
  (∀ i n L, runs i n = .joining L ∨ runs i n = .live L → ∀ j ∈ L.req.prog.dealers, L.req.prog.layers j ≤ G.deep) →
    cost X runs c a ≤ 2 + (Fintype.card G.H + 1) * parts G.deep

end SeedEngine
