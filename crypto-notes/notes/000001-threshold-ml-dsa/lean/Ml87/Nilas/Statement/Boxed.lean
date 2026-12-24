import Ml87.Nilas.Statement.Game
import ShortLived.Statement.Veiled
-- A copy of `Nilas.Statement.Boxed` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas's game, with its commitments made in a box

`boxHost` plays the steps of `Nilas.Statement.Game` for all runs, but makes and shows each commitment by a call of the box
`ShortLived.Veiled`, under the handle (run, 0) for a share and (run, k + 1) for nonce `k`. The reductions of Theorem B
(`Nilas.Statement.BoundU`) run this code. -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)
/-- The matrix and the identity keys, which stay, and the game's state. -/
abbrev Held := ((Rho × Mat) × List (I.PK × I.SK)) × State P I
/-- The game's own answer to a move. -/
def step (x : Move P I) (s : Held P I) : Code I.PK P.b (x.Reply × Held P I) :=
  (fun r => (r.1, s.1, r.2)) <$> (host P I s.1.1 x s.2).via (signing P I s.1.2)
/-- The labels of commitments. -/
inductive Label | share (h : Dig) (i : ℕ) | nonce (kid : Dig) (i : ℕ)
abbrev Label.Pd (b : ℕ) : Label → Type | .share .. => Vec 8 Fq | .nonce .. => Pad b
instance (b : ℕ) : (x : Label) → Fintype (x.Pd b) | .share .. => inferInstance | .nonce .. => inferInstance
instance (b : ℕ) : (x : Label) → AddCommGroup (x.Pd b) | .share .. => inferInstance | .nonce .. => inferInstance
variable {P I} in
def Held.put (s : Held P I) (ℓ : ℕ) (r : Run I.PK P.b) : Held P I := (s.1, { s.2 with runs := update s.2.runs ℓ (some r) })

end Nilas.Plan

namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ)
abbrev Handle := Fin U × Fin (P.cap + 1)
def handle (ℓ k : ℕ) : Option (Handle P U) := if h : ℓ < U ∧ k < P.cap + 1 then some (⟨ℓ, h.1⟩, ⟨k, h.2⟩) else none
abbrev BoxCall := Veiled.Call (Handle P U) Seed Dig Pair (Label.Pd P.b)
abbrev BoxReply : BoxCall P U → Type := Veiled.Call.Reply
/-- Code that calls the box, and the protocol's other points as private oracles. -/
abbrev Boxed := Prog (BoxCall P U ⊕ Point I.PK P.b) (Two (BoxReply P U) Point.Ans)
def toBoxCall (c : BoxCall P U) : Boxed P I U (BoxReply P U c) := call (R := Two (BoxReply P U) Point.Ans) (.inl c)
/-- The adversary's calls at points of commitments go to the box's oracle. -/
def route : (x : Point I.PK P.b) → Boxed P I U x.Ans
  | .share h i op => toBoxCall P I U (.ask (.share h i) op)
  | .nonce kid i op => toBoxCall P I U (.ask (.nonce kid i) op)
  | x => call (R := Two (BoxReply P U) Point.Ans) (.inr x)
/-- The parties' own calls at such points are looks. -/
def routeOwn : (x : Point I.PK P.b) → Boxed P I U x.Ans
  | .share h i op => toBoxCall P I U (.look (.share h i) op)
  | .nonce kid i op => toBoxCall P I U (.look (.nonce kid i) op)
  | x => call (R := Two (BoxReply P U) Point.Ans) (.inr x)
/-- The game's own step. -/
def plain (x : Move P I) (s : Held P I) : Boxed P I U (x.Reply × Held P I) := (step P I x s).via (routeOwn P I U)
def commitAt (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b) : Boxed P I U (Option (Dig × x.Pd P.b)) :=
  match handle P U ℓ k with
  | some h => toBoxCall P I U (.commit h x p f)
  | none => pure none
def showAt (ℓ k : ℕ) : Boxed P I U (Option (Seed × Pair)) := match handle P U ℓ k with
  | some h => toBoxCall P I U (.show h)
  | none => pure none
/-- Notes the digests that a request lists, each under the label of its place. -/
def notes (label : ℕ → Label) (S : List ℕ) (ds : List Dig) : Boxed P I U Unit :=
  (S.zip ds).forM fun x => toBoxCall P I U (.note (label x.1) x.2)
/-- The share and its opening enter the run's record. -/
def showShareBox (ℓ : ℕ) (r : Run I.PK P.b) (s : Held P I) : Boxed P I U (Seed × Held P I) := do
  let w := (← showAt P I U ℓ 0).getD (0, 0)
  pure (w.1, s.put ℓ { r with op := w.1, s := w.2 })
/-- Nonce number `k` and its opening enter the run's record. -/
def showNonceBox (ℓ : ℕ) (r : Run I.PK P.b) (k : ℕ) (e : Nonce P.b) (s : Held P I) : Boxed P I U (Seed × Held P I) := do
  let w := (← showAt P I U ℓ (k + 1)).getD (0, 0)
  pure (w.1, s.put ℓ { r with nonces := update r.nonces k (some { e with y := w.2, op := w.1 }) })
def showRunBox (s : Held P I) (ℓ : ℕ) : Boxed P I U (Held P I) := match s.2.runs ℓ with
  | none => pure s
  | some r => match r.opened with
    | none => (·.2) <$> showShareBox P I U ℓ r s
    | some _ => (List.range r.made).foldlM (fun s k => match s.2.runs ℓ with
        | some r => match r.nonces k with
          | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
          | none => pure s
        | none => pure s) s
/-- The steps of all runs. An Offer past the first `U` makes no run and only raises the count. -/
def boxHost : (x : Move P I) → Held P I → Boxed P I U (x.Reply × Held P I)
  | .point x, s => (·, s) <$> route P I U x
  | .offer p L i, s => match s.2.keys[p]? with
    | some k => if p ∉ s.2.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1 then do
        let h ← routeOwn P I U (.list L)
        match ← commitAt P I U s.2.next 0 (.share h i) P.share (image s.1.1.2) with
        | some v =>
          let r : Run I.PK P.b := ⟨p, L, h, i, 0, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
          let g : State P I := { s.2 with runs := update s.2.runs s.2.next (some r), next := s.2.next + 1 }
          pure (.ok v, s.1, g)
        | none => pure (.error .state, s.1, { s.2 with next := s.2.next + 1 })
      else pure (.error .malformed, s)
    | none => pure (.error .malformed, s)
  | .open ℓ S ds salt sum terms, s => match s.2.runs ℓ with
    | some r => if r.p ∈ s.2.corrupt then pure (.error .state, s) else do
        let y ← («open» P S ds salt sum terms r).via (routeOwn P I U)
        match y.1 with
        | .ok _ => do
          notes P I U (.share r.h) S ds
          (fun x => (.ok x.1, x.2)) <$> showShareBox P I U ℓ y.2 s
        | .error e => pure (.error e, s.put ℓ y.2)
    | none => pure (.error .state, s)
  | .commit ℓ, s => match s.2.runs ℓ with
    | some r => if r.p ∈ s.2.corrupt then pure (.error .state, s) else match r.opened with
      | some o => if r.made < P.cap then do
          match ← commitAt P I U ℓ (r.made + 1) (.nonce o.kid r.i) P.nonce fun y => enc P.b (image s.1.1.2 y) with
          | some v =>
            let r' : Run I.PK P.b := { r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 }
            pure (.ok v, s.put ℓ r')
          | none => pure (.error .state, s)
        else pure (.error .budget, s)
      | none => pure (.error .state, s)
    | none => pure (.error .state, s)
  | .reveal ℓ n salt ds sum ctx M, s => match s.2.runs ℓ with
    | some r => if r.p ∈ s.2.corrupt then pure (.error .state, s) else do
        let y ← (reveal P s.1.1 n salt ds sum ctx M r).via (routeOwn P I U)
        match y.1, y.2.opened, y.2.nonces n with
        | .ok _, some o, some e => do
          notes P I U (.nonce o.kid) o.S ds
          let log := match y.2.vouch s.1.1 with
            | some v => (r.p, v, formatted ctx M) :: s.2.log
            | none => s.2.log
          (fun x => (.ok x.1, x.2)) <$> showNonceBox P I U ℓ y.2 n e (s.1, { s.2 with log := log })
        | e, _, _ => pure (e, s.put ℓ y.2)
    | none => pure (.error .state, s)
  | .corrupt p, s => do
    let runs := (List.range s.2.next).filter fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p
    plain P I U (.corrupt p) (← runs.foldlM (showRunBox P I U) s)
  | x, s => plain P I U x s
end Nilas.Steps
