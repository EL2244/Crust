import Pingo.Powers.Statement.Game
import Common.Tools.Mean
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # The engine for the powers: Lemmas H5 and H6, and an honest run

Lemma H5 is stated whole. Lemma H6 is stated for one pool and one view: the values that a claim redraws are exactly uniform, as
in the middle game, or words in part (d), and all other values are fixed and arbitrary. The adaptive forms over many pools
are steps in the proof of Theorem P and have no claim of their own. So are the order of complete rounds (Lemma C2 (a)), the one
test of a holder that may not pass (Lemma C5 (b)), the case that only the last reply is false, and the sum in part (d). -/
noncomputable section
namespace Pingo.Powers
open Common Finset Function Classical MvPolynomial
open scoped ENNReal

namespace Setting
variable {G : Setting}

/-- The error at each place: the reply less the true reply. -/
def errors (L : G.Lay) (v : G.Seen) (I : G.Inputs) : ℕ → G.Msg := fun r => reply v r - truth L r v I

/-- `μ_u` as a polynomial in `λ` and the coins, for the errors `ε`. -/
def wire (ε : ℕ → G.Msg) (a : G.Ser) : ℕ → MvPolynomial G.Place G.F
  | 0 => X none
  | u + 1 => wire ε a u * X (some a) + C (ε (u + 1) (some a))

/-- `D` as a polynomial in `λ` and the coins, for the errors `ε` and the weights `ϑ`. -/
def check (L : G.Lay) (ε : ℕ → G.Msg) (ϑ : G.Ser → Fin 29 → G.F) : MvPolynomial G.Place G.F :=
  ∑ a ∈ L.series, ∑ k : Fin 29, C (ϑ a k) * (wire ε a 1 * wire ε a (k + 1) - X none * wire ε a (k + 2)) + C (ε 31 none)

/-- A reply before round 31 is false. -/
def EarlyError (L : G.Lay) (ε : ℕ → G.Msg) : Prop := ∃ a ∈ L.series, ∃ u, 1 ≤ u ∧ u ≤ 30 ∧ ε u (some a) ≠ 0

/-- Each reply is zero outside the places of its round, as a holder keeps it. -/
def Kept (L : G.Lay) (v : G.Seen) : Prop := ∀ r, 1 ≤ r → r ≤ v.length → keep L r (reply v r) = reply v r

/-- The group that holds the seed of `U*`. -/
def starGroup (L : G.Lay) : G.Group := (univ \ star L).map L.S

/-- The table `t` with the positions `P` taken from `u`. -/
def redraw (P : G.Label → G.Group → Prop) (t u : G.Table) : G.Table := fun ℓ A => if P ℓ A then u ℓ A else t ℓ A

/-- The pads of hidden pairs. -/
def HiddenPad : G.Label → G.Group → Prop
  | .pad .., A | .verdict .., A => G.Secret A
  | _, _ => False

/-- The pieces of masks, of blinds and of secrets for `U*`. -/
def StarMask (L : G.Lay) (ℓ : G.Label) (A : G.Group) : Prop := (∃ pid r p, ℓ = .mask pid r p) ∧ A = starGroup L
def StarBlind (L : G.Lay) (ℓ : G.Label) (A : G.Group) : Prop := (∃ g w, ℓ = .blind g w) ∧ A = starGroup L
def StarSecret (L : G.Lay) (ℓ : G.Label) (A : G.Group) : Prop := (∃ pid p, ℓ = .secret pid p) ∧ A = starGroup L

/-- The value of the blind `b_w`. -/
def blindValue (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) : G.F := value fun U => t (.blind v.now w) (group L U)

/-! ## An honest run -/

variable (G) in
/-- What the environment fixes before the run: the known streams, the layout, the bytes of the corrupt holders, the input
that names the pool for each list of bytes, and the string for each message of a round. -/
structure Plan where
  known : G.Table
  L : G.Lay
  own : Fin G.T → G.Nonce
  name : (Fin G.T → G.Nonce) → G.Name
  write : ℕ → G.Msg → G.Str

/-- The message of a round in an answer. -/
def Out.msg : G.Out → G.Msg
  | .round m => m
  | _ => 0

/-- The messages of Verdict in an answer. -/
def Out.targets : G.Out → Fin G.T → G.F
  | .verdict m => m
  | _ => 0

namespace Plan
variable (p : G.Plan)

/-- Holders read the inputs and strings as they were written. -/
def Fits : Prop :=
  (∀ ν, G.parse (p.name ν) = some (p.L, ν)) ∧ ∀ r m, keep p.L r m = m → G.read p.L r (p.write r m) = some m

/-- One action for each honest holder in turn, and the value `z` at the other places. -/
def ask {β : Type} (z : β) (f : Fin G.T → Prog G.Call (Call.Ans G) β) : Prog G.Call (Call.Ans G) (Fin G.T → β) :=
  each G.T fun j => if Honest p.L j then f j else pure z

/-- `n` rounds from the view `v` on, where `o` holds the honest messages. The corrupt holders follow the protocol on the known
streams, and the sum of all messages goes to all holders. -/
def rounds (ν : Fin G.T → G.Nonce) :
    ℕ → G.View → (Fin G.T → G.Out) → Prog G.Call (Call.Ans G) (Option (G.View × (Fin G.T → G.Out)))
  | 0, v, o => pure (some (v, o))
  | n + 1, v, o => do
    let e := p.write (v.len + 1) (∑ j, if Honest p.L j then (o j).msg else message p.L v p.known j)
    match ← advance (fun z => call (Call.hash z)) p.L v e with
    | none => pure none
    | some v' => do
      let o' ← p.ask .stop fun j => call (Call.reply (p.L.S j) (ν j) e)
      rounds ν n v' o'

/-- Verdict: each honest target gets the sum of the messages toward it. Then the points are read. -/
def close (ν : Fin G.T → G.Nonce) (v : G.View) (o : Fin G.T → G.Out) :
    Prog G.Call (Call.Ans G) (Fin G.T → Option G.Output) := do
  let _ ← p.ask () fun w => call (Call.verdict (p.L.S w) (ν w)
    (∑ j ∈ univ.erase w, if Honest p.L j then (o j).targets w else toward p.L v p.known w j))
  p.ask none fun j => call (Call.result (p.L.S j) (ν j))

/-- The whole run. It returns the name of the pool and the points by place. -/
def run : Prog G.Call (Call.Ans G) (G.Dg × (Fin G.T → Option G.Output)) := do
  let _ ← call (Call.fix p.known)
  let d ← p.ask none fun j => call (Call.draw (p.L.S j))
  let ν := fun j => (d j).getD (p.own j)
  let pid : G.Dg ← call (Call.hash (.name (p.name ν)))
  let a ← p.ask none fun j => call (Call.start (p.L.S j) (ν j) (p.name ν))
  match ← p.rounds ν 31 ⟨pid, []⟩ fun j => ((a j).map Prod.snd).getD .stop with
  | none => pure (pid, fun _ => none)
  | some y => (pid, ·) <$> p.close ν y.1 y.2

/-- All honest holders have passed, with points of polynomials of degree `f` that have `λ z^u` at 0, for each series of the pool.
Only honest points are asked for. They fix the polynomials, and `Points` speaks of corrupt places. -/
def Passed (t : G.Table) (r : G.Dg × (Fin G.T → Option G.Output)) : Prop :=
  ∃ y : Fin G.T → G.Output, (∀ j, Honest p.L j → r.2 j = some (y j)) ∧ ∀ a ∈ p.L.series, ∀ u : Fin 30,
    G.place.Shares univ G.f (y · a u)
      ((values p.L t r.1).secret none * (values p.L t r.1).secret (some a) ^ (u.val + 1))

end Plan
end Setting
open Setting

/-- **Lemma H5 (errors).** `D` is the value at `λ` and the coins of a polynomial of degree at most 32 that reads errors and weights
alone. On a true view `μ_u = λ z^u` and `D = 0`. If a reply before round 31 is false, the errors name a monomial other than 1 whose
coefficient is a nonzero linear form in the weights. -/
def Errors : Prop := ∀ (G : Setting) (L : G.Lay),
  (∀ ε ϑ, (check L ε ϑ).totalDegree ≤ 32) ∧
  (∀ v I, delta v I = eval I.secret (check L (errors L v I) (weight v))) ∧
  (∀ v I, v.length = 31 → IsTrue L v I →
    (∀ a ∈ L.series, ∀ u ≤ 30, mu v I a u = I.secret none * I.secret (some a) ^ u) ∧ delta v I = 0) ∧
  ∀ ε, EarlyError L ε → ∃ (m : G.Place →₀ ℕ) (c : G.Ser → Fin 29 → G.F), m ≠ 0 ∧ (∃ a ∈ L.series, ∃ k, c a k ≠ 0) ∧
    ∀ ϑ, (check L ε ϑ).coeff m = ∑ a ∈ L.series, ∑ k, c a k * ϑ a k

/-- **The set `U*`** has `f` places and is hidden, and the points that the functionality gives lie on a polynomial of degree `f` with
the given value at 0 and the named values at `U*`. -/
def Star : Prop := ∀ G : Setting, G.Ok → ∀ L : G.Lay, #(star L) = G.f ∧ G.Secret (starGroup L) ∧
  ∀ y₀ y, G.place.Shares univ G.f (through L y₀ y) y₀ ∧ ∀ j ∈ star L, through L y₀ y j = y j

/-- **The points on a true view** (the first pass in the proof of Theorem P). The points of all places, corrupt ones included, are
those that the functionality gives for the named values, and they lie on polynomials of degree `f` with `λ z^u` at 0. Points at
corrupt places read known streams only. -/
def Points : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (t : G.Table),
  (v.len = 31 → IsTrue L v.seen (values L t v.pid) →
    (∀ j, powers L v.seen (points L j t v.pid) = issued L t.secrets v.pid (named L v t) j) ∧
    ∀ a ∈ L.series, ∀ u : Fin 30, G.place.Shares univ G.f (fun j => powers L v.seen (points L j t v.pid) a u)
      ((values L t v.pid).secret none * (values L t v.pid).secret (some a) ^ (u.val + 1))) ∧
  ∀ (hid : G.Table) j, ¬ Honest L j → points L j (mix hid t) v.pid = points L j t v.pid

/-- **Sums** (Lemma H6 (a)). The terms of all holders sum to the true reply, and those of Verdict to `b_w D`. The honest messages
sum to `τ + κ` and to `b_w D + κ^w`. The sums `κ` and `κ^w` read known streams only. -/
def Sums : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (t : G.Table),
  ∑ j, termOf L v t j = truth L (v.len + 1) v.seen (values L t v.pid) ∧
  ∑ j with Honest L j, message L v t j = truth L (v.len + 1) v.seen (values L t v.pid) + kappa L v t ∧
  (∀ w, ∑ j, blinded L v t w j = blindValue L v t w * delta v.seen (values L t v.pid)) ∧
  (∀ w, ∑ j with Honest L j, toward L v t w j =
    blindValue L v t w * delta v.seen (values L t v.pid) + kappaTo L v t w) ∧
  ∀ hid : G.Table, kappa L v (mix hid t) = kappa L v t ∧ ∀ w, kappaTo L v (mix hid t) w = kappaTo L v t w

/-- **Pads** (Lemma H6 (a)). Fix all streams of set seeds and an honest holder `l`. Over the pads of hidden pairs, the messages of
the other honest holders are uniform, in a round and in Verdict toward all targets. -/
def Pads : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (t : G.Table) (l : Fin G.T), Honest L l →
  (unif G.Table).map (fun u (j : {j // Honest L j ∧ j ≠ l}) => message L v (redraw HiddenPad t u) j) =
      (unif ({j // Honest L j ∧ j ≠ l} → G.Msg)).map (fun m j => keep L (v.len + 1) (m j)) ∧
  (unif G.Table).map (fun u (j : {j // Honest L j ∧ j ≠ l}) w => toward L v (redraw HiddenPad t u) w j) =
    unif ({j // Honest L j ∧ j ≠ l} → Fin G.T → G.F)

/-- **Blinds** (Lemma H6 (a)). If `D ≠ 0`, the values of all honest holders toward all targets, those that the targets keep
included, are uniform over the pieces of the blinds for `U*` and the pads of hidden pairs. -/
def Blinds : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (t : G.Table), delta v.seen (values L t v.pid) ≠ 0 →
  (unif G.Table).map (fun u (j : {j // Honest L j}) w =>
      toward L v (redraw (fun ℓ A => HiddenPad ℓ A ∨ StarBlind L ℓ A) t u) w j) =
    unif ({j // Honest L j} → Fin G.T → G.F)

/-- **What the sums show** (Lemma H6 (b)). Fix any replies, true or false, and all values but the pieces of masks for `U*`, those
of `λ` and the coins included. Over these pieces the true replies of all 31 rounds are uniform. -/
def Shows : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.Seen) (pid : G.Dg) (t : G.Table),
  (unif G.Table).map (fun u (r : Fin 31) => truth L (r + 1) v (values L (redraw (StarMask L) t u) pid)) =
    (unif (Fin 31 → G.Msg)).map fun m (r : Fin 31) => keep L (r + 1) (m r)

/-- **What a true run shows** (Lemma H6 (c)). Let all other values have any distribution. Given that the replies are true, they
keep it. -/
def Keeps : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.Seen) (pid : G.Dg) (prior : PMF G.Table),
  v.length ≤ 31 → Kept L v →
    (given (prior.bind fun t => (unif G.Table).map (t, ·))
      fun x => IsTrue L v (values L (redraw (StarMask L) x.1 x.2) pid)).map Prod.fst = prior

/-- **A lucky call** (Lemma H6 (d), first term). If a reply before round 31 is false, weights from new words leave `D` a constant
polynomial with chance at most `2⁻²⁵⁴`. -/
def Lucky : Prop := ∀ G : Setting, G.Printed → ∀ (L : G.Lay) (ε : ℕ → G.Msg), EarlyError L ε →
  mean (unif G.Coins) (fun c => ind (∀ m ≠ 0, (check L ε fun a k => G.red (c a k)).coeff m = 0)) ≤ 1 / 2 ^ 254

/-- **A root** (Lemma H6 (d), second term). A nonzero polynomial of degree at most 32 vanishes at `λ` and the coins with chance at
most `32 · 2⁻²⁵⁴`, over the words of their pieces for `U*`. -/
def Roots : Prop := ∀ G : Setting, G.Ok → G.Printed → ∀ (L : G.Lay) (pid : G.Dg) (t : G.Table) (D : MvPolynomial G.Place G.F),
  D ≠ 0 → D.totalDegree ≤ 32 →
    mean G.streams (fun u => ind (eval (values L (redraw (StarSecret L) t u) pid).secret D = 0)) ≤ 32 / 2 ^ 254

/-- **An honest run passes.** In a first run with an honest coordinator and corrupt holders that follow the protocol on any known
streams, all honest holders pass on points of `λ z^u`, for all hidden streams and all answers of the oracles. -/
def Passes : Prop := ∀ G : Setting, G.Ok → ∀ p : G.Plan, p.Fits → ∀ hid : G.Table,
  ∀ r ∈ (lawWith G.real.answer p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none)).support, p.Passed (mix hid p.known) r.1

end Pingo.Powers
