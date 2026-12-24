import Graupel.Turns.Whole.Statement.Layers.Sums
/-! # Graupel with tokens, reductions: from sums over honest members to the signer with tokens

This is Graupel/Statement/Reductions/RealSums and Held for the forms with tokens. The committees, the offsets, the added
errors and the lists are Graupel's, the claims add the error 0 alone, and those for signing alone send no list. The games held and
Graupel.Proof.Sign.Tokens.tokens are devices of the proof. The layer toSign holds no key and no share of one. -/
namespace Graupel.Proof.Two.Up.Tokens
export Graupel.Proof.Up.Tokens (Use Draws Responses raisedAt fineAt Field PadName Pads Moment Kept Stage Crew Tries Code noisy total away Below below)
end Graupel.Proof.Two.Up.Tokens
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Two.Up.Held (Values Rosters blind Rho Ranged weigh added Ends forging)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens
open Classical Finset Function Common
open Graupel.Proof.Sign (Public Top Caps Output)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.NoiseDraw (bits)
open Graupel.Turns (Token Accepted lockLength)
open Graupel.Turns.Whole (drop ownPlaces weight)
section
variable {Q Y : Type} {R : Q → Type} {E : Engine} (S : Setup E) (T : Table E)
/-- The share of member j in the lock, at each place of the lock with tokens. -/
def ofLock (P : Finset Party) (sh : Party → S.Share) (a : Fin 5 → LockMatrix) (c : Fin 5 → S.Ct) (j : Party)
    (π : Fin (lockLength #P)) : ZQ :=
  let x : LockPlace := .ofNat _ π
  ∑ k : Fin 4, Graupel.P ^ k.val * S.laneSum (a k.castSucc) (S.phaseShare P sh (c k.castSucc) j) x +
    S.laneSum (a 4) (S.phaseShare P sh (c 4) j) x
/-- The members' shares of the lock for the matrices a and the reported value l', on the ciphertexts of the least honest
member. -/
def lockOf (h : Kept Y) (sh : Party → S.Share) (a : Fin 5 → LockMatrix) (l' : Fin P4) :=
  ofLock S h.x.set sh a (S.switched (S.lead h.x.set) T (S.ctD (h.ctL S T) l') (S.ctB (S.lead h.x.set) T (S.eval T h.α) h.x.k (rangeOf l')))
/-- 16 times the token of member j at its own places. -/
def carried (P : Finset Party) (j : Party) (tk : Token #P) : LockShare := fun π => (16 * ownPlaces P j tk π : ℕ)
/-- The sums on the shares sh, and on s1 in form 3. Used in the proof alone. -/
def real (s1 : Vec 5 Fq) (sh : Party → S.Share) (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (draw : (c : Draws) → Prog Q R c.Ans) :
    Code R E (Vec 5 Fq) where
  up := up
  piece _ := sample (unif Dig)
  shown x α := (fun y => (Common.image T.A (halves y), modq (halves y).1)) <$>
    total S draw x q .nonce (S.ofX x.set sh (S.eval T α) x.k)
  drawn x := each 128 fun j => if j ∈ x.set \ S.bad then
    (if x.m.isSome then draw (x.who j, x.τ.2, .token #x.set) else sample (unif _)) else pure 0
  told h := (fun y => y 0) <$> total S draw h.x (2 ^ 8 * P4) .value (S.ofL h.x.set sh (h.ctL S T))
  closed h l' := do
    let a ← multipliers up h.x.τ h.name l'
    let f ← total S draw h.x (2 ^ 11) .lock (lockOf S T h sh a l')
    pure (spread (f ·) + ∑ j ∈ h.x.set \ S.bad, carried h.x.set j (h.tk j))
  tests _ e x := pure (if Accepted #e.set (fun i => x i) (e.tk (e.hon.min.getD 0)) then some 0 else none)
  responds h _ := if h.x.exact then
      pure (raisedAt 0 (h.y + scale h.c ((∑ j ∈ h.x.set \ S.bad, weight h.x.set j * away S.bad j) • s1)))
    else (fun z => raisedAt h.x.g h.y + fineAt h.x.g z) <$>
      total S draw h.x (q * 2 ^ h.x.g.val) .response (S.ofZ h.x.set sh (S.ctZ T h.c))
end
namespace Held
variable {Q Y α : Type} {V : Q → Type} {E : Engine} {S : Setup E} (R : Rosters S)
/-- Graupel's conditions, thresholds of 2 or more, and centres that are right at each modulus. Used in the proof alone. -/
structure Fits : Prop where
  (base : R.Fits) (two : ∀ r, 2 ≤ R.t r) (aims : ∀ d m x, m ≠ 0 → EqModOne x ((S.cut d m x).1.1 / m))

/-- The requests: add errors to the table, ask for a step `x` on the sums for committee `r` with the offsets `off`, or ask
for a list under the weights `ρ`. -/
inductive Call (S : Setup E) | add (e : E.sub.R) | sum (x : Up.Tokens.Sums.Call) (r : ℕ) (off : Party → S.Share) | list (ρ : Rho)
/-- The replies. `false` and `none` are refusals. -/
abbrev Call.Reply : Call S → Type | add _ => Bool | sum x .. => x.Reply E | list _ => Option Values
/-- Marks oracle calls. -/
def Call.isOra : Call S → Bool | sum x .. => x.isOra | _ => false
/-- A value of the code, with the committee and the offsets or shares of the attempt's first step. -/
abbrev With (S : Setup E) (Y : Type) := Y × ℕ × (Party → S.Share)
/-- The code for committee `r` on the shares or offsets `f`. The later steps of an attempt use those of its first step. -/
def keeping (c : ℕ → (Party → S.Share) → Code V E Y) (r : ℕ) (f : Party → S.Share) : Code V E (With S Y) where
  up := (c r f).up
  piece := (c r f).piece
  shown x b := (fun y => (y.1, y.2, r, f)) <$> (c r f).shown x b
  drawn := (c r f).drawn
  told h := (c h.y.2.1 h.y.2.2).told ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩
  closed h := (c h.y.2.1 h.y.2.2).closed ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩
  tests := (c r f).tests
  responds h := (c h.y.2.1 h.y.2.2).responds ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩
/-- The added error, whether the table is fixed, the number of lists, and the state of the attempts. -/
structure State (S : Setup E) (Y : Type) where (e : E.sub.R) (fixed : Bool) (lists : ℕ) (t : Tries (With S Y))
/-- The state with no added error. -/
def State.start : State S Y := ⟨0, false, 0, .start⟩
/-- Accepts one allowed error while the table is not fixed, and then fixes the table. -/
def State.add (s : State S Y) (e : E.sub.R) : Bool × State S Y :=
  if ¬ s.fixed ∧ R.spare e then (true, { s with e := e, fixed := true }) else (false, s)
variable (C : Caps) (H : ℕ)
/-- Runs a step on the sums under the rules of `Code.serve`. Any request but an oracle call fixes the table. -/
def State.sum (s : State S Y) (T : Table E) (c : ℕ → (Party → S.Share) → Code V E Y) (x : Up.Tokens.Sums.Call) (r : ℕ) (f : Party → S.Share) :
    Prog Q V (x.Reply E × State S Y) :=
  (fun y => (y.1, { s with t := y.2, fixed := s.fixed || !x.isOra })) <$> (keeping c r f).serve C (R.at r) T x s.t
/-- The answers on the table with the added error. A list needs weights in range and fewer than `H` earlier lists, and
`listed` gives its values. -/
def serve (T : Table E) (c : Table E → ℕ → (Party → S.Share) → Code V E Y) (listed : Table E → Rho → Prog Q V Values) :
    (x : Call S) → State S Y → Prog Q V (x.Reply × State S Y)
  | .add e, s => pure (s.add R e)
  | .sum x r off, s => s.sum R C (added T s.e) (c (added T s.e)) x r off
  | .list ρ, s => if Ranged ρ ∧ s.lists < H then
      (fun v => (some v, { s with lists := s.lists + 1, fixed := true })) <$> listed (added T s.e) ρ else pure (none, s)
/-- The real code, in which party j holds ell r j times X plus its offset. Used in the proof alone. -/
def holding (s1 : Vec 5 Fq) (X : S.Share) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (draw : (c : Draws) → Prog Q V c.Ans)
    (T : Table E) (r : ℕ) (off : Party → S.Share) : Code V E (Vec 5 Fq) :=
  real (R.at r) T s1 (fun j => R.targets.ell r j • X + off j) up draw
/-- The game on sums. Used in the proof alone. -/
def held (v : Ends E α) : Game (Public E) (Call.Reply (S := S)) α :=
  .on (Top.dist E) ((fun κ => (κ.table.toPublic, κ, State.start)) <$> start E)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> serve R C H s.1.table
      (holding R (modq s.1.k.s.1) (S.whole s.1) call fun c => sample c.dist)
      (fun T ρ => ((R.weights T ρ).at (S.whole s.1) + ·) <$> sample blind) x s.2)
    fun a s => (· && decide (R.Short s.1 (added s.1.table s.2.e))) <$> v a s.1.table.pk s.2.t.mus

/-- Graupel's amount known, at the modulus m. -/
def known (S : Setup E) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ)
    (off : Party → S.Share) : PMF (Fin n → ℝ) :=
  each n fun i => (each #(P \ S.bad) fun _ => roundCoin (bits (k.draw i))).map fun e =>
    m * (((∑ j ∈ P, v 0 j - ∑ j ∈ P \ S.bad, v off j) i).val / realQ) - ∑ a, (e a : ℝ) / 2 ^ bits (k.draw i)
/-- The honest members' summed noise on v or z, centred at minus the amount known. -/
def flood (S : Setup E) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ)
    (off : Party → S.Share) : PMF (Fin n → ℤ) :=
  (known S P m k v off).bind fun u => each n fun i => gauss (NoiseDraw.deviation .two * √(#(P \ S.bad) : ℕ)) (-u i)
/-- The code of toSign on the offsets off. A refusal from below is read as 0, or as a failed test. -/
def calling (S : Setup E) (T : Table E) (off : Party → S.Share) :
    Code (Two (Sign.Tokens.Call.Reply E) Nothing) E (Option (Fin P4)) where
  up z := below (.ora z)
  piece x := (·.getD 0) <$> below (.more x)
  shown x b := let d := (NoiseDraw.deviation .wide * √(#(x.set \ S.bad) : ℕ), NoiseDraw.deviation .narrow * √(#(x.set \ S.bad) : ℕ))
    if w : Rejection.WideEnough d then do
      let u ← sample (known S x.set q .nonce (S.ofX x.set · (S.eval T b) x.k) off)
      (·.getD (0, none)) <$> below (.moment ⟨x.τ, x.no, x.k, x.m, d, w, halves u, x.uo, x.sh, drop #x.set⟩ x.set (S.lead x.set))
    else pure (0, none)
  drawn x := each 128 fun j => if j ∈ (x.set \ S.bad).erase (S.lead x.set) then sample (unif (Token #x.set)) else pure 0
  told h := (fun y => (2 ^ 8 * (h.y.getD 0).val : ℕ) + y 0) <$>
    sample (flood S h.x.set (2 ^ 8 * P4) .value (S.ofL h.x.set · (h.ctL S T)) off)
  closed h l' := let P := h.x.set; let rest := restDeviation (NoiseDraw.deviation .place) #(P \ S.bad)
    if w : 0 < rest ∧ rest ≤ 49 then do
      let a ← multipliers (fun z => below (.ora z)) h.x.τ h.name l'
      let u ← sample (known S P (2 ^ 11) .lock (lockOf S T h · a l') off)
      let r ← below (.lock ⟨h.x.τ, l', rest, fun π => if p : π < lockLength #P then -u ⟨π, p⟩ / 2 ^ 11 else 0, w.1, w.2⟩)
      pure (r.getD 0 + ∑ j ∈ (P \ S.bad).erase (S.lead P), carried P j (h.tk j))
    else pure 0
  tests τ _ x := Option.join <$> below (.test τ x)
  responds h z := if h.x.exact then pure (raisedAt 0 z) else (fun y => raisedAt h.x.g z + fineAt h.x.g y) <$>
    sample (flood S h.x.set (q * 2 ^ h.x.g.val) .response (S.ofZ h.x.set · (S.ctZ T h.c)) off)
/-- **From sums over honest members to the signer with tokens.** Up to the share of v the layer is Graupel's toSign. It
draws the tokens of all honest members but the least, whose token the signer holds. For the lock it sends v' and the
amount known below, and adds the other tokens to the reply. It tests replies to the other members itself, and sends the
reply to the least member below. If that reply passes, it keeps the z that comes back. It gives 2 ^ g z under noise of its
own in form 1, and z in form 3. Each step sends at most one message below, besides oracle calls. -/
def toSign (α : Type) : Layer (Public E) (Call.Reply (S := S)) α (Public E) (Sign.Tokens.Call.Reply E) α where
  σ := Table E × State S (Option (Fin P4))
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := do
    let A ← below (.ora (.inr (.a i.rho))); let a ← below (.ora (.inr (.main i.seed))); let a' ← below (.ora (.inr (.sub i.seed)))
    pure (i, ⟨i, A, a, a'⟩, State.start)
  host x s := (fun r => (r.1, s.1, r.2)) <$> serve R C H s.1 (fun T r => calling (R.at r) T)
    (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s.2
  last a _ := pure a
end Held
end Graupel.Proof.Two.Up.Tokens
