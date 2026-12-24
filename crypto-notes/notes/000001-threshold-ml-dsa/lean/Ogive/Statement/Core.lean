import Common.Hops.Game
import Common.Hardness
import Ogive.Statement.Exact
/-! # One attempt at a time: the core, its simulator and the reductions to MLWE and SelfTargetMSIS

Both forms reduce to one game, the *core*. It holds the hidden piece and the nonces of the hidden groups. An attempt passes four calls, the first three once each and all in
order. toss shows the coins of the known groups. complete shows the values of the hidden nonces, after the caller has named what, beside the parts of the
parties of hidden groups, the opened sum
holds. place names μ, and shows the shift, the pick and the verdict. release shows the summed response if the verdict is 1. So the image opens before the
message, and the caller chooses the message, and whether an attempt is placed at all, after it has seen the image.

The *simulator* holds the image of the piece alone. At complete it draws the tuple (the shift and eight values of the hash) with a uniform image,
and the verdict with the chance rate. If the verdict is 1 it makes the attempt again, response and challenge first. At place it writes the eight values at
the inputs that μ gives. -/
noncomputable section
namespace Ogive.Core
open Classical Finset Function Common Real
open Rime (Challenge Cells)
open Rime.Constants (RealPair wide)
open RimeCapped (coin every tries roundTo)

/-- What a form gives to the core. Rest is what the caller names at deal, Kind what it names at toss, and Known what toss shows. Hidden nonces are listed by
three numbers, of which hidden names those in use, and lead is one of them. -/
structure Model (ρ : Row) where
  (f : Form) (Rest Kind Known : Type) (cap trials : ℕ)
  /-- The sum of the known pieces, and the key checks on them and the hidden piece. -/
  (rest : Rest → Pair) (check : Rest → Pair → Prop)
  (known : PMF Known) (hidden : Kind → Finset (Fin 3)) (lead : Kind → Fin 3) (shift : PMF (Option (Vec 5 ℤ)))
  /-- What the parties of hidden groups add to the sum that opens, from the values of the hidden nonces and the known coins. -/
  mix : Mat → Kind → Known → (Fin 3 → ρ.Value) → ρ.Wrap
  /-- The chance of the verdict 1 in the simulator, and the centre of the summed response. -/
  (rate : Mat → Rest → Kind → Known → Challenge → ℝ) (centre : Rest → Kind → Challenge → RealPair)
/-- The laws that read a secret: the piece, a nonce, and the verdict given the hidden piece and the hidden nonces. -/
structure Laws {ρ : Row} (M : Model ρ) where
  (piece : PMF (Option Pair)) (nonce : Mat → PMF Pair)
  (verdict : Mat → M.Rest → Pair → M.Kind → M.Known → Challenge → (Fin 3 → Pair) → PMF Bool)
variable {ρ : Row} {M : Model ρ}

inductive Call (M : Model ρ)
  | hash (y : Bytes) | deal (r : M.Rest) | toss (k : M.Kind) | complete (j : ℕ) (off : ρ.Wrap) | place (j : ℕ) (mu : Bytes) | release (j : ℕ)
abbrev Call.Reply : Call M → Type
  | hash _ => Out | deal _ => Option (Vec 6 Fq) | toss _ => Option M.Known | complete .. => Option (Fin 3 → ρ.Value)
  | place .. => Option (Option (Vec 5 ℤ) × Option Pick × Bool) | release _ => Option (Vec 5 ℤ)
def Call.isHash : Call M → Bool | hash _ => true | _ => false
abbrev Caller (M : Model ρ) := Rho × Mat → Prog (Call M) Call.Reply (Bytes × Sig)
/-- The sum that opens. -/
def Model.sum (M : Model ρ) (A : Mat) (k : M.Kind) (x : M.Known) (off : ρ.Wrap) (v : Fin 3 → ρ.Value) : Vec 6 Fq :=
  ρ.opened (off + M.mix A k x v)
/-- The verifier accepts, and μ is that of no placed attempt. -/
def forged (hash : Bytes → P Out) (pk : PK) (placed : List Bytes) (o : Bytes × Sig) : P Bool := do
  pure (decide ((← accepts hash 55 pk o.1 o.2) ∧ (← digest hash pk o.1) ∉ placed))

/-! ## The core -/
inductive Stage | tossed | complete (y : Fin 3 → Pair) (w : Vec 6 Fq) | passed (z : Vec 5 ℤ) | done
structure State (M : Model ρ) where (key : Option M.Rest) (attempts : List (M.Kind × M.Known × Stage)) (placed : List Bytes)
variable (Λ : Laws M) (A : Mat) (s : Pair)
def vector (r : M.Rest) : Vec 6 Fq := image A s + image A (M.rest r)
def answer : (c : Call M) → State M → P (c.Reply × State M)
  | .hash y, σ => (·, σ) <$> call y
  | .deal r, σ => pure (if σ.key.isSome then (none, σ) else (some (image A s), { σ with key := some r }))
  | .toss k, σ => if σ.key.isSome ∧ σ.attempts.length < M.cap then
      (fun x => (some x, { σ with attempts := σ.attempts ++ [(k, x, .tossed)] })) <$> sample M.known else pure (none, σ)
  | .complete j off, σ => match σ.attempts[j]? with
    | some (k, x, .tossed) => do
      let y ← sample (each 3 fun g => if g ∈ M.hidden k then Λ.nonce A else pure 0)
      let v (g : Fin 3) : ρ.Value := if g ∈ M.hidden k then ρ.value (image A (y g)) else 0
      pure (some v, { σ with attempts := σ.attempts.set j (k, x, .complete y (M.sum A k x off v)) })
    | _ => pure (none, σ)
  | .place j mu, σ => match σ.key, σ.attempts[j]? with
    | some r, some (k, x, .complete y w) => if mu.length = 64 then do
        let u ← sample M.shift
        let p ← u.elim (pure none) (ρ.steer M.f call A (vector A s r) mu w)
        let b ← sample (p.elim (pure false) fun p => Λ.verdict A r s k x p.c y)
        let next : Stage := match p, b with | some p, true => .passed ((∑ g, y g).1 + scale p.c s.1) | _, _ => .done
        pure (some (u, p, b), { σ with attempts := σ.attempts.set j (k, x, next), placed := mu :: σ.placed })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .release j, σ => pure (match σ.attempts[j]? with | some (_, _, .passed z) => some z | _ => none, σ)
/-- The game. A win needs a draw of the piece that does not fail, and the key checks. -/
def game : Game (Rho × Mat) (Call.Reply (M := M)) (Bytes × Sig) :=
  .on (fun _ : Bytes => unif Out)
    (do let a ← sample (unif (Rho × Mat)); let s ← sample Λ.piece; pure (a, a, s, (⟨none, [], []⟩ : State M)))
    (fun c (a, s, σ) => (fun r => (r.1, a, s, r.2)) <$> answer Λ a.2 (s.getD 0) c σ)
    fun o (a, s, σ) => match s, σ.key with
      | some s, some r => (· && decide (M.check r s)) <$> forged call (.of a (vector a.2 s r)) σ.placed o
      | _, _ => pure false

/-! ## The simulator -/
/-- A vector z of the Gaussian of h nonces around m, such that its image less t lies on the grid. On a grid it rounds A z₁ - t, in at most 2^13 draws. -/
def drawOn (ρ : Row) (A : Mat) (h : ℕ) (m : RealPair) (t : Vec 6 Fq) : PMF (Option Pair) :=
  if ρ.L = 0 then some <$> wide h ρ.V m else tries (do
    let z ← each _ fun i => gauss √(h * (32 * ρ.V)) (m.1 i)
    let x ← each _ fun p => roundTo ρ.step (h * ρ.V) ρ.norm ((A.app (modq z) - t) p) (m.2 p)
    pure ((every x).map (z, ·))) (2 ^ 13)
/-- What the simulator fixes for an attempt: the values, the opened sum, the shift, the eight values of the hash, the pick, and the response if it passes. -/
structure Plan (M : Model ρ) where
  (v : Fin 3 → ρ.Value) (w : Vec 6 Fq) (u : Option (Vec 5 ℤ)) (o : Fin 8 → Out) (pick : Option Pick) (z : Option (Vec 5 ℤ))
namespace Sim
inductive Stage (M : Model ρ) | tossed | planned (p : Plan M) | placed (z : Option (Vec 5 ℤ))
/-- The known pieces with the image of the hidden piece, the attempts, the values that were written, and whether a loop ran out. -/
structure State (M : Model ρ) where
  (key : Option (M.Rest × Vec 6 Fq)) (attempts : List (M.Kind × M.Known × Stage M)) (placed : List Bytes) (written : Bytes → Option Out) (lost : Bool)
def read (hash : Bytes → P Out) (σ : State M) (y : Bytes) : P Out := (σ.written y).elim (hash y) pure
def cellsAt (w : Vec 6 Fq) (u : Vec 5 ℤ) : Cells := Rime.cells A ρ.hid (w + A.app (modq u))
/-- Uniform values for the hidden groups in G. -/
def values (G : Finset (Fin 3)) : PMF (Fin 3 → ρ.Value) := each 3 fun g => if g ∈ G then unif _ else pure 0
variable (hash : Bytes → P Out) (r : M.Rest) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)
/-- At most n trials with the shift u. A trial draws an index with its value, so a challenge, then all images but one and the response, and solves for the last
image. It ends the loop if the pick is the drawn index and a coin of the bias rate falls. -/
def again (u : Vec 5 ℤ) : ℕ → P (Option (Plan M))
  | 0 => pure none
  | n + 1 => do
    let (J, out) ← sample (unif (Fin 8 × Out)); let c := sampleInBall (← hash (take 48 out))
    let v ← sample (values ((M.hidden k).erase (M.lead k)))
    let t := scale c star + ∑ g ∈ (M.hidden k).erase (M.lead k), ρ.point (v g)
    (← sample (drawOn ρ A #(M.hidden k) (M.centre r k c) t)).elim (pure none) fun z => do
      let v := update v (M.lead k) (ρ.value (image A z - t)); let w := M.sum A k x off v
      let o := update (← sample (unif (Fin 8 → Out))) J out
      let cs ← each 8 fun j => sampleInBall <$> hash (take 48 (o j))
      if ρ.choose M.f (star + image A (M.rest r)) (cellsAt (ρ := ρ) A w u) cs = some J ∧ (← sample (coin (M.rate A r k x c))) then
        pure (some ⟨v, w, some u, o, some ⟨take 48 out, c⟩, some z.1⟩)
      else again u n
/-- One attempt. A uniform trial is kept unless it passes. -/
def plan : P (Option (Plan M)) := do
  let v ← sample (values (M.hidden k)); let w := M.sum A k x off v
  let o ← sample (unif (Fin 8 → Out))
  (← sample M.shift).elim (pure (some ⟨v, w, none, o, none, none⟩)) fun u => do
    let p ← ρ.pickOn M.f hash (star + image A (M.rest r)) (cellsAt (ρ := ρ) A w u) o
    if ← sample (p.elim (pure false) fun p => coin (M.rate A r k x p.c)) then again A hash r star k x off u M.trials
    else pure (some ⟨v, w, some u, o, p, none⟩)
/-- Writes the eight values. -/
def write (T : Bytes → Option Out) (y : Fin 8 → Bytes) (o : Fin 8 → Out) : Bytes → Option Out :=
  fun z => if h : ∃ j, y j = z then some (o h.choose) else T z
/-- The answers, where img gives the image of the hidden piece from the known pieces. -/
def answer (img : M.Rest → Vec 6 Fq) : (c : Call M) → State M → P (c.Reply × State M)
  | .hash y, σ => (·, σ) <$> read hash σ y
  | .deal r, σ => pure (if σ.key.isSome then (none, σ) else (some (img r), { σ with key := some (r, img r) }))
  | .toss k, σ => if σ.key.isSome ∧ σ.attempts.length < M.cap then
      (fun x => (some x, { σ with attempts := σ.attempts ++ [(k, x, .tossed)] })) <$> sample M.known else pure (none, σ)
  | .complete j off, σ => match σ.key, σ.attempts[j]? with
    | some (r, star), some (k, x, .tossed) => (·.elim (none, { σ with attempts := σ.attempts.set j (k, x, .placed none), lost := true }) fun p =>
        (some p.v, { σ with attempts := σ.attempts.set j (k, x, .planned p) })) <$> plan A hash r star k x off
    | _, _ => pure (none, σ)
  | .place j mu, σ => pure <| match σ.attempts[j]? with
    | some (k, x, .planned p) => if mu.length = 64 then (some (p.u, p.pick, p.z.isSome), { σ with
          attempts := σ.attempts.set j (k, x, .placed p.z), placed := mu :: σ.placed
          written := p.u.elim σ.written fun u => write σ.written (inputs mu (cellsAt (ρ := ρ) A p.w u)) p.o })
      else (none, σ)
    | _ => (none, σ)
  | .release j, σ => pure (match σ.attempts[j]? with | some (_, _, .placed z) => z | _ => none, σ)
def start : State M := ⟨none, [], [], fun _ => none, false⟩
end Sim
variable (B : Caller M)
/-- **To MLWE.** The sample is the image of the hidden piece. The distinguisher accepts on a forgery, with no key check, unless a loop ran out. -/
def toKey : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let (o, σ) ← (B a).serve (Sim.answer a.2 call fun _ => b) Sim.start
  σ.key.elim (pure False) fun k => (¬ σ.lost ∧ · = true) <$> forged (Sim.read call σ) (.of a (k.2 + image a.2 (M.rest k.1))) σ.placed o
/-- **To SelfTargetMSIS.** The target is the vector t of the key, and the solution is read off the forgery. -/
def toTarget (a : Rho × Mat) (t : Vec 6 Fq) : P World.Target := do
  let (o, σ) ← (B a).serve (Sim.answer a.2 call fun r => t - image a.2 (M.rest r)) Sim.start
  (fun y => (y.1, y.2.1, o.2.z)) <$> recompute (Sim.read call σ) (.of a t) o.1 o.2
end Ogive.Core
