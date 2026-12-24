import Common.Hops.Statement.Boxes
import Common.Smoothing.Proof.Kernel
import Moulin.Model.Numbers
import Moulin.Model.Problems
import Moulin.Model.Window.Gate
import Moulin.Proof.Lines.Chain.Box
/-! # From the ideal signer to MLWE and SelfTargetMSIS

The simulated signer works from A and t alone. It draws the values of H and the response first and writes H at the 16
points of each attempt. A key keeps one parameter set.

The solvers are the programs written here. Calls are counted and running time is not. They draw from exact
distributions, among them a coin whose bias is a sum over the accepted values; no method for it is stated here. The
bound is never below keys times the charged blocks times eps, which on lines is about 2^-130 or 2^-128 at 2^60 attempts under
one key. -/
open Common Shared.Gauss.Numbers Moulin.Proof.Window
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box
open Shared.Gauss (Chal Key selfTarget)
open Common (Game Layer Gains Nothing Closed Sends odds)
open Common.Hop (lower)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
open Moulin.Sampler (weights spread)
variable (C : Caps)

theorem _root_.Moulin.Proof.Lines.Class.stock_cases (cls : Class) :
    (∃ w d : (ℕ × ℕ) × ℕ × ℕ, cls.row = { Class.c32.stock with wlo := w.1.1, whi := w.1.2, d1 := d.1, d2 := d.2 }) ∨
    ∃ w d : (ℕ × ℕ) × ℕ × ℕ, cls.row = { Class.c128.stock with wlo := w.1.1, whi := w.1.2, d1 := d.1, d2 := d.2 } := by
  rcases h : Kit.base cls with _ | _
  · exact .inl ⟨((Kit.win cls), 0), Kit.dith cls, by simp only [Class.row, h]⟩
  · exact .inr ⟨((Kit.win cls), 0), Kit.dith cls, by simp only [Class.row, h]⟩

theorem _root_.Moulin.Proof.Lines.Class.lift_pos (cls : Class) : 0 < cls.row.lift1 ∧ 0 < cls.row.lift2 := by
  rcases Class.stock_cases cls with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rw [e] <;> simp [Class.stock]

def one : Caps := { C with keys := 1 }
def below {α : Type} (p : X α) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) α := p.via fun z => call (Sum.inl (Call.ora z))
def toOne (r : ℕ) : Layer Unit Call.Reply Output Unit Call.Reply Output where
  σ := List KeyState
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), [])
  host
    | .ora z, l => .ask (.inl (.ora z)) fun v => .ret (v, l)
    | .key cls, l => if l.length = r ∧ r < C.keys then
        .ask (.inl (.key cls)) fun _ => .ret (some r, l ++ [⟨cls, 0, [], none, none, ⟨[], [], []⟩⟩])
      else below (answer C (step C) (.key cls) l)
    | .under κ y, l => if κ = r then .ask (.inl (.under 0 y)) fun v => .ret (v, l)
      else below (answer C (step C) (.under κ y) l)
  last o _ := pure ⟨o.forgery.bind fun f => if f.1 = r then some (0, f.2) else none,
    (o.guesses.filter (·.1 = r)).map fun g => (0, g.2)⟩

/-- The calls on one key with A given: the hash, the opening of t, and the calls on attempts. -/
inductive Ask | f (y : Bytes) | opens (cls : Class) (rho : Shared.Gauss.Key) | use (u : Use)
abbrev Ask.Reply : Ask → Type | f _ => Out | opens .. => Option (Vec 6 Fq) | use u => Option u.Value
def Ask.isOra : Ask → Bool | f _ => true | _ => false
/-- The output of an adversary for one key: a forgery, if any, and a list of guessed keys. -/
abbrev Claim := Option (Bytes × Sig) × List Pair
abbrev Inner := Mat → Prog Ask Ask.Reply Claim
/-- The moves of key generation with no key. If coins are given, they are those of the first run. -/
def moves {Q : Type} {R : Q → Type} (ω₀ : Option Omega) : (x : Step) → KeyState → Prog Q R (Option (x.Value × KeyState))
  | .mask j rid, k => if k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome) then
      (fun D => some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] })) <$> sample (each _ fun _ => gauss sW)
    else pure none
  | .seed j, k => match k.runs.lookup j with
    | some x@{ ω := none, .. } => (fun ω => some (ω, k.put j { x with ω := ω })) <$>
        (if j = 0 then ω₀ else none).elim (sample (unif Omega)) pure
    | _ => pure none
  | .sums j, k => match k.runs.lookup j with
    | some x@{ ω := some _, Xi := none, .. } =>
      (fun Xi => some (Xi, k.put j { x with Xi := Xi })) <$> sample (each _ fun _ => gauss sW)
    | _ => pure none
  | _, _ => pure none
/-- t plus a multiple of q. -/
def raised (T : Vec 6 Fq) (U : Quotient) : Vec 6 Fp := fun c => ((T c).val + q * (U c).val : ℕ)
def toCore : Layer Unit Call.Reply Output Mat Ask.Reply Claim where
  σ := Mat × Omega × Option KeyState
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first A := (fun ω => ((), A, ω, none)) <$> sample (unif Omega)
  host
    | .ora (.h y), s => .ask (.inl (.f y)) fun o => .ret (o, s)
    | .ora (.a rho), s => if rho = rhoOf s.2.1 then .ret (s.1, s) else .ask (.inr (.a rho)) fun o => .ret (o, s)
    | .ora (.tie rid ω), s => .ask (.inr (.tie rid ω)) fun o => .ret (o, s)
    | .key cls, (A, ω, k) => pure <| match k with
      | none => (some 0, A, ω, some ⟨cls, 0, [], none, none, ⟨[], [], []⟩⟩)
      | some _ => (none, A, ω, k)
    | .under 0 (.use u), s => .ask (.inl (.use u)) fun v => .ret (v, s)
    | .under 0 .publish, (A, ω, some k) => match k.runs.lookup 0, k.shown with
      | some { ω := some _, .. }, none => .ask (.inl (.opens k.cls (rhoOf ω))) fun
        | some T => .draw (unif Quotient) fun U => .ret (some ((true, true), raised T U), A, ω,
            some { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) })
        | none => .ret (none, A, ω, some k)
      | _, _ => pure (none, A, ω, some k)
    | .under 0 x, (A, ω, some k) =>
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> moves C (some ω) x k
    | .under .., s => pure (none, s)
  last o _ := pure (o.forgery.bind fun f => if f.1 = 0 then some f.2 else none, (o.guesses.filter (·.1 = 0)).map (·.2))

/-- The points of H that a solver has programmed. -/
abbrev Cover := Bytes → Option Out
/-- Reads `H` at `y`: a written value if there is one, and else the oracle. -/
def read (set : Cover) (y : Bytes) : Common.P Out := (set y).elim (call y) pure
/-- Writes `o j` at the point `y j`, in order. -/
def Cover.put (set : Cover) (y : Fin 16 → Bytes) (o : Fin 16 → Out) : Cover :=
  (List.finRange 16).foldl (fun T j => update T (y j) (some (o j))) set
variable (r : Row)
/-- A simulated block: a nonce of the right distribution and a uniform opened value for each attempt, with no coins or
dithers. -/
def made (p : Kit.Pub) (a : Slot → Both Fp) : PMF (Slot → Attempt) := (unif (Kit.Sec × (Slot → Both Fp))).map fun x i =>
  ⟨Kit.src.nonce p x.1 i, 0, 0, a i, (fun k => ((x.2 i).1 k).valMinAbs, fun k => ((x.2 i).2 k).valMinAbs), 0, .made⟩
/-- The centre of the rounded nonce, given the nonce and the residue. -/
def centre (τ : Attempt) : RealPair :=
  (fun k => (q * (r.lift1 * τ.x.1 k + (-(r.lift1 * τ.a.1 k)).val) + τ.e.1 k : ℤ) / P,
    fun k => (q * (r.lift2 * τ.x.2 k + (-(r.lift2 * τ.a.2 k)).val) + τ.e.2 k : ℤ) / P)
/-- The deviation of a sampler, divided by `P`. -/
def width (d : ℕ × ℕ) : ℝ := spread 13.2 (weights d.1 d.2) / P
/-- The variance of a coordinate of the nonce, and its ratio to the variance of the normal part of the dither. -/
def constants : Cst := ⟨Kit.src.variance, Kit.src.split, 0, 0, 0, 0, 0, 0, 0, 0, Kit.var_pos, Kit.split_pos⟩
/-- The chance that b = 1 under v, which does not depend on the key. It is written as a sum over all values modulo P. -/
def rate (gv : Fp) : ℝ := Cid constants *
  ∑ y : Fp with Accepts r gv (gv - y), Real.exp (-(y.val : ℝ) / constants.nat)
/-- The simulated calls on attempts. The commitment draws the values of H and then Z, and puts w = A Z1 + Z2 - c t, or a
uniform w if no challenge passes the filter. The release accepts with the public chance. -/
def simulate (pk : PK) (T : Vec 6 Fq) : (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
  | .draw no, (t, set) => if t.drawn.lookup no = none ∧ t.drawn.length < C.blocks then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] }, set)) <$> sample (unif Kit.Pub)
    else pure none
  | .block no a, (t, set) => match t.drawn.lookup no with
    | some p => if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then
        (fun τ => some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }, set)) <$> sample (made p a)
      else pure none
    | none => pure none
  | .commit no i m aw sh, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (read set) pk m; let o ← sample (unif (Fin 16 → Out))
        let c ← each 16 fun j => sampleInBall <$> read set (take 48 (o j))
        let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
        let w ← (first c).elim (sample (unif _)) fun j => pure (Common.image pk.A Z - scale (c j) T)
        let wt := digits w aw sh; let p := (first c).map fun j => ⟨least r pk.A wt j, take 48 (o j), c j⟩
        pure (some (w, { t.put no i { τ with y := Z, stage := .opened mu w p } with mus := mu :: t.mus },
          set.put (points r pk.A mu wt) o))
      else pure none
    | _ => pure none
  | .test no i c, (t, set) => match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } =>
      (fun gv => some (gv, t.put no i { τ with stage := .gated mu w p c gv }, set)) <$> sample (unif Fp)
    | _ => pure none
  | .release no i, (t, set) => match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c gv, .. } => if p.c = c then
        (fun acc => some (if acc then some (modq τ.y.1) else none, t.put no i { τ with stage := .done }, set)) <$>
          sample (coin (rate r gv))
      else pure none
    | _ => pure none
/-- The simulator's state: the matrix, `t`, the parameter set and `ρ` once named, the attempts and the written values of
`H`. -/
structure State where (A : Mat) (T : Vec 6 Fq) (named : Option (Class × Shared.Gauss.Key)) (tries : Attempts) (set : Cover)
/-- The state before any call. -/
def State.start (A : Mat) (T : Vec 6 Fq) : State := ⟨A, T, none, ⟨[], [], []⟩, fun _ => none⟩
/-- The public key under `ρ`. -/
def State.pk (s : State) (rho : Shared.Gauss.Key) : PK := ⟨rho, s.A, high s.T⟩
/-- The answers for one key, for any code of the calls on attempts. -/
def reply (code : Row → PK → Vec 6 Fq → (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))) :
    (x : Ask) → State → Common.P (x.Reply × State)
  | .f y, s => (·, s) <$> read s.set y
  | .opens cls rho, s => pure (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s))
  | .use u, s => match s.named with
    | some (cls, rho) => (fun | some x => (some x.1, { s with tries := x.2.1, set := x.2.2 }) | none => (none, s)) <$>
        code cls.row (s.pk rho) s.T u (s.tries, s.set)
    | none => pure (none, s)
/-- The verdict against the simulator, which reads `H` through its written values. -/
def ending (o : Claim) (s : State) : Common.P Bool := s.named.elim (pure false) fun n => do
  let forged ← o.1.elim (pure false) fun f => forges (read s.set) (s.pk n.2) s.tries.mus f.1 f.2
  pure (forged || decide (∃ g ∈ o.2, Finds s.A s.T g))

/-- Decision MLWE on a uniform 6 by 5 matrix, with secret and error from the distribution of FIPS 204: the instance of
ML-DSA-65. -/
def mlwe (D : Mat × Vec 6 Fq → Closed Bool) : ℝ :=
  |odds (do let A ← sample (unif Mat); D (A, Common.image A (← sample keyLaw))) - odds (do D (← sample (unif _)))|
def toKey : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) Nothing Bool where
  σ := State
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first i := pure (i.1, .start i.1 i.2)
  host x s := lower (reply (simulate C) x s)
  last o s := lower (ending o s)
/-- A program on `H`, as code of a layer with no oracle of its own. -/
def upper {α : Type} (p : Common.P α) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α := p.via fun y => call (Sum.inl y)
def toSis : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) where
  σ := State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.1, .start i.1 i.2)
  host x s := upper (reply (simulate C) x s)
  last o s := upper <| match s.named, o.1 with
    | some n, some f => (fun x => (x.1, x.2.1, f.2.z)) <$> recompute (read s.set) (s.pk n.2) f.1 f.2
    | _, _ => pure ([], 0, 0)

open scoped ENNReal
/-- The constants of the rejection theorem for the nonce's distribution. -/
structure Constants where (a : ℕ) (s0 σ eps B0 : ℝ) (D : ℝ≥0∞) (charged : ℕ → ℕ → ℕ)
/-- The bound on the real chance of an event of simulated chance ε, for n blocks and Q uses. -/
def Constants.bound (L : Constants) (n Q : ℕ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (L.s0 ^ L.charged n Q * L.σ ^ Q) ^ (1 / (L.a : ℝ)) * ε ^ (((L.a : ℝ) - 1) / L.a) +
    (L.charged n Q : ℝ≥0∞) * ENNReal.ofReal L.eps
/-- The rejection theorem holds for the nonce at the constants L. -/
def Rejects (L : Constants) : Prop := 1 ≤ L.s0 ∧ 1 ≤ L.σ ∧ 0 ≤ L.eps ∧ 2 ≤ L.a ∧ (∀ n Q, L.charged n Q ≤ n) ∧
  MoulinTracked.Rejection.Bounded Kit.src L.B0 L.D L.bound fun _ _ => True
/-- The acceptance test under the key s, as the rejection theorem reads it: the shift and the two chances of a pass. -/
def test (r : Row) (s : Pair) : Moulin.Rejection.Test (Fp × Chal) 1 where
  ν a := if (∃ o, a.2 = sampleInBall o) ∧ Filter a.2 then
      (fun k => (2 * r.sc1 * scale a.2 s.1 k : ℤ) / (1 - 1 / P), fun k => (2 * r.sc2 * scale a.2 s.2 k : ℤ) / (1 - 1 / P))
    else 0
  p₀ a _ := rate r a.1
  p a _ x := if (∃ o, a.2 = sampleInBall o) ∧ Filter a.2 then
      (chance (unif Coin) fun u => Accepts r a.1 (a.1 - (logRatio r x s a.2 + u.gn))).toReal
    else rate r a.1
/-- For each key that passes the key test, the acceptance test is fair and its shifts meet the cap on coordinates. -/
def Tested (L : Constants) : Prop := ∀ (cls : Class) s, InRange s → Passes cls.row s → ∃ B, 0 < B ∧ B ≤ L.B0 ∧
  MoulinTracked.Rejection.Fair Kit.src (test cls.row s) B ∧ MoulinTracked.Rejection.Flat (test cls.row s) L.D

/-- The chance of an unfair table of tie weights. -/
def eTable : ℝ := Real.exp (-2 ^ 28)
/-- The chance that A fails the smoothing bound or that two offsets give one w1. -/
def eMatrix : ℝ := 2 / 2 ^ 200 + 1 / 2 ^ 4400
/-- The chance that a uniform t has a preimage in range. -/
def eKey : ℝ := 9 ^ 1280 * 9 ^ 1536 / q ^ 1536
/-- The chance of guessing one programmed point of H, which needs the high bits of w. -/
def eCell : ℝ := 1 / 2 ^ 5360
/-- The Rényi moment of order a that pays for the wide masks. It takes 250,040 as the cap on the squared norm of s1, where
20,480 holds for this key. -/
def psibar (a : ℝ) : ℝ := let lam := a * (a - 1) / (2 * sW ^ 2); let x := 1 - 2 * lam * (5461.25 * 250040)
  Real.exp (lam * 250040) * ((x ^ (-1 / 2 : ℝ) * Real.exp (lam * (320 * 250040) / x)) ^ 21 + 1 / 2 ^ 100)
/-- The factor of one attempt for its dither and its w. -/
def dithered : ℝ := ((1 + 2 ^ (-104.04 : ℝ)) ^ 21 * (1 + 2 ^ (-104.61 : ℝ)) ^ 20) ^ 2816 * (1 + 1 / 2 ^ 240)
/-- The factor of one attempt for drawing z first. -/
def swapped : ℝ := (1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)
variable (L : Constants)
def coreBound (v : Gains) (n : ℕ) (B : Inner) : ℝ :=
  let Y8 := mlwe ((toKey C).run B) + selfTarget ((toSis C).run B) + eKey
  let Y7 := (√(swapped ^ C.opens * Y8 + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2
  let N := L.charged C.blocks C.opens
  eMatrix + dithered ^ (Kit.m * C.blocks) *
    ((L.s0 ^ N * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * Y7 ^ (((L.a : ℝ) - 1) / L.a) + N * L.eps)
/-- The sum over keys. It is never below keys times the least of blocks and attempts times eps. -/
def bound (a : ℝ) (v : Gains) (M : ℕ) (B : Caller) : ℝ := ∑ κ ∈ range C.keys, (eTable + psibar a ^ ((1 + C.resharings) / a) *
  coreBound C L v (34 * (C.opens + M) + 74) ((toCore C).run ((toOne C κ).run B)) ^ (1 - 1 / a))
def gain (lift : ℕ) : ℝ := q * lift / P * √(Kit.src.variance / Kit.src.split)
def floors (cls : Class) : ℝ × ℝ := ((Kit.floors cls).1, (Kit.floors cls).2)
def Apart (A : Mat) : Prop := ∀ wt k k', k ≠ k' → bucket (moved A wt k) ≠ bucket (moved A wt k')
def Good (cls : Class) (A : Mat) : Prop := Smoothing.Good ((floors cls).1 ^ 2) ((floors cls).2 ^ 2) A ∧ Apart A
def Fits : Prop := ∀ cls : Class, (0 < (floors cls).1 ∧ (floors cls).1 ^ 2 + gain cls.row.lift1 ^ 2 ≤ width cls.row.d1 ^ 2 ∧
  1 ≤ cls.row.d1.1 ∧ cls.row.d1.2 ≤ Sampler.w (cls.row.d1.1 + 1) ∧ (weights cls.row.d1.1 cls.row.d1.2).length ≤ 21) ∧
  (0 < (floors cls).2 ∧ (floors cls).2 ^ 2 + gain cls.row.lift2 ^ 2 ≤ width cls.row.d2 ^ 2 ∧
  1 ≤ cls.row.d2.1 ∧ cls.row.d2.2 ≤ Sampler.w (cls.row.d2.1 + 1) ∧ (weights cls.row.d2.1 cls.row.d2.2).length ≤ 21)
def Matrices : Prop := chance (unif Mat) (fun A => ∃ cls, ¬ Good cls A) ≤ ENNReal.ofReal eMatrix
def Premises (L : Constants) : Prop := Rejects L ∧ Tested L
/-- A claim for all caps, all constants that meet the premises, and all orders up to `2^16`. -/
def Each (claim : Caps → Constants → ℝ → Prop) : Prop :=
  ∀ C L a, Premises L → Fits → Matrices → 1 < a → a ≤ 2 ^ 16 → claim C L a
/-- A win against the ideal signer is at most the bound, for each caller whose gains and messages are bounded. -/
def Bound : Prop := Each fun C L a => ∀ B v M, v.Bounds Call.isOra B → Sends Call.isOra B M →
  (signs C).chance B ≤ bound C L a v M B
def Counted : Prop := Each fun C L a => ∀ B n M, (∀ i, Law.Calls Call.isOra (B i) n) → Sends Call.isOra B M →
  (signs C).chance B ≤ bound C L a (Gains.counted n) M B
def Quantum : Prop := Each fun C L a => ∀ (B : Quantum.Attacker Unit Call Call.Reply Output) n d h M,
  B.Caps Call.isOra 1 n d h → Sends Call.isOra B.shadow M →
  (signs C).chance B.shadow ≤ bound C L a (Gains.quantum n d h) M B.shadow
def Host : Prop := ∀ C z l, (signs C).host (.ora z) l = .ask (.inr z) fun o => .ret (o, l)

/-- At most 16 written values for each commitment, and no more commitments than the cap. -/
def Small (s : State) : Prop :=
  {y | s.set y ≠ none}.encard ≤ (16 * s.tries.mus.length : ℕ) ∧ s.tries.mus.length ≤ C.opens
def reading (set : Cover) : (x : Ask) → Common.P x.Reply | .f y => read set y | .opens .. => pure none | .use _ => pure none
/-- How each layer passes calls of oracles on, and how many calls each step makes. It counts calls alone, so it does not
bound the work of a solver. -/
def Profiles : Prop := ∀ C,
  (∀ κ, (∃ ans, (toOne C κ).Reads Call.isOra Call.isOra (fun _ => ()) ans id) ∧
    (toOne C κ).Steps Call.isOra (Sum.elim Call.isOra fun _ => true) (fun _ => True) 34 ∧
    (toOne C κ).Steps Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1) ∧
  (∃ ans, (toCore C).Reads Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) ans (max · 1)) ∧
  (toCore C).Steps Call.isOra (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 0 ∧
  (toCore C).Steps Call.isOra (onBelow (!Ask.isOra ·)) (fun _ => True) 1 ∧
  (toKey C).Reads Ask.isOra (fun _ => false) (·.set) (fun d x => lower (reading d x)) (fun _ => 1) ∧
  (toKey C).Steps Ask.isOra (fun _ => true) (Small C) 18 ∧
  (toSis C).Reads Ask.isOra (fun _ => true) (·.set) (fun d x => upper (reading d x)) id ∧
  (toSis C).Steps Ask.isOra (fun _ => true) (Small C) 18
end Moulin.Proof.Lines.Chain
