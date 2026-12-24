import Moulin.Model.Reduction
import MoulinMajority.Model.IdealSigner
/-! # From the ideal signer to MLWE and SelfTargetMSIS

Two layers stand between a caller of the ideal signer and a solver. oneKey keeps one key for the functionality below
and runs the others itself. keyFree answers key generation with no key: it plants the matrix A at ρ, shows both bits
of the key test as 1, and shows the public vector t plus a uniform multiple of q. The solvers then simulate all
attempts from t alone. They program H at the 16 candidate points of an attempt, draw z from a discrete Gaussian around
a fresh nonce, set w = A z1 + z2 - c t, and draw v and the accept bit with no key. The rejection theorem pays for this
change.

Calls are counted and running time is not. The solvers draw from exact distributions. The bound is never below keys
times the least of blocks and attempts times 2^-199. -/
open Common Moulin.Proof Moulin.Proof.Chain
noncomputable section
namespace MoulinMajority.Reduction
open Classical Finset Function Shared.Games Common Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss (Chal Key selfTarget)
open Common (Game Layer Gains Nothing Closed Sends odds)
open Common.Hop (lower)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
open Moulin.Sampler (weights spread)
variable (C : Caps)

/-- Oracle code, whose calls go to the ideal signer below. -/
def below {α : Type} (p : X α) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) α := p.via fun z => call (Sum.inl (Call.ora z))
/-- Key number r goes to the functionality below, and the layer runs all other keys itself. -/
def oneKey (r : ℕ) : Layer Unit Call.Reply Output Unit Call.Reply Output where
  σ := List KeyState
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), [])
  host
    | .ora z, l => .ask (.inl (.ora z)) fun v => .ret (v, l)
    | .key cls, l => if l.length = r ∧ r < C.keys then
        .ask (.inl (.key cls)) fun _ => .ret (some r, l ++ [⟨cls, 0, [], none, none, ⟨[], []⟩⟩])
      else below (answer C (step C) (.key cls) l)
    | .under κ y, l => if κ = r then .ask (.inl (.under 0 y)) fun v => .ret (v, l)
      else below (answer C (step C) (.under κ y) l)
  last o _ := pure ⟨o.forgery.bind fun f => if f.1 = r then some (0, f.2) else none,
    (o.guesses.filter (·.1 = r)).map fun g => (0, g.2)⟩

/-- The calls of the core game on one key with A given: the hash H, the publication of t, and calls on attempts. -/
inductive Ask | hashCall (y : Bytes) | publish (cls : Moulin.Proof.Class) (rho : Key) | use (u : Use)
/-- An answer of H, the vector t, or the reply on an attempt. -/
abbrev Ask.Reply : Ask → Type | hashCall _ => Out | publish .. => Option (Vec 6 Fq) | use u => Option u.Value
/-- The calls of H. -/
def Ask.isOra : Ask → Bool | hashCall _ => true | _ => false
/-- An adversary for one key, which gets the matrix. -/
abbrev Inner := Mat → Prog Ask Ask.Reply Claim
/-- The openings of key generation, drawn with no key. -/
def keygenFree {Q : Type} {R : Q → Type} (ω₀ : Option Omega) : (x : Step) → KeyState → Prog Q R (Option (x.Value × KeyState))
  | .mask j sid, k => if k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome) then
      (fun D => some (D, { k with runs := k.runs ++ [(j, ⟨sid, D, none, none⟩)] })) <$> sample (each _ fun _ => gauss sW)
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
/-- The layer that answers key generation with no key. -/
def keyFree : Layer Unit Call.Reply Output Mat Ask.Reply Claim where
  σ := Mat × Omega × Option KeyState
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first A := (fun ω => ((), A, ω, none)) <$> sample (unif Omega)
  host
    | .ora (.h y), s => .ask (.inl (.hashCall y)) fun o => .ret (o, s)
    | .ora (.a rho), s => if rho = rhoOf s.2.1 then .ret (s.1, s) else .ask (.inr (.a rho)) fun o => .ret (o, s)
    | .ora (.tie sid ω), s => .ask (.inr (.tie sid ω)) fun o => .ret (o, s)
    | .key cls, (A, ω, k) => pure <| match k with
      | none => (some 0, A, ω, some ⟨cls, 0, [], none, none, ⟨[], []⟩⟩)
      | some _ => (none, A, ω, k)
    | .under 0 (.use u), s => .ask (.inl (.use u)) fun v => .ret (v, s)
    | .under 0 .publish, (A, ω, some k) => match k.runs.lookup 0, k.shown with
      | some { ω := some _, .. }, none => .ask (.inl (.publish k.cls (rhoOf ω))) fun
        | some T => .draw (unif Moulin.Proof.Quotient) fun U => .ret (some ((true, true), raised T U), A, ω,
            some { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) })
        | none => .ret (none, A, ω, some k)
      | _, _ => pure (none, A, ω, some k)
    | .under 0 x, (A, ω, some k) =>
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> keygenFree C (some ω) x k
    | .under .., s => pure (none, s)
  last o _ := pure (o.forgery.bind fun f => if f.1 = 0 then some f.2 else none, (o.guesses.filter (·.1 = 0)).map (·.2))

variable (r : Row)
/-- The calls on attempts, simulated from t alone. -/
def simulate (pk : PK) (T : Vec 6 Fq) : (u : Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))
  | .block no a, (t, set) => if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then
      (fun τ => some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }, set)) <$> sample (made a)
    else pure none
  | .commit no i m W, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (Chain.read set) pk m; let o ← sample (unif (Fin 16 → Out))
        let c ← each 16 fun j => sampleInBall <$> Chain.read set (take 48 (o j))
        let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
        let w ← (first c).elim (sample (unif _)) fun j => pure (Common.image pk.A Z - scale (c j) T)
        let wt := enc' 14 (w + W); let p := (first c).map fun j => ⟨least r pk.A wt j, take 48 (o j), c j⟩
        pure (some (w, { t.put no i { τ with y := Z, stage := .opened mu w p } with mus := mu :: t.mus },
          set.put (points r pk.A mu wt) o))
      else pure none
    | _ => pure none
  | .test no i c, (t, set) => match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } =>
      (fun testVal => some (testVal, t.put no i { τ with stage := .gated mu w p c testVal }, set)) <$> sample (unif Moulin.Fp)
    | _ => pure none
  | .release no i, (t, set) => match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c testVal, .. } => if p.c = c then
        (fun accept => some (if accept then some (modq τ.y.1) else none, t.put no i { τ with stage := .done }, set)) <$>
          sample (coin (rate r testVal))
      else pure none
    | _ => pure none
/-- The answers of the core game, for any code of the calls on attempts. -/
def reply (code : Row → PK → Vec 6 Fq → (u : Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))) :
    (x : Ask) → State → P (x.Reply × State)
  | .hashCall y, s => (·, s) <$> Chain.read s.set y
  | .publish cls rho, s => pure (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s))
  | .use u, s => match s.named with
    | some (cls, rho) => (fun | some x => (some x.1, { s with tries := x.2.1, set := x.2.2 }) | none => (none, s)) <$>
        code cls.row (s.pk rho) s.T u (s.tries, s.set)
    | none => pure (none, s)
/-- The distinguisher for decision MLWE. It keeps H as an oracle of its own, and outputs whether the caller won. -/
def toMLWE : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) Nothing Bool where
  σ := State
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first i := pure (i.1, .start i.1 i.2)
  host x s := lower (reply (simulate C) x s)
  last o s := lower (ending o s)
/-- The solver for SelfTargetMSIS. It passes each call at a point that it has not programmed to the problem's hash. -/
def toSelfTarget : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) where
  σ := State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.1, .start i.1 i.2)
  host x s := upper (reply (simulate C) x s)
  last o s := upper <| match s.named, o.1 with
    | some n, some f => (fun x => (x.1, x.2.1, f.2.z)) <$> recompute (Chain.read s.set) (s.pk n.2) f.1 f.2
    | _, _ => pure ([], 0, 0)

variable (L : Constants)
/-- The bound on the core game, where n counts the reduction's own oracle calls. The power 511/512 comes from the
rejection theorem. -/
def coreBound (v : Gains) (n : ℕ) (B : Inner) : ℝ :=
  let Y8 := mlwe ((toMLWE C).run B) + selfTarget ((toSelfTarget C).run B) + eKey
  let Y7 := (√(swapped ^ C.opens * Y8 + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2
  let N := min C.blocks C.opens
  eMatrix + dithered ^ (4 * C.blocks) *
    ((L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * Y7 ^ (511 / 512 : ℝ) + N * L.eps)
/-- The bound for a caller with M messages: a sum over keys, where the power 1 - 1/a pays for the wide masks of key
generation. -/
def bound (a : ℝ) (v : Gains) (M : ℕ) (B : Caller) : ℝ := ∑ κ ∈ range C.keys, (eTable + psibar a ^ ((1 + C.resharings) / a) *
  coreBound C L v (34 * (C.opens + M) + 74) ((keyFree C).run ((oneKey C κ).run B)) ^ (1 - 1 / a))
/-- The bound holds for each caller whose gains in the generic oracle games are at most v. -/
def Bound : Prop := Each fun C L a => ∀ B v M, v.Bounds Call.isOra B → Sends Call.isOra B M →
  (idealGame C).chance B ≤ bound C L a v M B
/-- It holds for classical callers with n oracle calls. -/
def Counted : Prop := Each fun C L a => ∀ B n M, (∀ i, Law.Calls Call.isOra (B i) n) → Sends Call.isOra B M →
  (idealGame C).chance B ≤ bound C L a (Gains.counted n) M B
/-- It holds for callers that query the oracles in superposition. -/
def Quantum : Prop := Each fun C L a => ∀ (B : Quantum.Attacker Unit Call Call.Reply Output) n d h M,
  B.Caps Call.isOra 1 n d h → Sends Call.isOra B.shadow M →
  (idealGame C).chance B.shadow ≤ bound C L a (Gains.quantum n d h) M B.shadow
/-- The functionality answers an oracle call by one call at the same point, with no change of state. -/
def OraclesForwarded : Prop := ∀ C z l, (idealGame C).host (.ora z) l = .ask (.inr z) fun o => .ret (o, l)

/-- The solver's routine for a call of H, which reads the written values first. -/
def reading (set : Cover) : (x : Ask) → P x.Reply | .hashCall y => Chain.read set y | .publish .. => pure none | .use _ => pure none
/-- What each layer reads at an oracle call, and how many calls of its own it makes. -/
def Profiles : Prop := ∀ C,
  (∀ κ, (∃ ans, (oneKey C κ).Reads Call.isOra Call.isOra (fun _ => ()) ans id) ∧
    (oneKey C κ).Steps Call.isOra (Sum.elim Call.isOra fun _ => true) (fun _ => True) 34 ∧
    (oneKey C κ).Steps Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1) ∧
  (∃ ans, (keyFree C).Reads Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) ans (max · 1)) ∧
  (keyFree C).Steps Call.isOra (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 0 ∧
  (keyFree C).Steps Call.isOra (onBelow (!Ask.isOra ·)) (fun _ => True) 1 ∧
  (toMLWE C).Reads Ask.isOra (fun _ => false) (·.set) (fun d x => lower (reading d x)) (fun _ => 1) ∧
  (toMLWE C).Steps Ask.isOra (fun _ => true) (Chain.Small C) 18 ∧
  (toSelfTarget C).Reads Ask.isOra (fun _ => true) (·.set) (fun d x => upper (reading d x)) id ∧
  (toSelfTarget C).Steps Ask.isOra (fun _ => true) (Chain.Small C) 18
/-- The bound, its classical and quantum forms, and the shapes of the game and of the layers. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ OraclesForwarded ∧ Profiles

end MoulinMajority.Reduction
