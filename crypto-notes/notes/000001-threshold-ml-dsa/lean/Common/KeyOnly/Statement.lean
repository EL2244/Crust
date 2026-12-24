import Common.Hardness
import Common.Hops.Gains
/-! # A signer that can be simulated from the public key

Many threshold signers for the stock verifier do not sign as the standard does. What they show can still be produced from
the public vector `t` alone, by a simulator that chooses the value of the hash at the points where it signs. A forger
against such a signer gives a key-only forger under a key of the same distribution.

The signer here is an ideal functionality: channels and secure computation have been replaced by their ideal forms, and
the adversary speaks to one program that holds the key. It runs key generation, resharing and signing on the calls that
the design defines, and shows the seed, the matrix and `t` in its replies. The simulator is part of the reduction, so the
claims say something only for simulators that run fast: `t` fixes the secret, and a search would simulate any signer.

The model has one key, drawn before the adversary moves, with no term that the adversary adds. The forger learns the public
key from the signer's replies alone, so an instance must show it there. Closeness is statistical, and must hold for every
function on commitment hashes and every number of messages. Running time is counted in `Cost/Statement/Recipe`, for simulators with
finite draws that are given as code, and quantum calls in `Quantum/Lift/Statement/Recipe`. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal

/-- The high part `w₁` of a commitment. -/
abbrev High := Vec 6 (ZMod 16)
/-- The seed with its matrix, and the secret. -/
abbrev Key := (Rho × Mat) × Pair
/-- The seed with its matrix, and `t`. -/
abbrev Public := (Rho × Mat) × Vec 6 Fq
def Key.pub (k : Key) : Public := (k.1, image k.1.2 k.2)
def Public.pk (k : Public) : PK := .of k.1 k.2
/-- The candidates for `w₁` of one attempt, each with the value of the hash at `μ ‖ w₁`. -/
abbrev Opened := List (High × Out)
/-- The attempts that a step opened, with their messages. -/
abbrev Writes := List (Bytes × Opened)

/-- What a step of the signer asks for. `ball` reads the hash at a commitment hash, as SampleInBall does. `attempt` opens an
attempt on a message: fresh coins of the distribution `p` give the candidates for `w₁` and private data. -/
inductive Ask (S : Type) | ball (ct : Seed) | attempt (msg : Bytes) (p : PMF (List High × S))
abbrev Ask.Ans {S : Type} : Ask S → Type | .ball _ => Out | .attempt .. => Option (Opened × S)

/-- An ideal signer with its simulator. The simulator reads `t` and never the secret. It calls the hash at commitment
hashes alone, and names the values that the hash shall take at the points of the attempts that it opens. -/
structure Signer where
  (Call State Side Sim : Type) (Reply : Call → Type)
  /-- The distribution of the key. -/
  key : PMF Key
  start : State
  step : Key → (x : Call) → State → Prog (Ask Side) Ask.Ans (Reply x × State)
  /-- Key generation has ended with a key that the parties accept. -/
  valid : State → Prop
  simStart : Sim
  sim : Public → (x : Call) → Sim → Prog Seed (fun _ => Out) ((Reply x × Writes) × Sim)
/-- At most `Q` attempts are opened, each with at most `m` candidates, and no value of `w₁` is a candidate with a chance over `ε`. -/
structure Caps where (Q m : ℕ) (ε : ℝ)
/-- The game opens an attempt only within these caps, where `n` attempts were opened before. `Unguarded` removes the test
on `p` from the game. A design that draws its nonces ahead must defer the part of the draw that makes `w₁` fresh, and one that shows `w₁` before the message does not fit. -/
def Caps.Allow (C : Caps) {S : Type} (n : ℕ) (p : PMF (List High × S)) : Prop :=
  n < C.Q ∧ (∀ z ∈ p.support, z.1.Nodup ∧ z.1.length ≤ C.m) ∧ ∀ w, (p.map fun z => w ∈ z.1) True ≤ .ofReal C.ε
/-- Each call on each path of the program meets `P`, whatever the answers. -/
def Only {Q α : Type} {R : Q → Type} (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
variable (F : Signer) (C : Caps)
/-- An attempt has distinct candidates, at most `m`, and none with a chance over `ε`. -/
def Caps.Fit {S : Type} : Ask S → Prop | .ball _ => True | .attempt _ p => ∀ n < C.Q, C.Allow n p
/-- The adversary calls the hash and the signer, and outputs a message with a signature. -/
abbrev Forger := Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)

/-! ## The real game -/
/-- How the game answers the signer. It logs the message of each attempt that it opens. -/
def answer {S : Type} (pk : PK) : (y : Ask S) → List Bytes → P (y.Ans × List Bytes)
  | .ball ct, l => (·, l) <$> call (List.ofFn ct)
  | .attempt msg p, l => if C.Allow l.length p then do
      let mu ← digest call pk msg; let z ← sample p
      let o ← z.1.mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      pure (some (o, z.2), msg :: l)
    else pure (none, l)
def host (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (answer C k.pub.pk) s.2
/-- The adversary wins with a signature that the stock verifier accepts under a valid key, on a message on which no
attempt was opened. -/
def game (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (host F C k) (F.start, [])
  pure ((← accepts call 55 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)

/-! ## The premise: the simulator is close to the signer -/
/-- The candidates with fresh uniform values in place of the values of the hash. -/
def detach {S : Type} (ball : Seed → Out) : (y : Ask S) → ℕ × Writes → PMF (y.Ans × ℕ × Writes)
  | .ball ct, s => pure (ball ct, s)
  | .attempt msg p, s => if C.Allow s.1 p then do
      let z ← p; let y ← unif (Fin z.1.length → Out)
      let o := List.ofFn fun i => (z.1[i], y i)
      pure (some (o, z.2), s.1 + 1, s.2 ++ [(msg, o)])
    else pure (none, s)
/-- One step of the signer on fresh values, which it shows beside its reply. -/
def detached (ball : Seed → Out) (k : Key) (x : F.Call) (s : F.State × ℕ) : PMF ((F.Reply x × Writes) × F.State × ℕ) :=
  (lawWith (detach C ball) (F.step k x s.1) (s.2, [])).map fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)
/-- A stage `x ↦ factor · x ^ power + error` of a proof by Rényi divergence, ratio of masses or statistical distance. -/
structure Stage where (factor power error : ℝ)
def Stage.Ok (s : Stage) : Prop := 0 < s.factor ∧ 0 < s.power ∧ s.power ≤ 1 ∧ 0 ≤ s.error
/-- The stages one inside the other, the first outermost. -/
def chain : List Stage → ℝ → ℝ
  | [], x => x
  | s :: l, x => s.factor * chain l x ^ s.power + s.error
/-- For each good key, each function in place of the hash on commitment hashes and each environment `D`, an event on a run
that ends with a valid key is bounded by its chance beside the simulator. No oracle appears here. -/
def Close (good : Key → Prop) (Φ : ℝ → ℝ) : Prop := ∀ ball k (D : Prog F.Call (fun x => F.Reply x × Writes) Prop), good k →
  ((lawWith (detached F C ball k) D (F.start, 0)).toOuterMeasure {r | r.1 ∧ F.valid r.2.1}).toReal ≤
  Φ ((lawWith (fun x s => fixed ball (F.sim k.pub x s)) D F.simStart).toOuterMeasure {r | r.1}).toReal
/-- A uniform seed and matrix, and a secret drawn from `χ`. -/
def ideal (χ : PMF Pair) : PMF Key := do pure (← unif (Rho × Mat), ← χ)

/-! ## The reduction -/
/-- The values written over the hash. -/
abbrev Table := Bytes → Option Out
/-- The hash as the adversary sees it. -/
def read (T : Table) (x : Bytes) : P Out := (T x).elim (call x) pure
def put (T : Table) (mu : Bytes) (o : Opened) : Table := o.foldl (fun T e => update T (mu ++ w1Encode e.1) (some e.2)) T
/-- Logs the messages and writes the values at their points `μ ‖ w₁`. -/
def record (pk : PK) : Writes → List Bytes × Table → P (List Bytes × Table)
  | [], s => pure s
  | e :: l, s => do record pk l (e.1 :: s.1, put s.2 (← digest (read s.2) pk e.1) e.2)
def simHost (k : Public) : (x : Bytes ⊕ F.Call) → F.Sim × List Bytes × Table →
    P (Two (fun _ => Out) F.Reply x × F.Sim × List Bytes × Table)
  | .inl x, s => (·, s) <$> read s.2.2 x
  | .inr c, s => do
      let r ← (F.sim k c s.1).via fun ct => call (List.ofFn ct)
      pure (r.1.1, r.2, ← record k.pk r.1.2 s.2)
/-- The key-only forger. It runs the adversary once beside the simulator, and outputs its forgery. -/
def toNma (A : Forger F) (k : Public) : P (Bytes × Sig) := Prod.fst <$> A.serve (simHost F k) (F.simStart, [], fun _ => none)

/-! ## The claim -/
/-- A step of the signer or of the simulator makes at most `w` calls, and the simulator opens at most `w` attempts in it. -/
structure Light (w : ℕ) : Prop where
  step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w
  sim : ∀ k x s, (F.sim k x s).Calls (fun _ => true) w ∧ Leaves (·.1.2.length ≤ w) (F.sim k x s)
/-- The probability that the key is not good. -/
def spoilt (good : Key → Prop) : ℝ := (F.key.toOuterMeasure {k | ¬ good k}).toReal
/-- **Forgery reduces to key-only forgery.** The key's distribution lies within the factor `κ` of the ideal one, and the
adversary sends at most `N` messages. Its calls of the hash enter through the gains `v` alone, so the bound holds for
classical and for quantum adversaries. With `χ = Stock.key` it ends in stock ML-DSA-65. `Unguarded` carries it to the game
that opens every attempt, and `AnyMatrix` to a matrix that is a fixed function of the seed. -/
def Ordinary : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ) (A : Forger F)
  (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  κ * (World.rom.nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
