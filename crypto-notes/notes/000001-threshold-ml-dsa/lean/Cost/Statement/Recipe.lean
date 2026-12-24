import Cost.Statement.QuantumUsual
import Common.KeyOnly.Statement
/-! # The recipe, with counted reductions

`Common.KeyOnly` turns a forger against a signer that can be simulated from `t` into a key-only forger. Here the simulator is
given as code of the step machine. Then the whole chain, from the forger to solvers for MLWE and SelfTargetMSIS, is two
programs whose length and steps follow from those of that code. A design supplies calls and replies in the standard codes, and code with
exactly the simulator's law. A simulator that keeps or shows a Gaussian draw has no such code (`Cost.Witness.RecipeReach`). -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.KeyOnly Val Circuit Shape
open Data (code)

/-- The codes of `Cost.Statement.Machine` and their tuples, lists and options. A free code could name a reply that takes a search
to find, and the forger would read it for nothing. -/
inductive Standard : (α : Type) → Data α → Prop
  | nat : Standard ℕ inferInstance | unit : Standard Unit inferInstance | bool : Standard Bool inferInstance
  | int : Standard ℤ inferInstance | bytes : Standard Bytes inferInstance | fin n : Standard (Fin n) inferInstance
  | zmod n : 0 < n → Standard (ZMod n) inferInstance | octets n : Standard (Fin n → Fin 256) inferInstance
  | prod {α β} [a : Data α] [b : Data β] : Standard α a → Standard β b → Standard (α × β) inferInstance
  | sum {α β} [a : Data α] [b : Data β] : Standard α a → Standard β b → Standard (α ⊕ β) inferInstance
  | option {α} [a : Data α] : Standard α a → Standard (Option α) inferInstance
  | list {α} [a : Data α] : Standard α a → Standard (List α) inferInstance
  | vector {α} n [a : Data α] : Standard α a → Standard (Fin n → α) inferInstance
/-- The calls and replies of a signer have standard codes. -/
class Coded (F : Signer) where
  [call : Data F.Call] [reply : ∀ x, Data (F.Reply x)] [some : ∀ x, Nonempty (F.Reply x)]
  (call_standard : Standard F.Call call) (reply_standard : ∀ x, Standard (F.Reply x) (reply x))
instance {F : Signer} [h : Coded F] : Data F.Call := h.call
instance {F : Signer} [h : Coded F] (x) : Data (F.Reply x) := h.reply x
instance {F : Signer} [h : Coded F] (x) : Nonempty (F.Reply x) := h.some x
/-- The replies to the forger: values of the hash, and replies of the signer. -/
abbrev Replies (F : Signer) := Two (fun _ : Bytes => Out) F.Reply
instance {F : Signer} [Coded F] : ∀ x, Nonempty (Replies F x)
  | .inl _ => inferInstanceAs (Nonempty Out) | .inr x => Coded.some x
/-- Bounds on one step of a simulator, for a call of `j` bits: `steps + rate · j` steps with the tolls, a reply of `reply` bits, and
`attempts` written attempts, each with a message of `message + j` bits and `candidates` points. -/
structure Bounds where (steps rate reply attempts message candidates : ℕ)

namespace Oracles
variable (O : Oracles) (F : Signer) [Coded F]
/-- The result of a run of the code `c` on `v`, as a program on the oracles. -/
def result (c : Code) (v : Val) : Prog O.Q O.R Val := Prod.fst <$> (Cost.run O.library c v).via fun
  | .inl u => if h : Codes O.Q u then code <$> call (R := O.R) h.choose else pure (num 0)
  | .inr _ => pure (num 0)
/-- **The code `c` is the simulator of `F`.** It keeps a state `v` that stands for the state `state v` of the simulator, starts at 0,
and stays among the values that `ok` allows. On the codes of the key and of a call, it uses no private oracle, keeps to the
bounds, and returns the codes of a reply and of the writes with the next state, in the distribution of `F.sim` under every host. -/
def Simulates (c : Code) (B : Bounds) : Prop := ∃ (state : Val → F.Sim) (ok : Val → Prop), ok (num 0) ∧ state (num 0) = F.simStart ∧
  ∀ (k : Public) (x : F.Call) v, ok v → let i := pair (code k) (pair (code x) v); let j := (code x).size
    Law.Calls Sum.isRight (link (R' := O.R) O.library c i) 0 ∧
    (Pays O.R O.library O.ρ c i 0 (B.steps + B.rate * j) fun r _ => ok r.snd ∧ ∃ (y : F.Reply x) (l : Writes), r.fst = code (y, l) ∧
      (code y).size ≤ B.reply ∧ l.length ≤ B.attempts ∧ ∀ e ∈ l, (code e.1).size ≤ B.message + j ∧ e.2.length ≤ B.candidates) ∧
    ∀ (σ : Type) (h : (z : O.Q) → σ → PMF (O.R z × σ)) s,
      lawWith h ((fun r => (decode r.fst, state r.snd)) <$> O.result c i) s =
        lawWith h ((F.sim k x (state v)).via fun ct => O.hash (List.ofFn ct)) s
/-- In the state `s`: a query of `H` costs what it costs in `Programs`, on kept states too, the copy of the table holds the bits of at most `n + 1` cells, and
the answer to a call of the signer writes those of at most `2 m + 1`. A larger table takes wider addresses `a`. -/
def Records (M : Reduction) (n m : ℕ) (s : Val) : Prop :=
  M.Quick (Replies F) O.R O.library Sum.isLeft O.ρ O.ρ (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15) s ∧
  (∀ a ℓ, Wired hashLent a O.g M form (hashQuery ℓ).right (fun d => lookUnits a O.g ℓ (d.cut 2050)) s) ∧
  KeptTable O.library O.g M form .fst (fun x => code (.inl x : Bytes ⊕ F.Call)) s ∧
  Stays O.R O.library O.ρ ((n + 1) * cellBits) (fun _ => (2 * m + 1) * cellBits) M form {x : Bytes ⊕ F.Call | x.isRight} s
variable (α' : Type) [Data α'] [Nonempty α'] (M : Reduction)
abbrev around : Layer Unit (Replies F) (Bytes × Sig) Instance O.R α' := M.layer O.library Sum.isLeft
/-- Around a forger with at most `q` calls of the signer, `M` takes at most `T` steps of its own, each state meets `Records`, and
each query of the hash is answered by at most one call below. -/
def RunsRecorded (A : Forger F) (B : Bounds) (q T : ℕ) : Prop :=
  M.Costs Instance α' O.R O.library Sum.isLeft O.ρ (B.reply + O.ρ) (fun _ : Unit => A) (2 ^ 18) T
    (O.Records F M (q * (B.attempts * B.candidates)) (B.attempts * B.candidates)) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (O.around F α' M).host
/-- The steps for `q` calls of at most `w` bits: the simulator, two calls of the hash for each attempt, a write for each point, and
the verifier at the end. -/
def recipeSteps (B : Bounds) (q w : ℕ) : ℕ := let ℓ := B.message + w
  q * (B.steps + (B.rate + 1) * w + 2 ^ 7 + B.attempts * (2 ^ 23 + 2 ^ 5 * ℓ + 2 * O.toll (ℓ + 2 ^ 14) + B.candidates * 2 ^ 22)) +
    2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14)
end Oracles
/-- The forger makes at most `q` calls of the signer, and these calls and its output have at most `w` bits. -/
def Capped {F : Signer} [Coded F] (A : Forger F) (q w : ℕ) : Prop := Law.Calls Sum.isRight A q ∧
  Law.Calls (fun x => x.isRight ∧ w < (code x).size) A 0 ∧ Law.Spends (fun _ => false) A 0 fun a _ => (code a).size ≤ w

/-- **The recipe.** Code `c` gives two programs, at most `2^16` symbols longer, before any signer, price or forger is named. If `c`
simulates a signer, they bound the key-only forger of the recipe by MLWE and ML-DSA-65's instance of SelfTargetMSIS. So the
bound of `KeyOnly.Ordinary` on the real game holds with these two advantages, for classical and for quantum forgers. -/
def Recipe : Prop := ∀ c : Code, ∃ M₁ M₂ : Reduction, M₁.size ≤ c.size + 2 ^ 16 ∧ M₂.size ≤ c.size + 2 ^ 16 ∧
  ∀ (O : Oracles) (F : Signer) [Coded F] (B : Bounds), O.Simulates F c B → B.attempts < 2 ^ 64 → B.candidates < 2 ^ 64 →
  ∀ (A : Forger F) (q w : ℕ), Capped A q w → let T := O.recipeSteps B q w
    O.RunsRecorded F Prop M₁ A B q T ∧ O.RunsRecorded F World.Target M₂ A B q T ∧
    ∀ (ν : (z : O.Z) → PMF (O.V z)) χ, let W := World.romWith ν
      let e := W.mlwe χ (fun a t => (O.around F Prop M₁).run (fun _ => A) (a, t)) +
        W.stmsis65 fun a t => (O.around F _ M₂).run (fun _ => A) (a, t)
      World.rom.nma true χ 55 (toNma F A) ≤ e ∧
      ∀ (C : Caps) good (stages : List Stage) (κ y : ℝ) (v : Gains) (u : ℕ), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) →
        0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε → Light F u → Sends Sum.isLeft (fun _ : Unit => A) q →
        v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
        κ * (e + v.collide 1 (q * (4 * u) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y → let n := ((C.m + 2) * u + 7) * (q + 2)
        Near (Pr (game F C A)) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
/-- **The recipe for quantum forgers.** The claim above covers their shadows. Around them the programs are quantum programs with
the same queries and layers, and the bounds on steps and circuits hold in each state that can occur. In the usual model of queries
they make at most `2 j` times as many, for a forger whose routines make at most `j` calls. -/
def RecipeLifts : Prop := ∀ (O : Oracles) (F : Signer) [Coded F] (α' : Type) [Data α'] [Nonempty α'] (M : Reduction) (B : Bounds)
  (A : Quantum.Attacker Unit (Bytes ⊕ F.Call) (Replies F) (Bytes × Sig)) (n T j q d h : ℕ) (i : Instance), 0 < O.g →
  A.Caps Sum.isLeft j q d h → O.RunsRecorded F α' M (A.shadow ()) B n T →
    Superposed.Lifted α' O.R O.library M Sum.isLeft A i (fun _ => true) 1 j q d ∧
    Superposed.Lives α' O.R O.library O.ρ (fun _ => true) M Sum.isLeft A i
      (O.Records F M (n * (B.attempts * B.candidates)) (B.attempts * B.candidates)) (T / O.g + h) ∧
    Superposed.Unrolls α' O.R O.library O.ρ Sum.isLeft M Sum.isLeft A i (2 * j * q) (2 * j * d) (T / O.g + h)
end Cost.Ladder
