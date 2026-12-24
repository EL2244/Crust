import Cost.Statement.Recipe
import ShortLived.Statement.Rows
/-! # One honest signer with open responses, with counted reductions

`ShortLived.BoundRules` bounds a forger against one signer by ML-DSA-65's own MLWE and SelfTargetMSIS. Its reduction to MLWE draws
continuous Gaussians exactly, which no machine does. Here two programs of the step machine take the place of both reductions.
They borrow the randomness of the ladder's library alone and compute on whole numbers, and the bound pays `2^-199` for finite precision. The programs depend on the
widths, the budget, the number of sessions and the code of the signer's two public maps. They are fixed before the oracles,
the price of the hash and the forger. In the proof most of their text is tables of thresholds and cosines. Its reduction to MLWE makes
hints on a share of its own, as in `Common.Ladder.HintDirect`, and draws the rest of the share, given those hints, around its centre
computed to 256 binary places.

`H` is a random oracle, the matrix is uniform and drawn apart from its seed, and SelfTargetMSIS has the verifier's two calls of `H`.
The step to its published form is not counted. It costs `2^-127` at `2^128` classical calls, and is void from `2^127` queries in
superposition. Both solvers call `H` at its toll. The forger calls `H` alone. A design whose outer
layer needs further random functions must make them itself, and for a quantum forger that step lies outside Lean. -/
noncomputable section
namespace Cost.Short
open Classical Common ShortLived Val Circuit Shape Cost.Ladder
open Data (code)

/-- The signer's public form of a commitment and the forger's offsets have standard codes. -/
class Coded (S : Signer) where
  [shown : Data S.X] [offset : Data S.Off] (shown_standard : Standard S.X shown) (offset_standard : Standard S.Off offset)
instance {S : Signer} [h : Coded S] : Data S.X := h.shown
instance {S : Signer} [h : Coded S] : Data S.Off := h.offset
variable {X Off : Type}
instance [Data Off] : Data (Move X Off) := ⟨fun
  | .hash x => code (0, x) | .key r o => code (1, r, o) | .open k m g o => code (2, k, m, g, o) | .answer k => code (3, k)⟩
instance [Data X] : ∀ x : Move X Off, Data x.Reply
  | .hash _ => inferInstanceAs (Data Out) | .key .. => inferInstanceAs (Data (Option (Vec 6 Fq)))
  | .open .. => inferInstanceAs (Data (Option X)) | .answer _ => inferInstanceAs (Data (Option (Vec 5 ℤ)))
instance : ∀ x : Move X Off, Nonempty x.Reply | .hash _ => inferInstanceAs (Nonempty Out) | .key .. | .open .. | .answer _ => ⟨none⟩
/-- The ranges that the programs serve: the widths of share and nonces, the widths that the share keeps when the budget `B` is
spent, the budget and the number of sessions. They are narrower than the premises of `BoundRules`, and hold at the rows of `ShortLived`. -/
def Sizes (W : Widths) (B cap : ℕ) : Prop := W.s1 ≤ 128 ∧ W.s2 ≤ 128 ∧ 800 ≤ W.y1 ∧ W.y1 ≤ 2 ^ 14 ∧ 800 ≤ W.y2 ∧ W.y2 ≤ 2 ^ 14 ∧
  10 ≤ Widths.post B W.s1 W.y1 ∧ 7.5 ≤ Widths.post B W.s2 W.y2 ∧ B ≤ 2 ^ 20 ∧ cap ≤ 2 ^ 13

variable (O : Oracles) (S : Signer) [Coded S]
/-- On each input, `c` gives the code of the value of `f`, of at most `2^16` bits, in at most `t` steps with no draw and no call. -/
def Computes {α β : Type} [Data α] [Data β] (c : Code) (f : α → β) (t : ℕ) : Prop :=
  ∀ x, (code (f x)).size ≤ 2 ^ 16 ∧ ∃ k ≤ t, Cost.run O.library c (code x) = pure (code (f x), k)
/-- In the state `s`: a query of `H` costs what it costs in `Programs`, on kept states too, the copy of the table holds the bits of at most `cap + 1` cells,
and the answer to another move writes those of at most one. -/
def Answers (M : Reduction) (s : Val) : Prop :=
  M.Quick (Move.Reply (X := S.X) (Off := S.Off)) O.R O.library Move.isHash O.ρ O.ρ
    (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15) s ∧
  (∀ a ℓ, Wired hashLent a O.g M form (hashQuery ℓ).right (fun d => lookUnits a O.g ℓ (d.cut 2050)) s) ∧
  KeptTable O.library O.g M form .fst (fun x => code (.hash x : Move S.X S.Off)) s ∧
  Stays O.R O.library O.ρ ((S.cap + 1) * cellBits) (fun _ => cellBits) M form {x : Move S.X S.Off | ¬ x.isHash} s
variable (α' : Type) [Data α'] [Nonempty α'] (M : Reduction)
abbrev around : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) Instance O.R α' := M.layer O.library Move.isHash
variable {S}
/-- Around `A`, the program takes at most `T` steps of its own, each state meets `Answers`, and each query of the hash is answered by
at most one call below. -/
def Runs (A : Adversary S) (T : ℕ) : Prop :=
  M.Costs Instance α' O.R O.library Move.isHash O.ρ (2 ^ 18 + O.ρ) A (2 ^ 18) T (Answers O S M) ∧
  Law.Pointwise Move.isHash Sum.isLeft 1 (around O S α' M).host
/-- At most `n` moves of at most `w` bits beside the queries, and an output of at most `u` bits with at most `m` signatures. -/
def Capped (A : Adversary S) (n w u m : ℕ) : Prop := ∀ a, Law.Calls (!·.isHash) (A a) n ∧
  Law.Calls (fun x => !x.isHash && w < (code x).size) (A a) 0 ∧ Leaves (fun r => r.2.length ≤ m ∧ (code r).size ≤ u) (A a)
/-- The steps: once, for each session that may open, for each move, and for each signature. -/
def steps (cap t n w u m : ℕ) : ℕ := 2 ^ 41 + 2 ^ 13 * O.toll (2 ^ 11) + cap * 2 ^ 36 +
  n * (2 ^ 30 + 2 * t + 2 ^ 6 * w + 2 * O.toll (w + 2 ^ 14)) + (m + 1) * (2 ^ 30 + 2 ^ 8 * u + 8 * O.toll (u + 2 ^ 14))
/-- The sum of the two advantages, in a world with any further random oracles. -/
def solved (M₁ M₂ : Reduction) (A : Adversary S) (ν : (z : O.Z) → PMF (O.V z)) : ℝ :=
  (World.romWith ν).mlwe65 (fun a t => (around O S Prop M₁).run A (a, t)) +
    (World.romWith ν).stmsis65 fun a t => (around O S _ M₂).run A (a, t)

/-- **One signer.** Two programs, at most `2^24` symbols longer than the codes `c` and `c'` of the signer's maps, turn a forger against a
signer in the ranges of `Sizes` into solvers for ML-DSA-65's MLWE and SelfTargetMSIS. The forger's queries of `H` enter only the first
term, through the rules `v`, so a quantum forger is covered at its classical shadow (see `Lifts`). In the factor `k`, 1.0036 pays for
taking a stock secret out of the share, and the rest for the signer's own sampler. -/
def OneSigner : Prop := ∀ (W : Widths) (B cap : ℕ) (c c' : Code), Sizes W B cap →
  ∃ M₁ M₂ : Reduction, M₁.size ≤ 2 ^ 24 + c.size + c'.size ∧ M₂.size ≤ 2 ^ 24 + c.size + c'.size ∧
  ∀ (O : Oracles) (S : Signer) [Coded S] (eS μ : ℝ) (t : ℕ), S.B = B → S.cap = cap → S.Fit W eS μ →
    Computes O c S.form t → Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t →
  ∀ (A : Adversary S) (n w u m : ℕ), Capped A n w u m →
    Runs O Prop M₁ A (steps O cap t n w u m) ∧ Runs O World.Target M₂ A (steps O cap t n w u m) ∧
    ∀ ν (v : Rules) (k : ℝ), v.Bounds Move.isHash A → (1 + eS) ^ (cap + 1) * 1.0036 ≤ k →
      chance S A ≤ v.set 1 (4 * cap + 8 * m + 4) cap (cap * μ) + k * (solved O M₁ M₂ A ν + 1 / 2 ^ 199)
instance (r : Row) (cap : ℕ) : Coded (r.signer cap) where
  shown := inferInstanceAs (Data (Pad r.b))
  offset := inferInstanceAs (Data (Mat × Pad r.b))
  shown_standard := .vector _ (.zmod _ (by positivity))
  offset_standard := .prod (.vector 6 (.vector 5 (.vector 256 (.zmod q (by decide))))) (.vector _ (.zmod _ (by positivity)))
/-- **The rows of the specification,** where the maps round and steer. Nothing is left to supply. -/
def AtRows : Prop := ∀ r ∈ rows, ∀ cap ≤ r.cap, ∃ M₁ M₂ : Reduction, M₁.size ≤ 2 ^ 24 + 2 ^ 13 ∧ M₂.size ≤ 2 ^ 24 + 2 ^ 13 ∧
  ∀ (O : Oracles) (A : Adversary (r.signer cap)) (n w u m : ℕ), Capped A n w u m →
    Runs O Prop M₁ A (steps O cap (2 ^ 29) n w u m) ∧ Runs O World.Target M₂ A (steps O cap (2 ^ 29) n w u m) ∧
    ∀ ν (v : Rules), v.Bounds Move.isHash A → chance (r.signer cap) A ≤
      v.set 1 (4 * cap + 8 * m + 4) cap (cap * (16 / 2 ^ 1000)) + 1.004 * (solved O M₁ M₂ A ν + 1 / 2 ^ 199)
/-- Take replies of 2,050 bits, a permutation priced at up to `2^20` steps, and moves of up to `2^20` bits. Let the forger ask for the key,
open and answer each session, and output one signature in `2^20` bits. Then the programs take under `2^49` steps at 4,640 sessions (the first row) and
under `2^45` at 277 (the last row). With 4,641 signatures in `2^28` bits they take under `2^54`, and with `2^64` moves under `2^97`. Each query of `H` is
priced apart. -/
def Steps : Prop := ∀ O : Oracles, O.ρ = 2050 → O.g ≤ 2 ^ 20 → steps O 4640 (2 ^ 29) (2 * 4640 + 1) (2 ^ 20) (2 ^ 20) 1 ≤ 2 ^ 49 ∧
  steps O 277 (2 ^ 29) (2 * 277 + 1) (2 ^ 20) (2 ^ 20) 1 ≤ 2 ^ 45 ∧
  steps O 4640 (2 ^ 29) (2 * 4640 + 1) (2 ^ 20) (2 ^ 28) 4641 ≤ 2 ^ 54 ∧ steps O 4640 (2 ^ 29) (2 ^ 64) (2 ^ 20) (2 ^ 28) 4641 ≤ 2 ^ 97
/-- **Quantum forgers.** The claims above cover their shadows. Around them the programs are quantum programs with the same queries and
layers, and the bounds on steps and circuits hold in each state that can occur. In the usual model, for a forger
whose routines make `j` calls, they make at most `2 j` queries and layers for each of its own. -/
def Lifts : Prop := ∀ (O : Oracles) (S : Signer) [Coded S] (α' : Type) [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker (Rho × Mat) (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (T j q d h : ℕ) (i : Instance), 0 < O.g →
  A.Caps Move.isHash j q d h → Runs (S := S) O α' M A.shadow T →
    Superposed.Lifted α' O.R O.library M Move.isHash A i (fun _ => true) 1 j q d ∧
    Superposed.Lives α' O.R O.library O.ρ (fun _ => true) M Move.isHash A i (Answers O S M) (T / O.g + h) ∧
    Superposed.Unrolls α' O.R O.library O.ρ Sum.isLeft M Move.isHash A i (2 * j * q) (2 * j * d) (T / O.g + h)
end Cost.Short
