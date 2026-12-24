import MoulinTracked.Signer.Statement
import Block.Signer.Statement.Reduction
import Block.Signer.Statement.Masks
/-! # The signing layer for blocks: two parameter sets under one key, the centred pick and the late game

This is Theorem A′ of `proofs/block-sessions.md`, at all three key sets and in both games. An adversary that wins against the ideal signer for blocks gives
a key-only forger against ML-DSA-65 that sees all of `t`, or a finder of its key, and it gives solvers for ML-DSA-65's own MLWE and SelfTargetMSIS
instances. At key set 4 this holds for each rule of centring and each file, which the adversary names for a block after it has seen the public signs
and before an attempt of the block opens. The bounds have no premise beside the caps and the counts of calls, and at the
stock signer the range of its loop bound.

The function `bound` is that of `MoulinTracked.Signer`. It has the shape of the bound in Theorem A′, with constants of its own.
* The first ending adds key recovery and a term for a search to key-only forgery, where the written core has key-only forgery alone.
* Share conversion costs `exp ((1 + Q_rs) α/10^12)`, which is more than in Theorem A′, so the figures take the order `2^12` and are a little worse.
* The factor 1.0001 pays for the dithers of all attempts that the caps on coins allow, so these hold at most `2^69` attempts.
* The term `2^-4000` holds the written `Q_s Q_h p_pt`, at up to `2^256` calls. The solvers draw from exact distributions, so the written term for
  finite samplers has no counterpart. The wide masks are exact Gaussians, and `Masks` charges the parties' sampler.
* The collision on `μ` stands outside the power. It is `2^-153` at `2^180` classical calls. For quantum calls it is cubic: `2^-128` at `2^127` calls in as many layers, and
  above 1 from `2^170` on. The late game pays once more for matrices on which the dither does not smooth.

Calls are counted, and running time is not. The solvers form the nonces of each block and run the rule once for each opening. The adversary can
read results of the rule, for example from which openings have a pick, so a rule that hides a solver makes the bound true and void. The claims at
key set 4 have content for a cheap rule alone.

Left out, beside what the headers of `Moulin.IdealSigner.Statement` and `Statement/Box` list: the step from a toss to the public signs, which are a trusted
uniform draw here; any protocol that plays these games (`Block/Sets` and `Late` join sessions to them), so also the binding of the file and the wait for an approval; Assemble, but for `Offsets`;
the rate of signing under a rule, which may be zero; strong unforgeability; SHAKE128 under ExpandA. -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical
open IdealSigner (Output Fresh Instance)
open MoulinTracked.Signer (Loss bound lines18)
open MoulinTracked.Rejection (source18)

/-! ## The two games, with their solvers -/
/-- `p_max`, a bound on `p₀(v)` at the sets that the key meets. -/
def KeySet.most : KeySet → ℝ | four => 0.674 | five => 0.608 | six => 0.547
inductive Form | signing | late
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps) (A : Adversary)
def Form.game : Fresh → Game Unit Call.Reply Output := match F with | signing => BlockSigner.game D R C | late => lateGame D R C
/-- The simulator of the game with a last step, around the adversary. -/
def Form.solver {β : Type} (last : Last β) : Instance → Common.P β :=
  match F with | signing => (reduction D R C last).run A | late => (lateReduction D R C last).run A
def Form.verdict : Last Prop := match F with | signing => lastVerdict | late => lastUnwritten
/-- The factor of late approval on the solvers' advantage. -/
def Form.factor : ℝ := match F with | signing => 1 | late => 1.0001 / (1 - D.most)
/-- What enters the bound for the advantage `Y`. -/
def Form.price (Y : ℝ) : ℝ := F.factor D * Y + match F with | signing => 0 | late => 1 / 2 ^ 198
/-- Key-only forgery with `t` in full, plus key recovery. -/
def toForgery : ℝ := World.rom.nma65 true (F.solver D R C A lastForgery) + KeyOnly.recovery World.rom Stock.key (F.solver D R C A lastKey)
/-- MLWE plus SelfTargetMSIS, both at the parameters of ML-DSA-65's own proof. -/
def toLattices : ℝ := (World.rom.mlwe65 fun a t => F.solver D R C A F.verdict (a, t)) +
  World.rom.stmsis65 fun a t => F.solver D R C A lastTarget (a, t)
/-- The claims for an adversary that sends `M` messages and gains at most `v` in the games on oracles. -/
def Secure (l : Loss) (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  (F.game D R C .mu).chance A ≤ bound l C.resharings α (F.price D (toForgery F D R C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  (F.game D R C .mu).chance A ≤ bound l C.resharings α (F.price D (toLattices F D R C A)) ∧
  (F.game D R C .message).chance A ≤ (F.game D R C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
/-- The claims in both games and for each rule, when the caps on coins allow blocks that hold `N` attempts and at most `2^60` attempts open, for each
order above 1 up to `2^16`: for classical adversaries with `n` oracle calls, and for quantum adversaries with `n` calls in superposition in `d` layers
and `h` classical calls. -/
def Holds (D : KeySet) (N : ℕ) (l : Caps → Loss) : Prop := ∀ F R C α, 238 * C.blocks D ≤ N → C.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  (∀ A n M, (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M → n + M ≤ 2 ^ 256 →
    Secure F D R C A (l C) α (Gains.counted n) M) ∧
  ∀ (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
    n + h + M ≤ 2 ^ 256 → Secure F D R C A.shadow (l C) α (Gains.quantum n d h) M

/-! ## Theorem A′ -/
/-- A row `(α', κ₀, κ₁, κ₂)` of the rejection theorem on lines. -/
structure Rate where (a : ℕ) (κ₀ κ₁ κ₂ : ℝ)
/-- The rows that serve a key set. -/
def KeySet.rates : KeySet → List Rate
  | four | five => [⟨1680, 197 / 2 ^ 54, 395 / 2 ^ 65, 59 / 2 ^ 188⟩, ⟨672, 45 / 2 ^ 55, 275 / 2 ^ 67, 29 / 2 ^ 192⟩]
  | six => [⟨1424, 305 / 2 ^ 54, 459 / 2 ^ 65, 119 / 2 ^ 187⟩, ⟨480, 217 / 2 ^ 57, 185 / 2 ^ 67, 57 / 2 ^ 192⟩]
/-- The map `rj` at `n_b` blocks and `Q_s` attempts. -/
def Rate.loss (ρ : Rate) (nb Qs : ℕ) : Loss := ⟨ρ.a, ((1 + ρ.κ₀) ^ nb * (1 + ρ.κ₁) ^ Qs) ^ (1 / (ρ.a : ℝ)), nb * ρ.κ₂⟩
/-- **The bound**, with the map `rj` at the caps. -/
def Bound : Prop := ∀ D, ∀ ρ ∈ KeySet.rates D, Holds D (2 ^ 69) fun C => ρ.loss (C.blocks D) C.attempts
/-- **The four maps.** `2^52` blocks hold under `2^60` attempts, and `2^56` blocks under `2^64`. -/
def Maps : Prop :=
  (∀ D ∈ [KeySet.four, .five], Holds D (2 ^ 60) (fun _ => ⟨1680, 1.040, 1 / 2 ^ 130⟩) ∧ Holds D (2 ^ 64) fun _ => ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  Holds .six (2 ^ 60) (fun _ => ⟨1424, 1.071, 1 / 2 ^ 128⟩) ∧ Holds .six (2 ^ 64) fun _ => ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The game on `μ` at `2^22` resharings, `2^180` calls in all, with 64 counted for each message and 128 more, and the order `2^12`: a factor `k`, a power `p` and `1.05 * 2^-E`. -/
def InNumbers (D : KeySet) (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ F R C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M,
  238 * C.blocks D ≤ N → C.attempts ≤ 2 ^ 60 → C.resharings ≤ 2 ^ 22 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
  d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 → let win := (F.game D R C .mu).chance A.shadow
  win ≤ F.factor D * k * (toForgery F D R C A.shadow + 1 / 2 ^ 148) ^ p + 1.05 / 2 ^ E ∧
    win ≤ F.factor D * k * (toLattices F D R C A.shadow + 1 / 2 ^ 199) ^ p + 1.05 / 2 ^ E
/-- **In numbers.** Late approval costs at most 1.62, 1.36 and 1.15 bits. -/
def Figure : Prop := (∀ D ∈ [KeySet.four, .five], InNumbers D (2 ^ 60) 1.06 0.9991 130 ∧ InNumbers D (2 ^ 64) 1.24 0.9982 131) ∧
  (InNumbers .six (2 ^ 60) 1.09 0.999 128 ∧ InNumbers .six (2 ^ 64) 1.37 0.9976 130) ∧
  Form.late.factor .four ≤ 2 ^ (1.62 : ℝ) ∧ Form.late.factor .five ≤ 2 ^ (1.36 : ℝ) ∧ Form.late.factor .six ≤ 2 ^ (1.15 : ℝ)
/-- **From `μ` to messages**, for classical adversaries at the counts of `InNumbers`. -/
def Messages : Prop := ∀ (F : Form) D R C A n M, (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M → n + 64 * (M + 2) ≤ 2 ^ 180 →
  (F.game D R C .message).chance A ≤ (F.game D R C .mu).chance A + 1 / 2 ^ 153
/-- The MLWE advantage is signed, yet the bases of the powers are never negative. -/
def Positive : Prop := ∀ F D R C A, 0 ≤ toLattices F D R C A + 1 / 2 ^ 4000
/-- Each win in the signing game is a win in the late game. -/
def Stronger : Prop := ∀ D R C new A, (game D R C new).chance A ≤ (lateGame D R C new).chance A
open LowBits in
/-- The two forgers against a stock signer that makes at most `L` attempts, with the losses, as in `MoulinTracked.Signer.toStock`. -/
def toStock (pre : Bytes) (S : Solver) (N L : ℕ) : ℝ :=
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom (F.solver D R C A lastForgery))) +
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom (KeyOnly.signWith .rom pre (2 ^ 17) (F.solver D R C A lastKey)))) +
  2 * (1 / 2 ^ 200 + cone N + N / 2 ^ 512) + 1 / 2 ^ 171
/-- **The first ending, carried to EUF-CMA of the stock signer.** It says nothing below about `N = 2^38` signatures. -/
def ToStock : Prop := ∀ F D R C A pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → toForgery F D R C A ≤ toStock F D R C A pre S N L
/-- **The bound at the standard's game**, for quantum adversaries and so for classical ones. -/
def AtStock : Prop := ∀ D, ∀ ρ ∈ KeySet.rates D, ∀ F R C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M pre S N L,
  238 * C.blocks D ≤ 2 ^ 69 → C.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
  n + h + M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 → (Form.game F D R C .mu).chance A.shadow ≤ bound (ρ.loss (C.blocks D) C.attempts) C.resharings α
    (F.price D (toStock F D R C A.shadow pre S N L + (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512)))
/-- Both simulators with the last step `last` are light, as in `Moulin.IdealSigner.Light`. -/
def Light {β : Type} (last : Last β) : Prop :=
  Hop.Reduction (reduction D R C last) Call.isOracle (fun _ => true) (reduction D R C last).run (fun u => (u.1, u.2.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1 ∧
  Hop.Reduction (lateReduction D R C last) Call.isOracle (fun _ => true) (lateReduction D R C last).run (fun u => (u.1, u.2.1.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1
/-- **The solvers make few calls.** The cost of the rule is not counted. -/
def Cheap : Prop := ∀ D R C, Light D R C lastForgery ∧ Light D R C lastKey ∧ Light D R C lastVerdict ∧ Light D R C lastUnwritten ∧
  Light D R C lastTarget

/-! ## Lemmas at their numbers -/
/-- The test of an attempt under the key `s`. An action is a pair `(v, c)`, and the shift is read as `ν/(1 - 1/P)`. -/
def test (k : Params) (s : Pair) : Moulin.Rejection.Test (Fp × Challenge) 1 where
  ν a := (1 - 1 / (Moulin.P : ℝ))⁻¹ • Moulin.Rejection.real (shift k.row a.2.1 s)
  p₀ a _ := publicChance k a.1
  p a _ x := ((unif Coin).toOuterMeasure
    {u | Accepts k.row a.1 (a.1 - (linearForm a.2.1 (cross k.row x s) (gram k.row s) + noise u))}).toReal
/-- **Lemma A3.** For each valid key that passes the key test, the tests of each set are fair at its `B` and flat. -/
def Fair : Prop := ∀ (k : Params) (s : Pair), size s.1 ≤ 4 ∧ size s.2 ≤ 4 → KeyTest s →
  MoulinTracked.Rejection.Fair source18 (test k s) k.row.B ∧ MoulinTracked.Rejection.Flat (test k s) (if k = .third then 9409 else 7841)
/-- `p₀` stays below `p_max`. -/
def Rates : Prop := ∀ D : KeySet, ∀ k ∈ D.sets, ∀ v, publicChance k v ≤ D.most
/-- **The count in Lemma A5.** For a uniform honest part of `w`, a given string is a point of the opening with chance at most `p_pt`, for each rule, file and matrix. -/
def Points : Prop := ∀ D R file A mu rest pub y,
  (unif (Vec 6 Fq)).toOuterMeasure {w | ∃ j, point (moved D R file A (rounded w rest pub)) mu j = y} ≤ 1 / 2 ^ (if D = .four then 4465 else 5360)
/-- At `u = 0`, `v₀ = 1` and `v₁ = 0` step 1 is that of the plain pick. Key sets 5 and 6 have the plain pick, and the second set is that of `lines18`. -/
def Plain : Prop := (∀ file A w, Rule.moved ⟨fun _ _ _ => 0, fun _ => Pi.single 0 1, fun _ => 0⟩ file A w = offsetBy A w) ∧
  (∀ D R file A w mu, D ≠ .four → (pick D (moved D R file A w) call mu : Common.P _) = Moulin.pick call A mu w) ∧
  ∀ v, publicChance .second v = @MoulinTracked.Signer.publicChance lines18 v
/-- The three parts of the offset `o_k = (u + X^e v₀ + X^e' v₁, X^e', 0, 0, 0)` that Assemble adds. -/
def Rule.parts (R : Rule) (file : Bytes) (A : Mat) (w : Digits) (k : Fin 8192) : Fin 3 → Vec 5 Fq :=
  let unit (j : Fin 5) : Vec 5 Fq := Pi.single (finProdFinEquiv (j, 0)) 1
  ![scale (R.centre file A (rowZero w)) (unit 0), rot (k.val : ZMod 512) (scale (R.v₀ file) (unit 0)),
    rot (k.val / 512 : ℕ) (scale (R.v₁ file) (unit 0) + unit 1)]
/-- Step 1 adds the rounded images of these parts under `A`. -/
def Offsets : Prop := ∀ (R : Rule) file A w k, R.moved file A w k = w + ∑ i, phase (A.app (R.parts file A w k i))
end BlockSigner
