import LowerBounds.Reject.AnyLaw.Covariance.Statement
/-! # Local nonces of any density, with key shares that depend on each other

When fewer than all parties sign, the shares of a short sharing need not split into independent parts. Here each
coefficient of the key material is a standard normal vector in `ℝ^M`, times a deviation for its polynomial. Signer `j` holds
the projection of the material on a subspace `P_j`, and its part of the key is the product with a vector `k_j` in `P_j`. The
key is the product with `k = ∑ k_j`. The unit vector `ω_j` is orthogonal to what the other signers hold, so
`r_j = ⟨k_j, ω_j⟩ = ⟨k, ω_j⟩`. The signers only send messages, as in `LowerBounds.Reject.AnyLaw`, in honest play, and pieces have
any densities. The proof is key-free and statistical: for each signer `j`, against all the others, it produces the passing
transcript and `j`'s response from the data, the others' pieces and coins and all key material but the component along
`ω_j`. The error is a squared Hellinger distance with no factor 1/2, counted for each attempt that passes protocol and check.

* `LowerBound`: the bound for plain tests holds with mixtures of translates of the envelopes, where the Gram matrix of the
  `ω_j` has no eigenvalue under `lam`. The term `x` is `√T` times that for independent parts, and further losses grow with
  `ε / lam`.
* `GapFromParts`: `lam = 1 / ∑ ‖k_j‖² / r_j²` serves. It is only a sufficient value: independent replicated pieces have orthogonal
  `ω_j`, so `lam = 1`, however long their parts are.
* `Attempts`: for `lam ≥ 10^-5`, at the reference widths, with covariances under the reference, hard parts along the `ω_j`
  and an error of `2^-64`, a pass takes at least 52, 950 and 27,000 attempts at 9, 13 and 17 signers. The fall from the
  counts for independent parts comes from the larger `x`, and a `lam` in this range costs little (both seen
  outside Lean). The method gives less
  for a far smaller `lam`, and nothing once `(1 + T (T + 1)) T ε` passes it. No example shows that the premise on `lam` is needed.

The reason: at a fixed transcript and tuple of responses, the root of the joint density hardly moves when the component
along one `ω_j` is drawn again, so it is nearly constant. Each signer's factor then obeys the bound for one party.

**What lies outside.** The limits of `LowerBounds.Reject.AnyLaw` and `LowerBounds.Reject.AnyLaw.Covariance` hold here too, but for the
independence of key parts. The claims bound one attempt with one challenge on fresh pieces. The data hold neither key
material nor the public key. Exactly the `T` signers speak, and the set and its parts are fixed ahead, so more parties
online and a set that is chosen after the challenge are outside. The true density is taken given all key material, so a
proof that uses hidden material as a mask or as a dealt correlation is outside. Only coalitions of all signers but one are
read. The sharing is real and linear and acts alike on all coefficients, so sharings over a ring or for each block are
outside, and all signers' hard pairs have one ratio. Hence the claims for independent parts are no special case. Shares
that are uniform modulo `q` and pieces that read the key material are outside. `Narrow` binds the pieces as they are drawn,
which leaves out the uniform nonce of FIPS 204. A statistical distance of `2^-64` counts as an error of `2^-63`, where no count
is proved here. Counts from the verifier's checks in place of the widths are not stated. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares
open MeasureTheory ProbabilityTheory Real Function
open LowerBounds.Reject.Gauss (Vec hell Hard width65)
open LowerBounds.Reject.AnyLaw.Covariance (mul keyDist ChallengeOk blocks)
open scoped ENNReal NNReal InnerProductSpace

/-- The space of the sharing. -/
abbrev Space (M : ℕ) := EuclideanSpace ℝ (Fin M)

/-- Key material: one vector of the space for each coefficient. -/
abbrev Material (R n M : ℕ) := Fin R × Fin n → Space M

/-- A plain protocol on dependent key shares, for one signer set. -/
structure Protocol (T R n M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] where
  /-- The distribution of the public data. -/
  data : Measure D
  /-- The challenge under the data `d`, as a matrix that acts on each polynomial. -/
  chal : D → Matrix (Fin n) (Fin n) ℝ
  /-- The deviation of the key material on polynomial `r`. -/
  spread : Fin R → ℝ
  /-- The subspace `P_j` on which signer `j` knows the material. -/
  holds : Fin T → Submodule ℝ (Space M)
  /-- The vector `k_j` of signer `j`'s part of the key. -/
  part : Fin T → Space M
  /-- The unit vector `ω_j` along which the other signers, and the simulation for `j`, know nothing. -/
  lack : Fin T → Space M
  /-- The density of signer `j`'s piece, given the data. -/
  piece : Fin T → D → Vec R n → ℝ≥0
  /-- The chance that the last check keeps a pass, given the data and the responses. -/
  keep : D → (Fin T → Vec R n) → ℝ≥0
  /-- A bound on that chance that reads only the sum of the responses. -/
  cap : D → Vec R n → ℝ≥0
  /-- The distribution of signer `j`'s private coins. -/
  coins : Fin T → Measure Ω
  /-- Who speaks next, given the data and the messages so far. -/
  next : D → List Msg → Option (Fin T)
  /-- The message that signer `j` sends, given the data, the messages so far, its share, its piece and its coins. -/
  send : Fin T → D → List Msg → (Material R n M × Vec R n) × Ω → Msg
  /-- Whether a finished transcript passes. -/
  verdict : D → List Msg → Bool

/-- The distribution of the key material, before the deviations. -/
def material (R n M : ℕ) : Measure (Material R n M) := Measure.pi fun _ => stdGaussian (Space M)

variable {T R n M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

namespace Protocol
variable (P : Protocol T R n M D Ω Msg)

/-- The value of the key material along the vector `x`. -/
def along (E : Material R n M) (x : Space M) : Vec R n := fun rk => P.spread rk.1 * ⟪x, E rk⟫_ℝ

/-- The challenge times signer `j`'s part of the key. -/
def shift (j : Fin T) (d : D) (E : Material R n M) : Vec R n := mul (P.chal d) (P.along E (P.part j))

/-- The same data, pieces, check, coins and messages as a protocol of `LowerBounds.Reject.AnyLaw`, which gives runs and
conditions. Its own key parts and shifts are not read. -/
def talk : Plain T D (Material R n M) (Vec R n) Ω Msg :=
  { P with vol := volume, key := fun _ => material R n M, shift := fun _ _ => 0 }

/-- The protocol is sound, the challenge is measurable, `k_j` lies in `P_j`, and `ω_j` is a unit vector orthogonal to the
`P_i` of the other signers. -/
def Ok : Prop :=
  P.talk.Ok ∧ (∀ a b, Measurable fun d => P.chal d a b) ∧
    ∀ j, P.part j ∈ P.holds j ∧ ‖P.lack j‖ = 1 ∧ ∀ i, i ≠ j → P.lack j ∈ (P.holds i)ᗮ

/-- The length `r_j` of the key along `ω_j`. -/
def reach (j : Fin T) : ℝ := ⟪P.part j, P.lack j⟫_ℝ

/-- The Gram matrix of the `ω_j` has no eigenvalue under `lam`. -/
def Gap (lam : ℝ) : Prop := ∀ c : Fin T → ℝ, lam * ∑ j, c j ^ 2 ≤ ‖∑ j, c j • P.lack j‖ ^ 2

/-- Given the data, the signers draw their pieces and coins independently of each other and of the key material. -/
def play (d : D) : Measure (Fin T → Vec R n × Ω) := Measure.pi fun j => (P.talk.pieceDist j d).prod (P.coins j)

/-- The protocol ends with the passing transcript `tr`. Signer `i` reads the material only through its projection on `P_i`. -/
def Passes (d : D) (E : Material R n M) (x : Fin T → Vec R n × Ω) (tr : List Msg) : Prop :=
  P.talk.Passes d (fun i => ((fun rk => (P.holds i).starProjection (E rk), (x i).1), (x i).2)) tr

/-- The chance that protocol and check both pass. -/
def pass : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ E, ∫⁻ x in {x | ∃ tr, P.Passes d E x tr}, P.keep d (fun i => (x i).1 + P.shift i d E)
    ∂P.play d ∂material R n M ∂P.data

/-- The density of the passing transcript `tr`, a kept pass and `j`'s response `z`, given all key material and what the
others draw. -/
def density (j : Fin T) (d : D) (E : Material R n M) (x : Fin T → Vec R n × Ω) (tr : List Msg) (z : Vec R n) : ℝ :=
  P.piece j d (z - P.shift j d E) * ((P.coins j).real {ω | P.Passes d E (update x j (z - P.shift j d E, ω)) tr} *
    P.keep d (update (fun i => (x i).1 + P.shift i d E) j z))

/-- The error of a simulation `S` for signer `j`. It reads the data, the key material off `ω_j` and what the others draw. The
entry `x j` is a separate draw. -/
def simError (j : Fin T) (S : List Msg → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ E, ∑' tr, ∫⁻ z, ENNReal.ofReal (hell (P.density j d E x tr z)
    (S tr (d, fun rk => E rk - ⟪P.lack j, E rk⟫_ℝ • P.lack j, x, z))) ∂volume ∂material R n M ∂P.play d ∂P.data

/-- A key-free proof in honest play, with error `ε` for each pass. -/
def KeyFree (ε : ℝ) : Prop := ∀ j, ∃ S, (∀ tr, Measurable (S tr)) ∧ P.simError j S ≤ ENNReal.ofReal ε * P.pass

/-- The envelope of signer `j`'s piece under the part of the key along `ω_j`, whose deviations are `r_j` times the material's. -/
def low (δ : ℝ) (j : Fin T) (d : D) (z : Vec R n) : ℝ≥0∞ :=
  envelope (keyDist n fun r => P.reach j * P.spread r) δ fun u => P.piece j d (z - mul (P.chal d) u)

/-- The material `E` with its part in the span of the `ω_j` taken from `E'`. -/
def redraw (E E' : Material R n M) : Material R n M := fun rk =>
  E rk - (Submodule.span ℝ (Set.range P.lack)).starProjection (E rk) +
    (Submodule.span ℝ (Set.range P.lack)).starProjection (E' rk)

/-- A mixture of translates of the envelope: its mean over the rest `k_j - r_j ω_j` of `j`'s part, given the material `E` off
the span of the `ω_j`. -/
def blurred (δ : ℝ) (j : Fin T) (d : D) (E : Material R n M) (z : Vec R n) : ℝ≥0∞ :=
  ∫⁻ E', P.low δ j d (z - mul (P.chal d) (P.along (P.redraw E E') (P.part j - P.reach j • P.lack j))) ∂material R n M

end Protocol

/-- **Plain tests on dependent shares.** Put `x = gain (T ε) δ`, and take `0 < η < 1`. No bound on `x` is needed, since the left side is 0 unless
`T x < 1`. -/
def LowerBound : Prop :=
  ∀ (T R n M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Protocol T R n M D Ω Msg) (ε δ η lam : ℝ),
    P.Ok → 0 < ε → P.KeyFree ε → 0 < δ → δ ≤ 1 → 0 < η → η < 1 → 0 < lam → P.Gap lam →
    ENNReal.ofReal (1 - (1 + T * (T + 1) / η ^ 2) * (T * ε / lam) - T * gain (T * ε) δ / (1 - η) ^ 2) * P.pass ≤
      ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * T) / (1 - gain (T * ε) δ) ^ T) *
        ∫⁻ E, P.talk.kept (fun d z => ∏ j, P.blurred δ j d E (z j)) ∂material R n M

/-- **The parts bound the least eigenvalue**, since the `k_j / r_j` are dual to the `ω_j`. -/
def GapFromParts : Prop :=
  ∀ (T R n M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] (P : Protocol T R n M D Ω Msg),
    P.Ok → (∀ j, P.reach j ≠ 0) → P.Gap (1 / ∑ j, ‖P.part j‖ ^ 2 / P.reach j ^ 2)

/-- *Covariances under the reference*, as in `Covariance.Narrow`: under all data, in each direction `a` the variances of the
pieces sum to at most that of a nonce of widths 124,000 and 24,500. -/
def Narrow (P : Protocol T 11 256 M D Ω Msg) : Prop :=
  ∀ d (a : Vec 11 256), ∑ j, evariance (fun y => ∑ rk, a rk * y rk) (P.talk.pieceDist j d) ≤
    ENNReal.ofReal (∑ rk, (width65 rk.1 * a rk) ^ 2)

/-- **ML-DSA-65's numbers**, with an opened commitment. The material has one deviation on each block, and each signer's
part along `ω_j` has a hard pair of deviations. An attempt passes with chance at most 1/52 at 9 signers, 1/950 at 13 and
1/27,000 at 17. -/
def Attempts : Prop :=
  ∀ (T N M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Protocol T 11 256 M D Ω Msg) (ρ₁ ρ₂ : ℝ),
    (T, N) ∈ [(9, 52), (13, 950), (17, 27000)] → P.Ok → (∀ d, ChallengeOk 49 (P.chal d)) → 0 < ρ₁ → 0 < ρ₂ →
    P.spread = blocks ρ₁ ρ₂ → (∀ j, 0 < P.reach j ∧ Hard (P.reach j * ρ₂) (P.reach j * ρ₁)) → Narrow P →
    P.Gap (1 / 10 ^ 5) → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / N

end LowerBounds.Reject.AnyLaw.Shares
