import Glaze.Counted.Statement.Ledger
/-! # Glaze with a count for each signer set: one noisy copy answers all releases

The second claim of Lemma 1 of proofs/glaze-set-counts.md, and Lemma 4 (a) there. A player stands for all of Game 8 but the nonces of the honest signers:
the adversary, oracles, picks, strings, sums of scores and
aborts. It may know the hidden key `s*`. It starts blocks, arms attempts, and releases or drops them. Two hosts answer. The *first half* draws each last image uniformly given the pick, and at a release the
nonces of the `t` honest signers on their cosets. The host on *slots* holds an account and a slot for each block that waits, and reads the key only through `V` and the products `c t*`.

**The rules are given.** Both hosts serve only what Lemma 3 allows: `n_P` pools for a set, one block on a lane, challenges under the peak, sums of at most `U` at each root of a pool, and no release after a
drop. `Statement/Rules` states these rules for sets of `T` on steps of honest members, and `Glaze/Counted` in a game of the joined form on ML-DSA-65, but for
the peak, which `Glaze/Counted/Statement/Ledger` gives for admissible
picks. No claim here ties the hosts to a game of parties.
**The model.** A release closes its slot in the same act. A block may be armed at any time while it waits. A block that completes and does not wait takes
uniform images, which the player draws itself.
**The loop.** The player picks the test that stops a loop. The hosts serve it only if it passes on a uniform image with chance `p₀` or more, so under even cosets a loop takes at most `e_s/p₀` rounds in the mean
(`Stops`). Both hosts decide this floor exactly, which is a count over all images and no cheap step. A player whose tests always lie at or over the floor is never refused by this count, but the written hosts still run it, and no claim drops it. The pick loop of Glaze is such a test (`Loop`).
By Lemma 4 (b) of proofs/glaze-calls.md its chance is near `2⁻¹⁰` or more at each share of admissible challenges, and near `0.3/64 = 2^-7.7` or more at the measured
share. Neither figure is proved here.
**Limits.** Corruption is static, the player is classical, draws are exact, and loops run to their end. The host on slots is a formula over exact reals, and its work and precision are not counted. -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Finset Function MeasureTheory ProbabilityTheory Matrix Classical
open JointTest (mix Chal)
open Glaze.Game.Joined.Counted (power)
open scoped ENNReal

/-- `n` polynomials and the images `W`: the map `[A | I]` modulo `q`, the variances from which it smooths and the error `ε`; `σ²` on the part that holds each polynomial; `T`, `N`, the honest parties `H*`
and `p(t)`; `n_P`, `n_o`, `U`, the peak `P`, `η` and the floor `p₀` on the chance that a round stops. The switch for the test of the ledger serves a control. -/
structure Frame (n : ℕ) (W : Type) [AddCommGroup W] where
  (image : Vec n ℤ →+ W) (floor : Vec n ℝ) (ε : ℝ) (least : Fin n → ℝ) (T N : ℕ) (H : Finset (Fin N)) (p : ℕ → ℝ) (pools lanes : ℕ) (bound peak η : ℝ) (chance : ℝ≥0∞) (tests : Bool := true)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n * 256))
abbrev Square (n : ℕ) := Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ
variable {n : ℕ} {W Y α : Type} [AddCommGroup W] [Fintype W] (F : Frame n W)
/-- The matrix `C` of the product by `c`, a matrix on a point, the normal density `φ_v` with the variances `v`, and the discrete Gaussian with these weights around `u`. -/
def times (c : Chal) : Square n := .of fun i k => scale c (Pi.single k 1) i
def onto (M : Square n) (x : Space n) : Space n := WithLp.toLp 2 (M *ᵥ x)
def density (v x : Vec n ℝ) : ℝ := ∏ i, Real.exp (-x i ^ 2 / (2 * v i)) / √(2 * Real.pi * v i)
def around (v u : Vec n ℝ) : PMF (Vec n ℤ) := each _ fun i => gauss √(v i) (u i)

namespace Frame
/-- **A good matrix** (Rime's Lemma 3 (a)). From the floor on and at each real centre, the densities on a coset sum to `1/|W|` within `1 ± ε`. -/
def Even : Prop := ∀ v : Vec n ℝ, F.floor ≤ v → ∀ (u : Vec n ℝ) (w : W),
  let x := Fintype.card W * ∑' z, if F.image z = w then ENNReal.ofReal (density v fun i => z i - u i) else 0
  .ofReal (1 - F.ε) ≤ x ∧ x ≤ .ofReal (1 + F.ε)
def Fits : Prop := #F.H = F.N - F.T + 1 ∧ 1 ≤ F.T ∧ F.T ≤ F.N ∧ (∀ i, 0 < F.floor i) ∧ (∀ k, 0 < F.least k) ∧ 0 ≤ F.ε ∧ F.ε < 1 ∧ 0 ≤ F.bound ∧ 0 < F.peak ∧ 2⁻¹ ≤ F.η ∧ F.η < 1 ∧ 0 < F.chance
/-- `e_s`, `w_t`, `N_t` and the diagonal of `Π₀`. -/
def smooth : ℝ := (1 + F.ε) / (1 - F.ε)
def weight (t : ℕ) : ℝ := (1 - t * F.p t) ^ 2 / t
def sets (t : ℕ) : ℕ := if t ≤ F.T then (F.N - F.T + 1).choose t * (F.T - 1).choose (F.T - t) else 0
def first : Vec n ℝ := fun i => F.pools / F.least i.divNat * (F.bound + F.lanes * F.peak / F.η) * ∑ t ∈ Icc 1 (F.N - F.T + 1), F.sets t * F.weight t
/-- A pool of a set of `T`. A place for a block is a lane of such a pool, or a number for a block of a large set. -/
abbrev Pool := {S : Finset (Fin F.N) // #S = F.T} × Fin F.pools
abbrev Lane := (F.Pool × Fin F.lanes) ⊕ ℕ
end Frame

/-- An attempt: the pick `c`, the known parts of the rests of the honest signers `0, …, t - 1`, the images of all but signer 0, the draw of index and values in a round of the pick loop, and its test on the last
image and these values. -/
structure Attempt (n : ℕ) (W Y : Type) where (c : Chal) (known : ℕ → Vec n ℝ) (images : ℕ → W) (values : PMF Y) (stop : W → Y → Prop)
/-- A round on a uniform image. Given that it stops, this law is called `u`. -/
def Attempt.plain (x : Attempt n W Y) : PMF (W × Y) := do pure (← Common.unif W, ← x.values)
/-- A block that waits: the count `t` of honest signers, the share of `s*` in a rest, the diagonal of `Σ₀` at its row, and the armed attempts with their last images, the newest first. -/
structure Block (n : ℕ) (W Y : Type) where (t : ℕ) (share : ℝ) (narrow : Vec n ℝ) (armed : List (Attempt n W Y × W))
/-- What both hosts keep and the player knows: the blocks, the sums of `|c(ζ)|²` over the releases of each pool, and the sum of `t + 2` over the armed attempts. -/
structure Book (Y : Type) where (held : F.Lane → Option (Block n W Y)) (spent : F.Pool → Fin 256 → ℝ) (paid : ℕ)
inductive Call (Y : Type) | start (l : F.Lane) (t : ℕ) (narrow : Vec n ℝ) | arm (l : F.Lane) (x : Attempt n W Y) | release (l : F.Lane) (j : ℕ) | drop (l : F.Lane)
abbrev Call.Reply : Call F Y → Type | start .. | drop _ => Unit | arm .. => Option (W × Y) | release .. => Option (Vec n ℤ)
abbrev Player (Y α : Type) := Prog (Call F Y) (Call.Reply F) α

variable {F}
namespace Block
variable (B : Block n W Y) (x : Attempt n W Y)
/-- `e_t`, `Σ = Σ₀ + 16²`, and the vector `c k` for the sum `k` of the known parts. -/
def e : ℝ := 1 - B.t * B.share
def cov : Vec n ℝ := fun i => B.narrow i + 256
def shift : Vec n ℝ := scale x.c (∑ i ∈ range B.t, x.known i)
end Block
namespace Book
variable (b : Book F Y)
def empty : Book F Y := ⟨fun _ => none, 0, 0⟩
/-- The place is free, and the row has `ω² ≤ 1 - η`, where `ω² Σ₀` is the floor or more. A set of `T` has its own `t` and a row with `Σ₀ ≥ σ²`. -/
def Starts (l : F.Lane) (t : ℕ) (narrow : Vec n ℝ) : Prop := b.held l = none ∧ 1 ≤ t ∧ F.floor ≤ (1 - F.η) • narrow ∧
  ∀ k, l = .inl k → t = #(k.1.1.1 ∩ F.H) ∧ ∀ i, F.least i.divNat ≤ narrow i
/-- The share is `p(t)` in a set of `T`, and `1/t` in a large set. -/
def started (l : F.Lane) (t : ℕ) (narrow : Vec n ℝ) : Book F Y := { b with held := update b.held l (some ⟨t, l.elim (fun _ => F.p t) fun _ => 1 / t, narrow, []⟩) }
def armed (l : F.Lane) (B : Block n W Y) (x : Attempt n W Y) (w : W) : Book F Y :=
  { b with held := update b.held l (some { B with armed := (x, w) :: B.armed }), paid := b.paid + (B.t + 2) }
def dropped (l : F.Lane) : Book F Y := { b with held := update b.held l none }
def released (l : F.Lane) (c : Chal) : Book F Y := { b.dropped l with spent := l.elim (fun k => update b.spent k.1 (b.spent k.1 + power c)) fun _ => b.spent }
/-- The block of an attempt that is served: the pick lies under the peak, and a round stops with chance `p₀` or more. -/
def arms (l : F.Lane) (x : Attempt n W Y) : Option (Block n W Y) := (b.held l).filter fun _ => (∀ j, power x.c j ≤ F.peak) ∧ F.chance ≤ x.plain.toOuterMeasure {r | x.stop r.1 r.2}
/-- Block, attempt and last image of a release that is served: the sums of the pool stay within `U`. -/
def releases (l : F.Lane) (j : ℕ) : Option (Block n W Y × Attempt n W Y × W) := do
  let B ← b.held l; let x ← B.armed[j]?
  if F.tests → ∀ k, l = .inl k → ∀ r, b.spent k.1 r + power x.1.c r ≤ F.bound then some (B, x) else none
end Book

/-! ## The first half -/
/-- A release under `𝒬`: each honest nonce lies on its coset around minus `c` times its rest, and `z̄ = c s* + ∑ y_i`. -/
def Block.release (B : Block n W Y) (F : Frame n W) (s : Vec n ℤ) (x : Attempt n W Y) (w : W) : PMF (Vec n ℤ) :=
  (fun y => scale x.c s + ∑ i, y i) <$> each B.t fun i =>
    given (around B.cov (-scale x.c (B.share • (fun k => (s k : ℝ)) + x.known i))) (F.image · = if i.val = 0 then w else x.images i)
def firstHalf (s : Vec n ℤ) : (x : Call F Y) → Book F Y → PMF (x.Reply F × Book F Y)
  | .start l t v, b => pure ((), if b.Starts l t v then b.started l t v else b)
  | .arm l x, b => (b.arms l x).elim (pure (none, b)) fun B => (fun r => (some r, b.armed l B x r.1)) <$> given x.plain fun r => x.stop r.1 r.2
  | .release l j, b => (b.releases l j).elim (pure (none, b)) fun (B, x, w) => (fun z => (some z, b.released l x.c)) <$> B.release F s x w
  | .drop l, b => pure ((), b.dropped l)

/-! ## Slots -/
namespace Block
variable (F) (B : Block n W Y) (x : Attempt n W Y)
/-- The precision `a = w_t P/(η σ²)` of the slot, and `D`. At `e_t = 0` both are zero, so the slot is empty and the loop runs as written. -/
def slot : Vec n ℝ := fun i => B.e ^ 2 / B.t * (F.peak / (F.η * F.least i.divNat))
def part : Vec n ℝ := fun i => if B.e = 0 then 0 else F.η * F.least i.divNat
/-- The map `e_t C/a`, and the map `e_t Cᵀ (t Σ)⁻¹` of a release. -/
def lift : Square n := (B.e • times x.c) * diagonal (B.slot F)⁻¹
def back : Square n := (B.e • times x.c)ᵀ * diagonal (B.t • B.cov)⁻¹
/-- One round: a real centre with mean `e_t C V_ℓ/a - c k` and covariance `t D - E`, an integer vector of covariance `t (Σ - D)` around it, and the values. -/
def round (V : Space n) : PMF (Vec n ℤ × Y) := do
  pure (← mix (multivariateGaussian (onto (B.lift F x) V - WithLp.toLp 2 (B.shift x)) (diagonal (B.t • B.part F) - B.lift F x * (B.e • times x.c)ᵀ))
    fun h => around (B.t • (B.cov - B.part F)) h, ← x.values)
/-- The last image, from `z̄`, the product `c t*` and the other images. -/
def last (ct : Chal → W) (z : Vec n ℤ) : W := F.image z - ct x.c - ∑ i ∈ Ico 1 B.t, x.images i
end Block
/-- The mean of the payoff `g` under slots. The account is `(Π', V')`, and each place holds `V_ℓ` and the kept vectors of its attempts. An abort pays nothing. -/
def slots (ct : Chal → W) (g : α → Book F Y → ℝ≥0∞) : Player F Y α → Book F Y → Square n → Space n → (F.Lane → Space n × List (Vec n ℤ)) → ℝ≥0∞
  | .ret a, b, _, _, _ => g a b
  | .draw p f, b, P, V, v => mean p fun y => slots ct g (f y) b P V v
  | .ask (.start l t w) f, b, P, V, v => if b.Starts l t w then
      let a := diagonal (((b.started l t w).held l).elim 0 (·.slot F))
      if (P - a).PosSemidef then
        ∫⁻ u, slots ct g (f ()) (b.started l t w) (P - a) (V - u) (update v l (u, [])) ∂multivariateGaussian (onto (a * P⁻¹) V) (a - a * P⁻¹ * a)
      else 0
    else slots ct g (f ()) b P V v
  | .ask (.arm l x) f, b, P, V, v => (b.arms l x).elim (slots ct g (f none) b P V v) fun B =>
      mean (given (B.round F x (v l).1) fun r => x.stop (B.last F x ct r.1) r.2) fun r =>
        slots ct g (f (some (B.last F x ct r.1, r.2))) (b.armed l B x (B.last F x ct r.1)) P V (update v l ((v l).1, r.1 :: (v l).2))
  | .ask (.release l j) f, b, P, V, v => (b.releases l j).elim (slots ct g (f none) b P V v) fun (B, x, _) =>
      let z := (v l).2.getD j 0
      slots ct g (f (some z)) (b.released l x.c) (P + (diagonal (B.slot F) - B.back x * (B.e • times x.c)))
        (V + ((v l).1 - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i))) v
  | .ask (.drop l) f, b, P, V, v => (b.held l).elim (slots ct g (f ()) (b.dropped l) P V v) fun B =>
      slots ct g (f ()) (b.dropped l) (P + diagonal (B.slot F)) (V + (v l).1) v
/-- The start from the copy `V`, and the law of `V`: normal with mean `Π₀ s*` and covariance `Π₀`. -/
def fromCopy (ct : Chal → W) (g : α → Book F Y → ℝ≥0∞) (p : Player F Y α) (V : Space n) : ℝ≥0∞ := slots ct g p .empty (diagonal F.first) V fun _ => (0, [])
def Frame.copy (F : Frame n W) (s : Vec n ℤ) : Measure (Space n) := multivariateGaussian (onto (diagonal F.first) (WithLp.toLp 2 fun i => s i)) (diagonal F.first)

/-! ## The claims -/
/-- For all sizes, images, countable values and frames that fit. -/
def Each (P : ∀ {n : ℕ} {W : Type} [AddCommGroup W] [Fintype W] (Y : Type), Frame n W → Prop) : Prop :=
  ∀ (n : ℕ) (W Y : Type) [AddCommGroup W] [Fintype W] [Countable Y] (F : Frame n W), F.Fits → P Y F
/-- **Lemma 1, second claim.** The law of `z̄` is at most `e_s^t` times the weight `φ_(tΣ)(z̄ + c k - e_t c s*)` on its coset. -/
def Release : Prop := Each fun {n W} _ _ Y F => F.Even → ∀ (B : Block n W Y) s x w, 1 ≤ B.t → F.floor ≤ (1 - F.η) • B.narrow →
  RatioLe (.ofReal (F.smooth ^ B.t)) (B.release F s x w)
    (given (around (B.t • B.cov) (B.e • scale x.c (fun k => (s k : ℝ)) - B.shift x)) fun z => B.last F x (fun c => F.image (scale c s)) z = w)
/-- **Lemma 4 (a).** For each key, player and payoff, the first half has at most `∏ e_s^(t + 2)` times the mass under slots. -/
def Slots : Prop := Each fun {n _} _ _ Y F => F.Even → F.tests → ∀ (s : Vec n ℤ) (α : Type) (p : Player F Y α) (g : α → Book F Y → ℝ≥0∞),
  mean (lawWith (firstHalf s) p .empty) (fun r => g r.1 r.2) ≤
    ∫⁻ V, fromCopy (fun c => F.image (scale c s)) (fun a b => .ofReal (F.smooth ^ b.paid) * g a b) p V ∂F.copy s
/-- **The steps are defined**, for each map to images: `E ⪯ t D`, `w_t X ⪯ η a`, and `Σ - D` lies over the floor. -/
def Steps : Prop := Each fun {n W} _ _ Y F => ∀ (b : Book F Y) l t w, b.Starts l t w → ∀ B ∈ (b.started l t w).held l, ∀ x : Attempt n W Y, (∀ j, power x.c j ≤ F.peak) →
  (diagonal (B.t • B.part F) - B.lift F x * (B.e • times x.c)ᵀ).PosSemidef ∧ (F.η • diagonal (B.slot F) - B.back x * (B.e • times x.c)).PosSemidef ∧ F.floor ≤ B.cov - B.part F
/-- **The abort at Open never occurs**, for each map to images: from each copy the run under slots has mass 1, where a loop that cannot stop counts as one round. Its mean is measurable in the copy. -/
def Defined : Prop := Each fun {_ W} _ _ Y F => F.tests → ∀ (ct : Chal → W) (α : Type) (p : Player F Y α),
  (∀ V, fromCopy ct (fun _ _ => 1) p V = 1) ∧ ∀ g, Measurable (fromCopy ct g p)
/-- **Lemma 4 (b), the step that is new.** Whatever the slot holds, a round stops with a chance within `e_s` of `P₀`, its chance on a uniform image. So a loop that is served stops in each round with
chance `p₀/e_s` or more. -/
def Stops : Prop := Each fun {n W} _ _ Y F => F.Even → ∀ (b : Book F Y) l t w, b.Starts l t w → ∀ B ∈ (b.started l t w).held l, ∀ (x : Attempt n W Y) ct V,
  let P₀ := x.plain.toOuterMeasure {r | x.stop r.1 r.2}
  let P := (B.round F x V).toOuterMeasure {r | x.stop (B.last F x ct r.1) r.2}
  P ≤ .ofReal F.smooth * P₀ ∧ P₀ ≤ .ofReal F.smooth * P
/-- **The pick loop of Glaze is such a round.** It draws a place among `J` (64 in proofs/glaze.md), puts the value `v` there beside uniform values, and stops if
the image lies in `𝒢` and the rule picks this place. Let `π` be
the chance that the rule picks `v` on a uniform image in `𝒢` and uniform values. Then `P₀ = π |Val| |𝒢|/(|W| |J|)`, and `u` is uniform given that the pick is `v`. -/
def Loop : Prop := ∀ (n : ℕ) (W J Val : Type) [AddCommGroup W] [Fintype W] [Fintype J] [Nonempty J] [Fintype Val] [Nonempty Val] (G : Finset W) (some' : G.Nonempty)
  (pick : W → (J → Val) → Option J) (v : Val) (x : Attempt n W (J × (J → Val))),
  x.values = (do let j ← Common.unif J; let y ← Common.unif (J → Val); pure (j, update y j v)) → (∀ w y, x.stop w y ↔ w ∈ G ∧ pick w y.2 = some y.1) →
  let both : PMF (W × (J → Val)) := do pure (← PMF.uniformOfFinset G some', ← Common.unif _)
  let Hit (r : W × (J → Val)) := ∃ j, pick r.1 r.2 = some j ∧ r.2 j = v
  let π := both.toOuterMeasure {r | Hit r}
  x.plain.toOuterMeasure {r | x.stop r.1 r.2} = π * Fintype.card Val * #G / (Fintype.card W * Fintype.card J) ∧
  (π ≠ 0 → (given x.plain fun r => x.stop r.1 r.2).map (fun r => (r.1, r.2.2)) = given both Hit)

end SetCounts
