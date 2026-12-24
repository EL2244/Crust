import Graupel.Statement.Plain
/-! # Graupel: the rejection theorem for an abstract test

A block holds a hidden nonce `x` on 20,480 coordinates, cut into at most seven attempts. An accepted attempt shows its
part of `x + v + ε`, where the shift `v` depends on the key and `ε` is Gaussian noise. Each attempt also shows a label, which
is the opened value of the test. The theorem says that this view is close to a view with no shift, in which the label
and the accept bit come from public distributions. Over at most `M` attempts on `B` blocks, an event of simulated
probability `p` has real probability at most `F p ^ (449/450) + min B M · blockTerm`, with
`F = (blockFactor ^ min B M · attemptFactor ^ M) ^ (1/450)`: the form that a Renyi divergence of order 450 gives. At
`2 ^ 60` attempts, `F ≤ 2 ^ 0.115` and the added term is at most `2 ^ -136.7` (`Graupel.Rejection.FullCount`).

No key appears. An environment names the shift and the test of each attempt, after all that it has seen. It is a
classical strategy of unbounded power with coins of its own. Given the hidden state `ξ` of its block, each attempt
draws its label and bit with the chances `pa` and `pr`, apart from the other attempts, so a test's own coins are fresh
at each attempt. The hypothesis `Fair` says that each test performs Gaussian rejection within small tolerances.
Lengths are scaled so that `x + ε` has variance 1 in each coordinate: `ρ ^ 2` for `x` and `1 - ρ ^ 2` for `ε`.

This theorem is about abstract tests. `Graupel.Statement.RejectionFit` states that Graupel's own test is `Fair`, at a
hidden state with fresh signs at the places that the masks read. If `ξ` held the real signs there, it would fix the mask,
and the tolerances would fail (`Graupel.Witness.FitSpec`). `Graupel.Statement.Rejection` states the result for the real
test with no hypothesis on it. -/
noncomputable section
namespace Graupel.Rejection
/-- The factor that each block pays, `1 + 8037 / 2 ^ 69`. -/
def blockFactor : ℝ := 590295810358705659749 / 2 ^ 69
/-- The factor that each attempt pays, `1 + 82161 / 2 ^ 72`. -/
def attemptFactor : ℝ := 4722366482869645295857 / 2 ^ 72
/-- The term that each block adds, `80115 / 2 ^ 213`, about `2 ^ -196.7`. -/
def blockTerm : ℝ := 80115 / 2 ^ 213
end Graupel.Rejection
namespace Graupel.Rejection.Abstract
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ]

/-! ## Blocks and tests -/
/-- The standard Gaussian on the line. -/
abbrev gaussian₁ : Measure ℝ := gaussianReal 0 1
/-- The standard Gaussian on `ℝ ^ ι`. -/
def gaussian (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussian₁
/-- The squared Euclidean norm. -/
def normSq (u : ι → ℝ) : ℝ := ∑ a, u a ^ 2
/-- `y` on the coordinates of `S`, and 0 elsewhere. -/
def restrict (S : Finset ι) (y : ι → ℝ) : ι → ℝ := fun a => if a ∈ S then y a else 0
/-- The hidden state `ξ` of a block has the probability `w ξ` and gives the nonce `x ξ`. -/
structure Source (Ξ ι : Type) [Fintype Ξ] where
  w : Ξ → ℝ
  x : Ξ → ι → ℝ
  w_nonneg : ∀ ξ, 0 ≤ w ξ
  sum_w : ∑ ξ, w ξ = 1
/-- The attempts `j` of a block lie on disjoint, nonempty sets `I j` of coordinates. -/
structure Layout (ι J : Type) where
  I : J → Finset ι
  disj : ∀ j j', j ≠ j' → Disjoint (I j) (I j')
  rep : J → ι
  rep_mem : ∀ j, rep j ∈ I j
/-- A family of tests, named by the actions `a : V` on attempt `j`. Each has a shift `v`, a public distribution `P0` of the
label, a public rate `g` of acceptance at each label, and the true probabilities `pa` and `pr` of showing a label with
accept or reject, given the hidden state. -/
structure Tests (Y : Layout ι J) (V Λ Ξ : Type) where
  v : J → V → ι → ℝ
  supp : ∀ j a i, i ∉ Y.I j → v j a i = 0
  P0 : J → V → Λ → ℝ
  g : J → V → Λ → ℝ
  pa : J → V → Λ → Ξ → ℝ
  pr : J → V → Λ → Ξ → ℝ
variable {Y : Layout ι J}
/-- The simulated tests have no shift, draw the label from `P0` and accept at the rate `g`. -/
def Tests.simulated (A : Tests Y V Λ Ξ) : Tests Y V Λ Ξ :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, A.P0, A.g, fun j a l _ => A.P0 j a l * A.g j a l,
    fun j a l _ => A.P0 j a l * (1 - A.g j a l)⟩

/-! ## The hypothesis on the tests -/
/-- `-⟨x, v⟩ / α - ‖v‖ ^ 2 / (2 α)`, the logarithm of the ratio of the Gaussian densities of variance `α` at `x + v` and at `x`. -/
def logRatio (α : ℝ) (v x : ι → ℝ) : ℝ := -(x ⬝ᵥ v) / α - normSq v / (2 * α)
/-- The log-ratio `θ` of a test, and its part `θ'` that is linear in `x`. -/
def Tests.theta (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  logRatio (ρ ^ 2) (A.v j a) x
def Tests.theta' (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  -(x ⬝ᵥ A.v j a) / ρ ^ 2
/-- The mean of `Φ (x + ε)` over the noise. -/
def smooth (ρ : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ z, Φ (x + √(1 - ρ ^ 2) • z) ∂(gaussian ι)
/-- `f` reads only the coordinates in `S`. -/
def Reads (S : Finset ι) (f : (ι → ℝ) → ℝ) : Prop := ∀ y y', (∀ a ∈ S, y a = y' a) → f y = f y'
/-- The tests perform Gaussian rejection for shifts of norm `bb ρ` at most, at rates `g ≤ gb` with `g exp Smax ≤ cb`. The
bounds on the true probabilities are asked only where `|θ| ≤ cap`. While `θ ≤ Smax`, a label `l` comes with accept with
probability `P0(l) g(l) exp θ`, up to a relative error of `ρ0 + η |θ'|`. Above `Smax` it may fall short of that by a bounded
amount. The label alone has probability `P0(l) (1 + z(l, x))` up to `zh P0(l)`. Here `z` smooths a function `zt` that reads the
attempt's coordinates alone, is at most `zs` in size, has mean 0 under `P0`, and has a Gaussian mean of norm `res` at most. -/
structure FairWithin (S : Source Ξ ι) (ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ) (A : Tests Y V Λ Ξ)
    (zt : J → V → Λ → (ι → ℝ) → ℝ) : Prop where
  v_le : ∀ j a, normSq (A.v j a) ≤ bb ^ 2 * ρ ^ 2
  P0_pos : ∀ j a l, 0 < A.P0 j a l
  P0_sum : ∀ j a, ∑ l, A.P0 j a l = 1
  g_pos : ∀ j a l, 0 < A.g j a l
  g_le : ∀ j a l, A.g j a l ≤ gb
  c_le : ∀ j a l, A.g j a l * Real.exp Smax ≤ cb
  pa_nonneg : ∀ j a l ξ, 0 ≤ A.pa j a l ξ
  pr_nonneg : ∀ j a l ξ, 0 ≤ A.pr j a l ξ
  total : ∀ j a ξ, ∑ l, (A.pa j a l ξ + A.pr j a l ξ) = 1
  window : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap → A.theta ρ j a (S.x ξ) ≤ Smax →
    |A.pa j a l ξ - A.P0 j a l * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)))| ≤
      (ρ0 + η * |A.theta' ρ j a (S.x ξ)|) * (A.P0 j a l * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ))))
  above_le : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap → Smax < A.theta ρ j a (S.x ξ) →
    A.pa j a l ξ ≤ A.P0 j a l * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) * (1 + ρ1))
  above_ge : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap → Smax < A.theta ρ j a (S.x ξ) →
    A.P0 j a l * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) -
      gb * (Real.exp (A.theta ρ j a (S.x ξ)) - Real.exp Smax) - ρ1 * (A.g j a l * Real.exp Smax)) ≤
      A.pa j a l ξ
  zt_meas : ∀ j a l, Measurable (zt j a l)
  zt_dep : ∀ j a l, Reads (Y.I j) (zt j a l)
  zt_le : ∀ j a l y, |zt j a l y| ≤ zs
  zt_sum : ∀ j a y, ∑ l, A.P0 j a l * zt j a l y = 0
  zt_res : ∀ j a, ∑ l, A.P0 j a l * (∫ y, zt j a l y ∂(gaussian ι)) ^ 2 ≤ res ^ 2
  label : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap →
    |A.pa j a l ξ + A.pr j a l ξ - A.P0 j a l * (1 + smooth ρ (zt j a l) (S.x ξ))| ≤ zh * A.P0 j a l
/-- `ρ ^ 2 = 120/121`. -/
def rho : ℝ := √(120 / 121)
/-- The tolerances of the theorem, for shifts of norm at most `b ρ` with `b ≤ 0.06115`. In the order of `FairWithin`:
the window ends at `Smax ≥ 8.6 b`, the bounds hold where `|θ| ≤ 16.8 b`, `g ≤ 0.5675` and `g exp Smax ≤ 0.9602`, the
relative error in the window is `3 / 2^45 + (17 / 2^39) |θ'|`, the error above it `33 / 2^38`, and the label's
chance is within `P0(l) / 2^50` of its model, whose function `zt` has size at most `1 / 2^32` and Gaussian mean at most
`1 / 2^41`. -/
def Fair (S : Source Ξ ι) (A : Tests Y V Λ Ξ) : Prop :=
  ∃ b Smax zt, 0 < b ∧ b ≤ 0.06115 ∧ 8.6 * b ≤ Smax ∧ FairWithin S rho b Smax (16.8 * b) 0.5675 0.9602
    (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 32) (1 / 2 ^ 50) (1 / 2 ^ 41) A zt

/-! ## The game -/
/-- The label that a step shows. An idle step shows none. -/
def Label (Λ : Type) := Option Λ
instance instMeasurableSpaceLabel : MeasurableSpace (Label Λ) := ⊤
/-- The accept bit, and a vector that is 0 unless the attempt passed. -/
abbrev Response (ι : Type) := Bool × (ι → ℝ)
abbrev Shown (Λ ι : Type) := Label Λ × Response ι
/-- One attempt on a block with the hidden state `ξ`. -/
def attempt (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (j : J) (a : V) (ξ : Ξ) : Measure (Shown Λ ι) :=
  ∑ l, (ENNReal.ofReal (A.pa j a l ξ) • (gaussian ι).map (fun z =>
      (((some l : Option Λ), (true, restrict (Y.I j) (S.x ξ + A.v j a + √(1 - ρ ^ 2) • z))) : Shown Λ ι)) +
    ENNReal.ofReal (A.pr j a l ξ) • Measure.dirac (((some l : Option Λ), (false, 0)) : Shown Λ ι))
/-- A move names a block, one of its attempts and an action, or it is idle. -/
def Move (β J V : Type) := Option (β × J × V)
instance instMeasurableSpaceMove {β : Type} : MeasurableSpace (Move β J V) := ⊤
instance instMeasurableSingletonClassMove {β : Type} : MeasurableSingletonClass (Move β J V) := ⟨fun _ => trivial⟩
instance instCountableMove {β : Type} [Countable β] [Countable V] : Countable (Move β J V) :=
  inferInstanceAs (Countable (Option (β × J × V)))
/-- A first state, and then one message for each step. -/
def History (A : Type u) (M : ℕ → Type u) : ℕ → Type u
  | 0 => A
  | n + 1 => History A M n × M n
section
variable {A : Type u} {M : ℕ → Type u} [MeasurableSpace A] [∀ n, MeasurableSpace (M n)]
instance instMeasurableSpaceHistory : ∀ n, MeasurableSpace (History A M n)
  | 0 => inferInstanceAs (MeasurableSpace A)
  | n + 1 => @Prod.instMeasurableSpace (History A M n) (M n) (instMeasurableSpaceHistory n) _
/-- The distribution of the history after `n` steps, when step `t` draws its message from `k t` at the past. -/
def run (μ : Measure A) (k : ∀ t, Kernel (History A M t) (M t)) : ∀ n, Measure (History A M n)
  | 0 => μ
  | n + 1 => (run μ k n ⊗ₘ k n : Measure (History A M n × M n))
end
/-- The step that answers the move `ch h` chosen from the history `h`. -/
def step {M : Type} [MeasurableSpace M] {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (m : V → Measure M) {H : Type} [MeasurableSpace H] (ch : H → V) (hch : Measurable ch) : Kernel H M :=
  (Kernel.ofFunOfCountable m).comap ch hch
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
/-- The environment's coins in `A₀`, and what the first `t` steps showed. -/
abbrev Past (A₀ Λ ι : Type) (t : ℕ) := History A₀ (fun _ => Shown Λ ι) t
/-- The attempts that the strategy `ch` has used along a history. -/
def used (ch : ∀ t, Past A₀ Λ ι t → Move β J V) : ∀ t, Past A₀ Λ ι t → Finset (β × J)
  | 0, _ => ∅
  | t + 1, h => match (ch t h.1 : Option (β × J × V)) with
    | none => used ch t h.1
    | some m => insert (m.1, m.2.1) (used ch t h.1)
/-- The strategy uses each attempt of each block once at most. -/
def Legal (ch : ∀ t, Past A₀ Λ ι t → Move β J V) : Prop :=
  ∀ t h B j a, ch t h = (some (B, j, a) : Option (β × J × V)) → (B, j) ∉ used ch t h
/-- The answer to a move, for the hidden states `ξ` of the blocks. -/
def respond (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (ξ : β → Ξ) (m : Move β J V) : Measure (Shown Λ ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (((none : Option Λ), (false, 0)) : Shown Λ ι)
  | some m => attempt S ρ A m.2.1 m.2.2 (ξ m.1)
/-- The distribution of the history after `T` steps, over independent blocks and the coins `μ`. -/
def process [Countable V] (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (μ : Measure A₀)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) : Measure (Past A₀ Λ ι T) :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) • run μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T

/-! ## The nonce -/
/-- `U` is orthogonal, and all its entries have one size. -/
structure Flat (U : Matrix ι ι ℝ) : Prop where
  orth : Uᵀ * U = 1
  flat : ∀ a i, U a i ^ 2 = 1 / (Fintype.card ι : ℝ)
/-- A vector of signs, and `y` with these signs. -/
def sign (ε : ι → Bool) (a : ι) : ℝ := if ε a then 1 else -1
def flip (ε : ι → Bool) (y : ι → ℝ) : ι → ℝ := fun a => sign ε a * y a
/-- The mean over uniform signs. -/
def average (f : (ι → Bool) → ℝ) : ℝ := (∑ ε, f ε) / 2 ^ Fintype.card ι
/-- A distribution of the signs, by its density `φ` against the uniform one. -/
structure Signs (ι : Type) [Fintype ι] [DecidableEq ι] where
  φ : (ι → Bool) → ℝ
  nonneg : ∀ ε, 0 ≤ φ ε
  mean : average φ = 1
/-- The density lies within 1/14,000 of 1, and within `2 ^ -20.5` of it in the mean square. -/
def NearUniform (σ : Signs ι) : Prop := (∀ ε, |σ.φ ε - 1| ≤ 1 / 14000) ∧ average (fun ε => (σ.φ ε - 1) ^ 2) ≤ 1 / 2 ^ 41
/-- The hidden state of a block: a sign and four residues for each coordinate. -/
abbrev Hidden (ι : Type) := (ι → Bool) × (ι → (ZP × ZP) × (ZP × ZP))
/-- A coordinate before mixing: the step maps on four residues, over the standard deviation `√(12531020/769)` of their
sum. -/
def unmixed (φ : (ZP × ZP) × (ZP × ZP)) : ℝ :=
  (step0 φ.1.1 + step1 φ.1.2 + (step0 φ.2.1 + step1 φ.2.2) : ℤ) / √(12531020 / 769)
/-- The nonce: uniform residues, independent of the signs, are mapped, mixed by `U`, given signs and scaled by `ρ`. -/
def source (U : Matrix ι ι ℝ) (σ : Signs ι) : Source (Hidden ι) ι where
  w ξ := σ.φ ξ.1 / Fintype.card (Hidden ι)
  x ξ := rho • flip ξ.1 (U *ᵥ fun i => unmixed (ξ.2 i))
  w_nonneg ξ := div_nonneg (σ.nonneg _) (Nat.cast_nonneg _)
  sum_w := by
    rw [← σ.mean, average, Fintype.sum_prod_type, Fintype.card_prod, sum_div]
    refine sum_congr rfl fun ε _ => ?_
    dsimp only
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun (β := Bool), Fintype.card_bool]
    push_cast; field_simp

/-! ## The claim -/
/-- **The rejection theorem.** For fair tests and each legal strategy that uses at most `M` attempts, in any number of steps
and on any finite set `β` of blocks, the real probability of an event is bounded by its simulated probability. Each block
pays the factor `blockFactor` and adds `blockTerm`, and each attempt pays the factor `attemptFactor`. The number of blocks
is taken as the smaller of the number of blocks in `β` and `M`. -/
def Claim : Prop := ∀ (ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype Λ]
  (Y : Layout ι J) (U : Matrix ι ι ℝ) (σ : Signs ι) (A : Tests Y V Λ (Hidden ι)),
  Fintype.card ι = 20480 → Fintype.card J ≤ 7 → Flat U → NearUniform σ → Fair (source U σ) A →
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)), Legal ch →
  ∀ T M, (∀ h, #(used ch T h) ≤ M) → ∀ E, MeasurableSet E →
    process (source U σ) rho A μ ch hch T E ≤
      .ofReal ((blockFactor ^ min (Fintype.card β) M * attemptFactor ^ M) ^ (1 / 450 : ℝ)) *
          process (source U σ) rho A.simulated μ ch hch T E ^ (449 / 450 : ℝ) +
        (min (Fintype.card β) M : ℕ) * .ofReal blockTerm
end Graupel.Rejection.Abstract
