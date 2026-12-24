import LowerBounds.Aggregate.Quantum.Proof.Forms
import LowerBounds.Aggregate.Proof.Prob
/-! # The three parties on three oracles

The value of a run in which set-up, aggregator and verifier each have an oracle of their own. The oracles are changed
from the last party to the first, so that each weight is that of the first run. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Matrix _root_.Quantum _root_.Quantum.Textbook _root_.Quantum.Reset
open Common (avg)
open scoped ENNReal
/-- The weight of the points that meet `B`. -/
def within {T : Type} [Fintype T] (B : T → Prop) (f : T → ℝ) : ℝ := ∑ t, if B t then f t else 0
theorem within_nonneg {T : Type} [Fintype T] (B : T → Prop) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ within B f :=
  Finset.sum_nonneg fun t _ => by split_ifs; exacts [hf t, le_rfl]
namespace Parties
variable {X Ω I : Type} {V : X → Type} {N : ℕ} (P : Parties X V Ω I N)

/-- The distribution of the aggregate. -/
def outs (g : (x : X) → V x) (σ : I) (st : P.St) : PMF (List Bool) := law g (P.agg (P.shown st) σ) P.start'
/-- All that follows set-up. -/
def rest (g : (x : X) → V x) (σ : I) (st : P.St) : Tree P.S X V (Outcome N) :=
  .draw (P.outs g σ st) fun a => andThen (P.ver st a) fun b => .ret ⟨a, P.named st a, b⟩
def value (g₁ g₂ g₃ : (x : X) → V x) (ω : Ω) (σ : I) (φ : Outcome N → ℝ≥0∞) : ℝ≥0∞ :=
  ends g₁ (fun st => frm g₃ φ (P.rest g₂ σ st)) (P.setup ω) P.start
/-- The chance of `E` when set-up, aggregator and verifier call `g₁`, `g₂` and `g₃`. -/
def chance (g₁ g₂ g₃ : (x : X) → V x) (ω : Ω) (σ : I) (E : Outcome N → Prop) : ℝ := (P.value g₁ g₂ g₃ ω σ (ind E)).toReal
/-- The limits, with those of set-up and aggregator named. -/
structure Limits (n n' q d h : ℕ) : Prop where
  (u : M P.start = 1) (u' : M P.start' = 1) (dq : d ≤ q) (ver : ∀ st a, Fits (P.ver st a) q d h)
  (setup : ∀ ω, Calls (P.setup ω) n) (agg : ∀ p σ, Calls (P.agg p σ) n')
theorem Counts.limits {P : Parties X V Ω I N} {Q q d h} (c : P.Counts Q q d h) :
    ∃ n n', n + n' + (q + h) ≤ Q ∧ P.Limits n n' q d h := by
  obtain ⟨n, n', h1, h2, h3⟩ := c.all
  exact ⟨n, n', h1, by rw [M, c.unit.1, ENNReal.ofReal_one], by rw [M, c.unit.2, ENNReal.ofReal_one], c.ver.1, c.ver.2, h2, h3⟩

theorem rest_eq (g₂ g₃ : (x : X) → V x) (σ φ st u) : frm g₃ φ (P.rest g₂ σ st) u =
    ∑' a, P.outs g₂ σ st a * frm g₃ (fun b => φ ⟨a, P.named st a, b⟩) (P.ver st a) u := by
  simp only [rest, frm, frm_andThen]
  exact tsum_congr fun a => congrArg _ (frm_ends ..).symm

variable {P} {n n' q d h : ℕ} (c : P.Limits n n' q d h)
include c
theorem fits_rest (g σ st) : Fits (P.rest g σ st) (q + 0) (d + 0) (h + 0) :=
  fun a _ => fits_andThen (c.ver st a) fun _ => trivial
theorem setup_le (g ω) {Φ} {b : ℝ≥0∞} (hΦ : ∀ st u, Φ st u ≤ b * M u) : ends g Φ (P.setup ω) P.start ≤ b := by
  obtain ⟨_, _, -, f⟩ := c.setup ω
  exact (ends_le g _ f hΦ).trans (by rw [c.u, mul_one])
theorem value_le (g₁ g₂ g₃ ω σ) {φ} (hφ : ∀ o, φ o ≤ 1) : P.value g₁ g₂ g₃ ω σ φ ≤ 1 :=
  setup_le c _ _ fun st u => (frm_le _ hφ (fits_rest c _ _ st) u).trans (one_mul _).ge
theorem value_ne_top (g₁ g₂ g₃ ω σ) (E : Outcome N → Prop) : P.value g₁ g₂ g₃ ω σ (ind E) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (value_le c _ _ _ _ _ (ind_le E))
theorem chance_le_one (g₁ g₂ g₃ ω σ E) : P.chance g₁ g₂ g₃ ω σ E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact value_le c _ _ _ _ _ (ind_le E))
theorem pr_run (H H' ω σ E) : pr (P.run H H' ω σ) E = P.chance H H' H ω σ E := by
  obtain ⟨_, _, -, f⟩ := c.setup ω
  have := frm_eq H (ind E) (fits_andThen f (fits_rest c H' σ)) P.start
  rw [c.u, mul_one, frm_andThen] at this
  exact (pr_eq _ _).trans (congrArg _ this)
omit c in
theorem frm_mono {S : Regs} {α : Type} (g : (x : X) → V x) {φ φ' : α → ℝ≥0∞} (e : ∀ a, φ a ≤ φ' a) (t : Tree S X V α) (u) :
    frm g φ t u ≤ frm g φ' t u := by
  rw [frm_ends, frm_ends]; exact ends_mono _ _ _ fun a u => mul_le_mul_left (e a) _
theorem chance_mono (g₁ g₂ g₃ ω σ) {E E' : Outcome N → Prop} (e : ∀ o, E o → E' o) :
    P.chance g₁ g₂ g₃ ω σ E ≤ P.chance g₁ g₂ g₃ ω σ E' :=
  ENNReal.toReal_mono (value_ne_top c _ _ _ _ _ _) (ends_mono _ _ _ fun st u => frm_mono _ (fun o => by
    unfold ind; split_ifs with a b
    exacts [le_rfl, (b (e o a)).elim, zero_le, le_rfl]) _ _)
theorem chance_never (g₁ g₂ g₃ ω σ) {E : Outcome N → Prop} (e : ∀ o, ¬ E o) : P.chance g₁ g₂ g₃ ω σ E = 0 := by
  have : P.value g₁ g₂ g₃ ω σ (ind E) ≤ 0 := setup_le c _ _ fun st u => by
    rw [frm_ends]; exact ends_le _ _ (fits_rest c _ _ st) fun o u => by simp [ind, e o]
  rw [chance, le_zero_iff.1 this, ENNReal.toReal_zero]

/-! ## A change of the three oracles -/
variable [Fintype X]
omit c
variable (P) in
/-- The weight of aggregator and verifier at a point. -/
def later (g₁ g₂ g₃ : (x : X) → V x) (ω : Ω) (σ : I) (x : X) : ℝ≥0∞ :=
  ends g₁ (fun st u => wt g₂ (P.agg (P.shown st) σ) P.start' x * M u + ∑' a, P.outs g₂ σ st a * wt g₃ (P.ver st a) u x)
    (P.setup ω) P.start
include c
theorem first_total (g ω) : ∑ x, wt g (P.setup ω) P.start x ≤ n := by
  obtain ⟨_, _, l, f⟩ := c.setup ω
  simpa only [c.u, mul_one] using wt_total g f l P.start
theorem later_total (g₁ g₂ g₃ ω σ) : ∑ x, P.later g₁ g₂ g₃ ω σ x ≤ (n' + (q + h) : ℕ) := by
  simp only [later, ← ends_sum]
  refine setup_le c _ _ fun st u => ?_
  obtain ⟨_, _, l, f⟩ := c.agg (P.shown st) σ
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← wsum_fin, Nat.cast_add, add_mul]
  refine add_le_add (mul_le_mul_left (by simpa only [c.u', mul_one] using wt_total g₂ f l P.start') _) ?_
  exact (wsum_le fun a _ => wt_total g₃ (c.ver st a) le_rfl u).trans (psum_const _ _).le

theorem value_change {g₁ g₂ g₃ g₁' g₂' g₃' : (x : X) → V x} {B B' : Set X} (e₁ : ∀ x, x ∉ B → g₁' x = g₁ x)
    (e₂ : ∀ x, x ∉ B' → g₂' x = g₂ x) (e₃ : ∀ x, x ∉ B' → g₃' x = g₃ x) (ω σ) {φ} (hφ : ∀ o, φ o ≤ 1) {r : ℝ} (h0 : 0 < r)
    (h1 : r ≤ 1) : P.value g₁ g₂ g₃ ω σ φ ≤ P.value g₁' g₂' g₃' ω σ φ + (.ofReal ((n + n' + (q + h) : ℕ) * r) + .ofReal (1 / r) *
      (∑ x, ind (· ∈ B) x * wt g₁ (P.setup ω) P.start x + ∑ x, ind (· ∈ B') x * P.later g₁ g₂ g₃ ω σ x)) := by
  -- aggregator and verifier, on one branch of set-up
  have one (st u) : frm g₃ φ (P.rest g₂ σ st) u ≤ frm g₃' φ (P.rest g₂' σ st) u + (.ofReal ((n' + (q + h) : ℕ) * r) * M u +
      .ofReal (1 / r) * ∑ x, ind (· ∈ B') x * (wt g₂ (P.agg (P.shown st) σ) P.start' x * M u +
        ∑' a, P.outs g₂ σ st a * wt g₃ (P.ver st a) u x)) := by
    obtain ⟨_, _, l, f⟩ := c.agg (P.shown st) σ
    let α : List Bool → ℝ≥0∞ := fun a => avg (law g₃' (P.ver st a) u) fun b => φ ⟨a, P.named st a, b⟩
    have hα (a) : frm g₃' (fun b => φ ⟨a, P.named st a, b⟩) (P.ver st a) u = α a * M u := (frm_eq _ _ (c.ver st a) u).symm
    have mean (g) : ∑' a, P.outs g σ st a * (α a * M u) = frm g α (P.agg (P.shown st) σ) P.start' * M u := by
      rw [← frm_eq _ _ f, c.u', mul_one, avg, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a => (mul_assoc ..).symm
    have s3 := wsum_le (w := P.outs g₂ σ st) fun a _ => ends_change e₃ (later_leaf fun b => hφ ⟨a, P.named st a, b⟩) (c.ver st a)
      (n := q + h) (c.dq.trans le_self_add) u h0 h1
    have s2 := mul_le_mul_left (ends_change e₂ (later_leaf (φ := α) fun a => avg_le_one _ fun b => hφ _) f
      (le_self_add.trans l) P.start' h0 h1) (M u)
    simp only [← frm_ends, hα, wsum_add, psum_const, wsum_mul, wsum_fin, mean] at s3
    simp only [← frm_ends, c.u', mul_one] at s2
    rw [rest_eq, rest_eq]
    simp only [hα, mean]
    refine s3.trans ((add_le_add_left s2 _).trans (le_of_eq ?_))
    rw [Nat.cast_add n', add_mul (n' : ℝ), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  obtain ⟨_, _, l, f⟩ := c.setup ω
  have s1 := ends_change e₁ (later_frm g₃' (fun _ => hφ) (fits_rest c g₂' σ)) f (le_self_add.trans l) P.start h0 h1
  have s0 := ends_mono g₁ (P.setup ω) P.start one
  simp only [ends_add, ends_mul, ends_sum, ends_M g₁ _ f, c.u, mul_one] at s0 s1
  refine s0.trans ((add_le_add_left s1 _).trans (le_of_eq ?_))
  rw [add_assoc n, Nat.cast_add n, add_mul (n : ℝ), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [value, later, ends_add]
  ring

omit c
variable (P) in
/-- The weight of set-up at a point, as a real number. -/
def w₁ (g : (x : X) → V x) (ω : Ω) (x : X) : ℝ := (wt g (P.setup ω) P.start x).toReal
variable (P) in
/-- The weight of aggregator and verifier at a point, as a real number. -/
def w₂ (g₁ g₂ g₃ : (x : X) → V x) (ω : Ω) (σ : I) (x : X) : ℝ := (P.later g₁ g₂ g₃ ω σ x).toReal
theorem real_total {f : X → ℝ≥0∞} {k : ℕ} (hf : ∑ x, f x ≤ k) : (∀ x, f x ≠ ⊤) ∧ ∑ x, (f x).toReal ≤ k := by
  have fin (x) : f x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top k)
    ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x)).trans hf)
  refine ⟨fin, ?_⟩
  rw [← ENNReal.toReal_sum fun x _ => fin x]
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) (by rwa [ENNReal.ofReal_natCast])
theorem on_eq {f : X → ℝ≥0∞} (fin : ∀ x, f x ≠ ⊤) (B : Set X) :
    ∑ x, ind (· ∈ B) x * f x = .ofReal (∑ x, if x ∈ B then (f x).toReal else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by split_ifs <;> positivity]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [ind, hx, fin x]
include c
theorem w₁_total (g ω) : ∑ x, P.w₁ g ω x ≤ n := (real_total (first_total c g ω)).2
theorem w₂_total (g₁ g₂ g₃ ω σ) : ∑ x, P.w₂ g₁ g₂ g₃ ω σ x ≤ (n' + (q + h) : ℕ) := (real_total (later_total c g₁ g₂ g₃ ω σ)).2
theorem chance_change {g₁ g₂ g₃ g₁' g₂' g₃' : (x : X) → V x} {B B' : Set X} (e₁ : ∀ x, x ∉ B → g₁' x = g₁ x)
    (e₂ : ∀ x, x ∉ B' → g₂' x = g₂ x) (e₃ : ∀ x, x ∉ B' → g₃' x = g₃ x) (ω σ E) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    P.chance g₁ g₂ g₃ ω σ E ≤ P.chance g₁' g₂' g₃' ω σ E + ((n + n' + (q + h) : ℕ) * r + 1 / r *
      (within (· ∈ B) (P.w₁ g₁ ω) + within (· ∈ B') (P.w₂ g₁ g₂ g₃ ω σ))) := by
  have key := value_change c e₁ e₂ e₃ ω σ (ind_le E) h0 h1
  have p1 : 0 ≤ ∑ x, if x ∈ B then (wt g₁ (P.setup ω) P.start x).toReal else 0 :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have p2 : 0 ≤ ∑ x, if x ∈ B' then (P.later g₁ g₂ g₃ ω σ x).toReal else 0 :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  rw [on_eq (real_total (first_total c g₁ ω)).1, on_eq (real_total (later_total c g₁ g₂ g₃ ω σ)).1,
    ← ENNReal.ofReal_toReal (value_ne_top c g₁' g₂' g₃' ω σ E), ← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at key
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by unfold within w₁ w₂; positivity)) key

/-! ## Markov's inequality, and the points that have weight -/
omit c
variable (P) in
/-- The points at which the verifier's run on the string `a` has weight. -/
def heavy (d : ℕ) (g : (x : X) → V x) (st : P.St) (u : P.S.Basis → ℂ) (a : List Bool) : Finset X :=
  {x | M u ≤ 16 * d * hits g {x} (P.ver st a) u + 4 * lost g {x} (P.ver st a) u}
variable (P) in
/-- The chance of an event of the branch of set-up. -/
def branch (g : (x : X) → V x) (ω : Ω) (E : P.St → (P.S.Basis → ℂ) → Prop) : ℝ≥0∞ :=
  ends g (fun st u => ind (E st) u * M u) (P.setup ω) P.start
include c
theorem card_heavy (g st) {u} (hu : M u ≠ 0) (a) : (P.heavy d g st u a).card ≤ 16 * d * q + 4 * h := by
  have t := points_total g (c.ver st a) u
  have key : ((P.heavy d g st u a).card : ℝ≥0∞) * M u ≤ (16 * d * q + 4 * h : ℕ) * M u :=
    calc _ = ∑ _x ∈ P.heavy d g st u a, M u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ P.heavy d g st u a, (16 * d * hits g {x} (P.ver st a) u + 4 * lost g {x} (P.ver st a) u) :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
      _ ≤ ∑ x, (16 * d * hits g {x} (P.ver st a) u + 4 * lost g {x} (P.ver st a) u) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine (add_le_add (mul_le_mul_right t.1 _) (mul_le_mul_right t.2 _)).trans (le_of_eq ?_)
          push_cast; ring
  exact_mod_cast (ENNReal.mul_le_mul_iff_left hu (M_ne_top u)).1 key
omit [Fintype X] in
theorem branch_le (g ω E) : P.branch g ω E ≤ 1 := setup_le c _ _ fun _ _ => mul_le_mul_left (ind_le _ _) _
omit [Fintype X] in
/-- The mean over coins that set-up does not read. -/
theorem Ex_branch {U : Type} [Fintype U] [Nonempty U] (g ω) (E : U → P.St → (P.S.Basis → ℂ) → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ st u, M u ≠ 0 → (Pr fun y => E y st u) ≤ b) : (Ex fun y => (P.branch g ω (E y)).toReal) ≤ b := by
  have card : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [Ex, div_le_iff₀ card, ← ENNReal.toReal_sum fun y _ => ne_top_of_le_ne_top ENNReal.one_ne_top (branch_le c g ω _)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simp only [branch, ← ends_sum]
  refine setup_le c _ _ fun st u => ?_
  rw [← Finset.sum_mul]
  by_cases hu : M u = 0
  · simp [hu]
  refine mul_le_mul_left ?_ _
  have := ENNReal.ofReal_le_ofReal ((div_le_iff₀ card).1 (hE st u hu))
  refine le_trans (le_of_eq ?_) this
  simp only [ind, Finset.sum_boole, ENNReal.ofReal_natCast]

/-- **Markov's inequality.** An accepted run within the limits `Lim` has a bad named signer, or is accepted after a change of
the oracle at the point of a named signer, or has weight at the points of all named signers. -/
theorem markov (g ω σ) (g' : Fin N → (x : X) → V x) (pt : Fin N → X) (e : ∀ j y, y ≠ pt j → g' j y = g y)
    (Lim : List Bool → Finset (Fin N) → Prop) (Bad : Fin N → Prop) :
    4 * P.chance g g g ω σ (fun o => o.accepted = true ∧ Lim o.a o.named) ≤
      3 + (P.branch g ω fun st u => ∃ a, Lim a (P.named st a) ∧ ∀ j ∈ P.named st a, ¬ Bad j ∧ pt j ∈ P.heavy d g st u a).toReal +
      ∑ j, if Bad j then 1 else 4 * P.chance g g (g' j) ω σ fun o => o.accepted = true ∧ j ∈ o.named ∧ Lim o.a o.named := by
  obtain ⟨_, _, -, f⟩ := c.setup ω
  let E₀ : Outcome N → Prop := fun o => o.accepted = true ∧ Lim o.a o.named
  let E : Fin N → Outcome N → Prop := fun j o => o.accepted = true ∧ j ∈ o.named ∧ Lim o.a o.named
  let Fd : P.St → (P.S.Basis → ℂ) → Prop := fun st u =>
    ∃ a, Lim a (P.named st a) ∧ ∀ j ∈ P.named st a, ¬ Bad j ∧ pt j ∈ P.heavy d g st u a
  let k : Fin N → ℝ≥0∞ := fun j => if Bad j then 0 else 4
  let k' : Fin N → ℝ≥0∞ := fun j => if Bad j then 1 else 0
  have one (st u a) : 4 * frm g (fun b => ind E₀ ⟨a, P.named st a, b⟩) (P.ver st a) u ≤ 3 * M u + (ind (Fd st) u * M u +
      ∑ j, (k' j * M u + k j * frm (g' j) (fun b => ind (E j) ⟨a, P.named st a, b⟩) (P.ver st a) u)) := by
    by_cases h3 : 4 * frm g (fun b => ind E₀ ⟨a, P.named st a, b⟩) (P.ver st a) u ≤ 3 * M u
    · exact h3.trans le_self_add
    have hL : Lim a (P.named st a) := by
      by_contra hL
      refine h3 ((mul_le_mul_right (show _ ≤ 0 * M u from ?_) 4).trans (by simp))
      rw [frm_ends]; exact ends_le _ _ (c.ver st a) fun b u => by simp [ind, E₀, hL]
    refine (mul_le_mul_right (frm_le g (fun b => ind_le _ _) (c.ver st a) u) 4).trans ?_
    rw [show (4 : ℝ≥0∞) * M u = 3 * M u + M u by ring]
    refine add_le_add_right ?_ _
    by_cases hF : Fd st u
    · rw [ind, if_pos hF, one_mul]; exact le_self_add
    obtain ⟨j, hj, hb⟩ : ∃ j ∈ P.named st a, ¬ (¬ Bad j ∧ pt j ∈ P.heavy d g st u a) := by
      by_contra hn
      exact hF ⟨a, hL, fun j hj => by_contra fun e => hn ⟨j, hj, e⟩⟩
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)))
    by_cases hB : Bad j
    · simp [k', hB]
    simp only [k, k', if_neg hB, zero_mul, zero_add]
    by_contra h1
    have same : (fun b => ind (E j) ⟨a, P.named st a, b⟩) = fun b => ind E₀ ⟨a, P.named st a, b⟩ := by
      funext b; simp [ind, E, E₀, hj]
    rw [same] at h1
    exact hb ⟨hB, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      heavy_of_gap (e j) (fun b => ind_le _ _) (c.ver st a) u (not_le.1 h3).le (not_le.1 h1).le⟩⟩
  have all := ends_mono g (P.setup ω) P.start fun st u => wsum_le (w := P.outs g σ st) fun a _ => one st u a
  simp only [wsum_add, wsum_mul, wsum_fin, psum_const, ← rest_eq, ends_add, ends_mul, ends_sum, ends_M g _ f, c.u, mul_one] at all
  have fin (j) : k' j + k j * P.value g g (g' j) ω σ (ind (E j)) =
      .ofReal (if Bad j then 1 else 4 * P.chance g g (g' j) ω σ (E j)) := by
    by_cases hB : Bad j
    · simp [k, k', hB]
    · simp only [k, k', if_neg hB, zero_add, chance]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (value_ne_top c _ _ _ _ _ _), ENNReal.ofReal_ofNat]
  have nn (j) : 0 ≤ if Bad j then 1 else 4 * P.chance g g (g' j) ω σ (E j) := by
    split_ifs
    exacts [zero_le_one, mul_nonneg (by norm_num) ENNReal.toReal_nonneg]
  have all' : 4 * P.value g g g ω σ (ind E₀) ≤ 3 + (P.branch g ω Fd + ∑ j, (k' j + k j * P.value g g (g' j) ω σ (ind (E j)))) := all
  simp only [fin] at all'
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => nn j,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (branch_le c g ω Fd)),
    ← ENNReal.ofReal_toReal (value_ne_top c g g g ω σ E₀), ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ => nn j),
    ← ENNReal.ofReal_add (by norm_num) (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ => nn j)), ← add_assoc] at all'
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun j _ => nn j))).1 all'
end Parties
end LowerBounds.Aggregate.Quantum
