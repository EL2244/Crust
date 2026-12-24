import AdaptiveMessages
import Mathlib.Data.ZMod.Basic

/-! The rounding of Rand, and orbits of challenges. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.RoundingEmbedding
open ListRejectionSig.ListSignerMasking

open Classical in
/-- indicator of a proposition -/
noncomputable def one (p : Prop) : ℝ := if p then 1 else 0
theorem one_nonneg (p : Prop) : 0 ≤ one p := by unfold one; split_ifs <;> norm_num
theorem one_le (p : Prop) : one p ≤ 1 := by unfold one; split_ifs <;> norm_num
theorem one_pos {p : Prop} (h : p) : one p = 1 := by simp [one, h]
theorem one_neg {p : Prop} (h : ¬p) : one p = 0 := by simp [one, h]
theorem one_mono {p q : Prop} (h : p → q) : one p ≤ one q := by
  by_cases hp : p
  · rw [one_pos hp, one_pos (h hp)]
  · rw [one_neg hp]; exact one_nonneg _

section Embed
variable {K Y Tau R2 I : Type*} [Fintype K] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Tau] [Nonempty Tau] [Fintype R2] [Nonempty R2] [Fintype I] [Nonempty I]

/-- emb tau = Dl*tau, low r = r2 mod q -/
structure Round (Y Tau R2 : Type*) [AddCommGroup Y] where
  emb : Tau → Y
  low : R2 → Y

variable (D : Round Y Tau R2)

/-- t + A r1 - e has at most one decomposition Dl*tau - r2 -/
def Round.Inj : Prop := Injective fun p : Tau × R2 => D.emb p.1 - D.low p.2

/-- the relation e + Dl tau = t + A r1 + r2, with v = A r1 -/
def Round.Rel (v e t : Y) (p : Tau × R2) : Prop := e + D.emb p.1 = t + v + D.low p.2

theorem Round.Rel.unique {D : Round Y Tau R2} {v e t : Y} {p p' : Tau × R2} (h : D.Rel v e t p)
    (h' : D.Rel v e t p') (hD : D.Inj) : p = p' := by
  apply hD
  have a : ∀ p, D.Rel v e t p → D.emb p.1 - D.low p.2 = t + v - e := fun p h => by
    have h : e + D.emb p.1 = t + v + D.low p.2 := h
    rw [eq_sub_of_add_eq' h]; abel
  exact (a p h).trans (a p' h').symm

/-- pass rate of the rounding step -/
noncomputable def pass (Y Tau R2 : Type*) [Fintype Y] [Fintype Tau] [Fintype R2] : ℝ :=
  Fintype.card (Tau × R2) / Fintype.card Y

theorem Round.pass_le (hD : D.Inj) : pass Y Tau R2 ≤ 1 := by
  unfold pass
  rw [div_le_one (by positivity)]
  exact_mod_cast Fintype.card_le_of_injective _ hD

theorem pass_pos : 0 < pass Y Tau R2 := by unfold pass; positivity

/-- For a fixed key t and v = A r1, and a uniform offset e, the pair (tau, r2) that meets the relation is uniform,
with total weight pass. It determines e. -/
theorem Round.offset_law (v t : Y) (φ : Y → Tau × R2 → ℝ) :
    ∑ e, unif Y e * ∑ p, one (D.Rel v e t p) * φ e p
      = pass Y Tau R2 * ∑ p, unif (Tau × R2) p * φ (t + v + D.low p.2 - D.emb p.1) p := by
  have hP : (Fintype.card (Tau × R2) : ℝ) ≠ 0 := by positivity
  have key : ∑ e, ∑ p, one (D.Rel v e t p) * φ e p = ∑ p, φ (t + v + D.low p.2 - D.emb p.1) p := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (t + v + D.low p.2 - D.emb p.1)]
    · rw [one_pos, one_mul]; unfold Round.Rel; abel
    · intro e _ he
      rw [one_neg, zero_mul]
      intro h; apply he; unfold Round.Rel at h; rw [← h]; abel
    · simp
  simp only [unif, ← mul_sum, key, pass]
  field_simp
end Embed

/-! ### the rounding of Rand over Z_q -/
section Concrete
variable {n : Type*} [Fintype n] [DecidableEq n] (q Dl Jr : ℕ) [NeZero q]

theorem val_digits {q Dl Jr : ℕ} (h : Dl * Jr ≤ q) (a : Fin Jr) (b : Fin Dl) :
    ((Dl : ZMod q) * (a : ℕ) + (b : ℕ)).val = Dl * a + b := by
  have : Dl * a + b < q := by
    have := Nat.mul_le_mul_left Dl (Nat.succ_le_of_lt a.2)
    have := b.2
    simp only [Nat.mul_succ] at *; omega
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_cast_of_lt this]

/-- tau in [0,Jr)^n; r2 = Dl/2 - b with b in [0,Dl)^n, i.e. r2 in (-Dl/2, Dl/2] for even Dl -/
def zRound : Round (n → ZMod q) (n → Fin Jr) (n → Fin Dl) where
  emb τ i := (Dl : ZMod q) * (τ i : ℕ)
  low b i := ((Dl / 2 : ℕ) : ZMod q) - (b i : ℕ)

theorem zRound_inj (h : Dl * Jr ≤ q) : (zRound (n := n) q Dl Jr).Inj := fun p p' e => by
    have a : ∀ i, (p.1 i : ℕ) = p'.1 i ∧ (p.2 i : ℕ) = p'.2 i := fun i => by
      have e1 := congrFun e i
      simp only [zRound, Pi.sub_apply] at e1
      have e2 : (Dl : ZMod q) * (p.1 i : ℕ) + (p.2 i : ℕ) = (Dl : ZMod q) * (p'.1 i : ℕ) + (p'.2 i : ℕ) := by
        linear_combination e1
      have e3 := congrArg ZMod.val e2
      rw [val_digits h, val_digits h] at e3
      have hD : 0 < Dl := (p.2 i).pos
      have e4 := congrArg (· / Dl) e3
      simp only [Nat.mul_add_div hD, Nat.div_eq_of_lt (p.2 i).2, Nat.div_eq_of_lt (p'.2 i).2, add_zero] at e4
      exact ⟨e4, by rw [e4] at e3; omega⟩
    exact Prod.ext (funext fun i => Fin.ext (a i).1) (funext fun i => Fin.ext (a i).2)

/-- Rand's x = t + A r1 - e + Dl/2 mod q -/
def randX (v e t : n → ZMod q) (i : n) : ℕ := (t i + v i - e i + ((Dl / 2 : ℕ) : ZMod q)).val

/-- the relation holds exactly for Rand's output tau = x div Dl, r2 = Dl/2 - x mod Dl -/
theorem zRound_rel (h : Dl * Jr ≤ q) (v e t : n → ZMod q) (p : (n → Fin Jr) × (n → Fin Dl)) :
    (zRound q Dl Jr).Rel v e t p ↔
      ∀ i, (p.1 i : ℕ) = randX q Dl v e t i / Dl ∧ (p.2 i : ℕ) = randX q Dl v e t i % Dl := by
  unfold Round.Rel zRound randX
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [Pi.add_apply]
  have hD : 0 < Dl := (p.2 i).pos
  constructor
  · intro e1
    have e2 : t i + v i - e i + ((Dl / 2 : ℕ) : ZMod q) = (Dl : ZMod q) * (p.1 i : ℕ) + (p.2 i : ℕ) := by
      linear_combination -e1
    rw [e2, val_digits h, Nat.mul_add_div hD, Nat.div_eq_of_lt (p.2 i).2, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (p.2 i).2]
    simp
  · rintro ⟨a, b⟩
    have e2 : (Dl : ZMod q) * (p.1 i : ℕ) + (p.2 i : ℕ) = t i + v i - e i + ((Dl / 2 : ℕ) : ZMod q) := by
      rw [a, b, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
    linear_combination e2

/-- no retry = no coordinate of x div Dl equals Jr (q = Dl*Jr + 5, Dl ≥ 5 is an instance) -/
theorem zRound_pass (h : Dl * Jr ≤ q) (h' : q ≤ Dl * (Jr + 1)) (v e t : n → ZMod q) :
    (∃ p, (zRound q Dl Jr).Rel v e t p) ↔ ∀ i, randX q Dl v e t i / Dl ≠ Jr := by
  have hD : 0 < Dl := by
    rcases Nat.eq_zero_or_pos Dl with z | z
    · subst z; exact absurd (by simpa using h') (NeZero.ne q)
    · exact z
  simp only [zRound_rel q Dl Jr h]
  constructor
  · rintro ⟨p, hp⟩ i; rw [← (hp i).1]; exact (p.1 i).2.ne
  · intro hx
    have : ∀ i, randX q Dl v e t i / Dl < Jr := fun i => by
      have : randX q Dl v e t i / Dl < Jr + 1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt _) h')
      have := hx i; omega
    exact ⟨(fun i => ⟨_, this i⟩, fun i => ⟨_, Nat.mod_lt _ hD⟩), fun i => ⟨rfl, rfl⟩⟩

theorem zRound_rate : pass (n → ZMod q) (n → Fin Jr) (n → Fin Dl)
    = ((Dl * Jr : ℝ) / q) ^ Fintype.card n := by
  simp [pass, ZMod.card, div_pow, mul_pow, mul_comm]

/-- **One try of Rand** (Lemma 10(a)): over a uniform offset e, the rounding yields each (tau, r2) in range with
the same probability, and stays in range with probability (Dl Jr / q)^n. -/
theorem rand_law [NeZero Dl] [NeZero Jr] (h : Dl * Jr ≤ q) (v t : n → ZMod q)
    (φ : (n → ZMod q) → (n → Fin Jr) × (n → Fin Dl) → ℝ) :
    ∑ e, unif (n → ZMod q) e * ∑ p : (n → Fin Jr) × (n → Fin Dl),
        one (∀ i, (p.1 i : ℕ) = randX q Dl v e t i / Dl ∧ (p.2 i : ℕ) = randX q Dl v e t i % Dl) * φ e p
      = ((Dl * Jr : ℝ) / q) ^ Fintype.card n * ∑ p, unif ((n → Fin Jr) × (n → Fin Dl)) p *
          φ (t + v + (zRound q Dl Jr).low p.2 - (zRound q Dl Jr).emb p.1) p := by
  rw [← zRound_rate, ← Round.offset_law]
  simp only [zRound_rel q Dl Jr h]

/-- Without a range check tau < Jr uniqueness fails (example: q = 29 = 8*3 + 5):
(tau, b) = (3, 5) and (0, 0) give the same Dl*tau + b mod q, and different rk. So does a closed
range r2 in [-Dl/2, Dl/2] (b = 8). -/
theorem range_needed : ((8 * 3 + 5 : ℕ) : ZMod 29) = ((8 * 0 + 0 : ℕ) : ZMod 29) ∧
    ((8 * 3 : ℕ) : ZMod 29) ≠ ((8 * 0 : ℕ) : ZMod 29) ∧ 8 * 0 + 8 = 8 * 1 + 0 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [ZMod.natCast_eq_natCast_iff']
  · rw [Ne, ZMod.natCast_eq_natCast_iff']; norm_num
end Concrete

/-! ### rotation trick -/
section Rot
variable {X C G Z : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype G] [DecidableEq G] [Nonempty G] [Fintype Z]

/-- H(x) = sigma_{i(x)}^{-1} H'(x) -/
def rotH (σ : G → Equiv.Perm C) (i : X → G) (H' : X → C) : X → C := fun x => (σ (i x)).symm (H' x)

/-- (H, i) is uniform x uniform -/
theorem rot_law (σ : G → Equiv.Perm C) (F : (X → C) → (X → G) → ℝ) :
    ∑ H', unif (X → C) H' * ∑ i, unif (X → G) i * F (rotH σ i H') i
      = ∑ H, unif (X → C) H * ∑ i, unif (X → G) i * F H i := by
  simp only [unif, ← mul_sum]
  congr 2
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ =>
    Equiv.sum_comp (Equiv.piCongrRight fun x => (σ (i x)).symm) (fun H => F H i)

theorem hit_one (x : X) (g : G) : ∑ i, unif (X → G) i * ind (i x) g = 1 / Fintype.card G := by
  rw [resample x (fun i => ind (i x) g)]
  have : ∑ c, unif G c * ind c g = 1 / Fintype.card G := by simp [ind, unif]
  simp only [update_self, this, ← sum_mul, (unif_isLaw (Y := X → G)).sum, one_mul]

/-- out H (x,g,z) = probability that the forger, run with oracle H, wins with point x, rotation g,
rest z. It is an arbitrary function of the whole table H (so it covers quantum access). -/
theorem rot_exact (σ : G → Equiv.Perm C) (out : (X → C) → X × G × Z → ℝ) :
    ∑ H', unif (X → C) H' * ∑ i, unif (X → G) i * ∑ o, out (rotH σ i H') o * ind (i o.1) o.2.1
      = (∑ H, unif (X → C) H * ∑ o, out H o) / Fintype.card G := by
  rw [rot_law σ (fun H i => ∑ o, out H o * ind (i o.1) o.2.1), sum_div]
  refine sum_congr rfl fun H _ => ?_
  rw [mul_div_assoc, sum_div]; congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  simp only [mul_left_comm _ (out H o), ← mul_sum, hit_one]; ring

/-- **Rotation reduction.** V x c z is the oracle-free check. The forger wins if V x c z for c = sigma_g H(x);
the reduction wins the self-target problem if V x (H' x) z. Pr[forger] ≤ |G| Pr[reduction]. -/
theorem rot_reduction (σ : G → Equiv.Perm C) (A : (X → C) → X × G × Z → ℝ) (hA : ∀ H o, 0 ≤ A H o)
    (V : X → C → Z → Prop) :
    ∑ H, unif (X → C) H * ∑ o, A H o * one (V o.1 (σ o.2.1 (H o.1)) o.2.2)
      ≤ Fintype.card G * ∑ H', unif (X → C) H' * ∑ i, unif (X → G) i *
          ∑ o, A (rotH σ i H') o * one (V o.1 (H' o.1) o.2.2) := by
  have hG : (0 : ℝ) < Fintype.card G := by positivity
  rw [← div_le_iff₀' hG, ← rot_exact σ (fun H o => A H o * one (V o.1 (σ o.2.1 (H o.1)) o.2.2))]
  refine sum_le_sum fun H' _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun o _ => ?_) (unif_isLaw.nonneg _)) (unif_isLaw.nonneg _)
  unfold ind; split_ifs with h
  · simp [rotH, ← h]
  · rw [mul_zero]; exact mul_nonneg (hA _ _) (one_nonneg _)

/-- group-action form: H(x) = i(x)^{-1} . H'(x) -/
theorem rot_reduction_group [Group G] [MulAction G C] (A : (X → C) → X × G × Z → ℝ)
    (hA : ∀ H o, 0 ≤ A H o) (V : X → C → Z → Prop) :
    ∑ H, unif (X → C) H * ∑ o, A H o * one (V o.1 (o.2.1 • H o.1) o.2.2)
      ≤ Fintype.card G * ∑ H', unif (X → C) H' * ∑ i, unif (X → G) i *
          ∑ o, A (fun x => (i x)⁻¹ • H' x) o * one (V o.1 (H' o.1) o.2.2) :=
  rot_reduction (fun g => MulAction.toPerm g) A hA V

/-- a uniform h has some rotation in S with probability ≤ |G| |S| / |C| -/
theorem orbit_hit (σ : G → Equiv.Perm C) (S : Finset C) :
    ∑ h, unif C h * one (∃ g, σ g h ∈ S) ≤ Fintype.card G * (S.card / Fintype.card C) := by
  have a : ∀ g, ∑ h, one (σ g h ∈ S) = S.card := fun g => by
    rw [Equiv.sum_comp (σ g) (fun h => one (h ∈ S))]
    have : ∀ h, one (h ∈ S) = if h ∈ S then 1 else 0 := fun h => by unfold one; congr
    simp [this]
  calc _ ≤ ∑ h, unif C h * ∑ g, one (σ g h ∈ S) := by
        refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (unif_isLaw.nonneg _)
        by_cases e : ∃ g, σ g h ∈ S
        · obtain ⟨g, hg⟩ := e
          exact (one_le _).trans ((one_pos hg).ge.trans
            (single_le_sum (f := fun g => one (σ g h ∈ S)) (fun _ _ => one_nonneg _) (mem_univ g)))
        · rw [one_neg e]; exact sum_nonneg fun _ _ => one_nonneg _
    _ = _ := by
        simp only [unif, ← mul_sum]; rw [sum_comm]; simp [a]; ring
end Rot
end ListRejectionSig.RoundingEmbedding

#print axioms ListRejectionSig.RoundingEmbedding.Round.pass_le
#print axioms ListRejectionSig.RoundingEmbedding.zRound_rel
#print axioms ListRejectionSig.RoundingEmbedding.zRound_pass
#print axioms ListRejectionSig.RoundingEmbedding.zRound_rate
#print axioms ListRejectionSig.RoundingEmbedding.rand_law
#print axioms ListRejectionSig.RoundingEmbedding.range_needed
#print axioms ListRejectionSig.RoundingEmbedding.rot_law
#print axioms ListRejectionSig.RoundingEmbedding.rot_exact
#print axioms ListRejectionSig.RoundingEmbedding.rot_reduction
#print axioms ListRejectionSig.RoundingEmbedding.rot_reduction_group
#print axioms ListRejectionSig.RoundingEmbedding.orbit_hit
