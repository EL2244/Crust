import Nunatak.Statement.Strong
import Common.Tools.Mean
import Common.Tools.Law
/-! # A uniform vector is rarely the image of a short pair

For every matrix `A`, the vectors `A m - m'` with `m` on `[-171, 170]` and `m'` on `[-9, 8]` number at most
`342^1280 · 18^1536`, so a uniform vector is one of them with chance at most `count`. A forgery that is near an attempt
makes the attempt's `b` such a vector. So on a uniform sample, `nearTest` accepts with chance at most `count`, whatever
the forger does. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators ENNReal

section Leaves
variable {Q : Type} {R : Q → Type} {α β : Type}
/-- A bound on the results of every continuation bounds the results of a sequence. -/
theorem leaves_bind_all_near {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
/-- A bound on the results of a program and of its continuation on those results bounds the results of the sequence. -/
theorem leaves_bind_near {p : Prog Q R α} {f : α → Prog Q R β} {P' : α → Prop} {P : β → Prop} (hp : Leaves P' p)
    (h : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
end Leaves

/-- The vectors `A m - m'` for `m` on `[-171, 170]` and `m'` on `[-9, 8]`. -/
def shortImages (A : Mat) : Set (Vec 6 Fq) :=
  Set.range fun p : Vec 5 (Fin 342) × Vec 6 (Fin 18) =>
    A.app (modq fun i => (p.1 i : ℤ) - 171) - modq fun k => (p.2 k : ℤ) - 9

theorem encard_shortImages (A : Mat) : (shortImages A).encard ≤ (342 ^ 1280 * 18 ^ 1536 : ℕ) := by
  unfold shortImages
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  exact_mod_cast (by simp [Fintype.card_prod] : Fintype.card (Vec 5 (Fin 342) × Vec 6 (Fin 18)) ≤ 342 ^ 1280 * 18 ^ 1536)

theorem modq_centred {n : ℕ} (v : Vec n Fq) : modq (centred v) = v := funext fun i => ZMod.coe_valMinAbs (v i)

/-- If `m` is short and `A m - b` is short, then `b` is the image of a short pair. -/
theorem mem_shortImages {A : Mat} {b : Vec 6 Fq} {m : Vec 5 ℤ} (hm : ∀ i, -171 ≤ m i ∧ m i ≤ 170)
    (he : ∀ k, -9 ≤ centred (A.app (modq m) - b) k ∧ centred (A.app (modq m) - b) k ≤ 8) : b ∈ shortImages A := by
  have e1 : ∀ i, (((m i + 171).toNat : ℕ) : ℤ) - 171 = m i := fun i => by have := hm i; omega
  have e2 : ∀ k, (((centred (A.app (modq m) - b) k + 9).toNat : ℕ) : ℤ) - 9 = centred (A.app (modq m) - b) k :=
    fun k => by have := he k; omega
  refine ⟨(fun i => ⟨(m i + 171).toNat, by have := hm i; omega⟩,
    fun k => ⟨(centred (A.app (modq m) - b) k + 9).toNat, by have := he k; omega⟩), ?_⟩
  simp only [e1, e2, modq_centred, sub_sub_cancel]

/-- `near` holds only if `b` is the image of a short pair. -/
theorem near_leaves {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk : PK) (A : Mat) (J : Piece)
    (r : AttemptRec) (b : Vec 6 Fq) (f : Bytes × Sig) :
    Leaves (fun P : Prop => P → b ∈ shortImages A) (near hash pk A J r b f) := by
  unfold near
  refine leaves_bind_all_near fun mu => leaves_bind_all_near fun x => ?_
  obtain ⟨ct, c⟩ := x
  intro h
  exact mem_shortImages h.2.2.1 h.2.2.2

/-- `nearTest` accepts only if its sample is the image of a short pair. -/
theorem nearTest_leaves (W : World) (N : ℕ) (B : Forger W) (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    Leaves (fun P : Prop => P → b ∈ shortImages a.2) (nearTest W N B τ a b) := by
  unfold nearTest
  refine leaves_bind_all_near fun s => leaves_bind_all_near fun x => ?_
  obtain ⟨f, st⟩ := x
  dsimp only
  split
  · split
    · exact leaves_bind_near (near_leaves ..) fun P hP h => hP h.2
    · exact fun h => h.elim
  · exact fun h => h.elim

theorem card_vec6 : Fintype.card (Vec 6 Fq) = q ^ 1536 := by
  simp

/-- A distinguisher that accepts only samples in a set of at most `k` vectors, for each matrix, accepts a uniform
sample with chance at most `k / q^1536`. -/
theorem pr_unif_le (W : World) (D : W.Distinguisher (Vec 6 Fq)) (S : Mat → Set (Vec 6 Fq)) (k : ℕ)
    (hS : ∀ A, (S A).encard ≤ k) (hD : ∀ a b, Leaves (fun P : Prop => P → b ∈ S a.2) (D a b)) :
    W.Pr (do let a ← W.matrix; D a (← sample (unif _))) ≤ k / (q : ℝ) ^ 1536 := by
  have key : W.env.law (do let a ← W.matrix; D a (← sample (unif _))) True ≤ (k : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536 := by
    rw [Env.law_true]
    refine mean_le _ fun s _ => ?_
    rw [mean_lawWith_seq]
    refine mean_le _ fun x _ => ?_
    rw [mean_lawWith_sample_seq]
    calc mean (unif (Vec 6 Fq)) (fun b => mean (lawWith W.env.answer (D x.1 b) x.2) fun r => ind r.1)
        ≤ mean (unif (Vec 6 Fq)) (fun b => ind (b ∈ S x.1.2)) :=
          mean_mono _ fun b _ => mean_le _ fun r hr => ind_mono (lawWith_leaves (hD x.1 b) x.2 r hr)
      _ ≤ k / Fintype.card (Vec 6 Fq) := mean_unif_set _ k (hS _)
      _ = (k : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536 := by rw [card_vec6]; push_cast; rfl
  have hne : (k : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top k) (by positivity)
  unfold World.Pr Env.Pr
  calc (W.env.law _ True).toReal ≤ ((k : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536).toReal := ENNReal.toReal_mono hne key
    _ = k / (q : ℝ) ^ 1536 := by rw [ENNReal.toReal_div, ENNReal.toReal_pow]; simp

/-- **The count.** On a uniform sample, `nearTest` accepts with chance at most `count`. -/
theorem nearTest_unif (W : World) (N : ℕ) (B : Forger W) (τ : ℕ) :
    W.Pr (do let a ← W.matrix; nearTest W N B τ a (← sample (unif _))) ≤ count := by
  refine (pr_unif_le W _ shortImages (342 ^ 1280 * 18 ^ 1536) encard_shortImages (nearTest_leaves W N B τ)).trans_eq ?_
  unfold count; push_cast; rfl
end Nunatak
