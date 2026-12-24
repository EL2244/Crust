import MoulinHelped.Adaptive.Proof.PatchSource
import MoulinHelped.Adaptive.Proof.PatchStagesPads
/-! # The rounding after the patch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch.Stage
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

theorem mask_view (S : SessionView G) (d : Transcript G) (P : Plan) (t : Task G) (T : Table G) (e : Party G → Fin 64 → Pair) (i : Party G) :
    P.nonceMask t i (holds D S d T e i) = P.nonceMask t i (@SessionView.holds (Bad.of D) G S T i) := by
  unfold Plan.nonceMask
  split_ifs <;> rfl
theorem weights_zero (H : Due D j X) : ∑ i ∈ X.d.task.rounders \ D,
    weightIn X.d.task.rounders i * (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) = 0 := by
  have a := @rounder_weights (Bad.of D) G _ H.okD H.ok H.plan.2
  have b := @rounder_weights (Bad.of (insert j D)) G _ H.okE H.ok H.plan.2
  rw [corrupt_of] at a b
  have c : ∑ i ∈ X.d.task.rounders \ D, weightIn X.d.task.rounders i * zeroOn (insert j D) X.d.task.committee i = 1 := by
    rw [← b]
    refine (sum_subset (sdiff_subset_sdiff subset_rfl (subset_insert _ _)) fun i hi hn => ?_).symm
    have m := mem_sdiff.1 hi
    have z := @Z_corrupt (Bad.of (insert j D)) G H.okE X.d.task.committee i (by
      rw [corrupt_of]
      exact mem_inter.2 ⟨H.ok.1 (@rounders_old (Bad.of D) G _ _ m.1), by_contra fun x => hn (mem_sdiff.2 ⟨m.1, x⟩)⟩)
    exact (congrArg _ z).trans (mul_zero _)
  simp only [mul_sub, sum_sub_distrib, c]
  exact sub_eq_zero.2 a
theorem origin_mem (H : Due D j X) (n : ℕ) {i : Party G} (hi : i ∈ X.d.task.rounders \ D) : origin D j X.d n i ∈ X.d.task.rounders \ D := by
  unfold origin; split_ifs
  exacts [(source_mem H i).2 hi, hi]
theorem sum_origin (H : Due D j X) (n : ℕ) {M : Type} [AddCommMonoid M] (v : Party G → M) :
    ∑ i ∈ X.d.task.rounders \ D, v (origin D j X.d n i) = ∑ i ∈ X.d.task.rounders \ D, v i := by
  unfold origin; split_ifs
  exacts [sum_source H v, rfl]
theorem dither_turned (H : Due D j X) (T T' : Table G) (e : Party G → Fin 64 → Pair) {i : Party G} (hi : i ∈ X.d.task.rounders \ D) (n : ℕ) :
    (holds D X.crew X.d T' (turned D j X.d e) i).dither (n / 2816) = (holds D X.crew X.d T e (origin D j X.d n i)).dither (n / 2816) := by
  have a := (mem_sdiff.1 hi).1; have b := (mem_sdiff.1 (origin_mem H n hi)).1
  simp only [holds, a, b, true_and]
  split_ifs
  · unfold nth turned origin
    split_ifs <;> simp_all
  · rfl
theorem rounded_congr (t : Task G) {x x' : ℕ → Moulin.Fp} (hx : ∀ k < 2816, x k = x' k) (e : Pair) : rounded t x e = rounded t x' e := by
  have : both x = both x' := Prod.ext (funext fun k => hx _ (by omega)) (funext fun k => hx _ (by omega))
  rw [rounded, rounded, this]

/-- Two moves of the rounding pads: the first hands the additive shares on, and the second keeps the messages. -/
theorem round_core (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) (T : Table G) (e : Party G → Fin 64 → Pair)
    (B : Base D j h δ X) {T' : Table G} (r : SameAt .rounding (fifth D j X.crew X.d X.κ h δ T e) T')
    (r₃ : SameAt .rounding T (third D j X.crew X.d X.κ h δ T e))
    (p : ∀ U ∈ ({third D j X.crew X.d X.κ h δ T e, fourth D j X.crew X.d X.κ h δ T e, T'} : Set (Table G)), ∀ b,
      SameAt (.point b) (mid D j X.crew X.d X.κ h δ T) U ∧ SameAt (.deal b) (mid D j X.crew X.d X.κ h δ T) U) :
    let t := X.d.task
    ∀ i ∈ t.rounders \ D, (∀ n < 2816 * t.candidates, t.plan.additiveShare t i (holds D X.crew X.d T' (turned D j X.d e) i) n =
        t.plan.additiveShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n) ∧
      t.plan.roundingMessage t i (holds D X.crew X.d T' (turned D j X.d e) i) = t.plan.roundingMessage t i (holds D X.crew X.d T e i) := by
  letI := Bad.of D
  intro t
  have hc : G.corrupt = D := corrupt_of D
  obtain ⟨μ, hμ⟩ := B.mask
  have hR : h ∈ t.rounders \ G.corrupt := hc ▸ (H.lead_mem hh).2.1
  have kR : X.crew.Keyed t.rounders t.rounders := H.keyed.mono rounders_old rounders_old
  have cap : 2816 * t.candidates ≤ 2 ^ 21 := by have : t.candidates ≤ 64 := cands_le H.ok; omega
  set T₃ := third D j X.crew X.d X.κ h δ T e with e₃
  set T₄ := fourth D j X.crew X.d X.κ h δ T e with e₄
  let w (i : Party G) := weightIn t.rounders i * (zeroOn D t.committee i - zeroOn (insert j D) t.committee i)
  let pad (U : Table G) (i : Party G) := padOver i t.rounders (X.crew.holds U i).streams .rounding
  have wm (U : Table G) (hU : U ∈ ({T₃, T₄, T'} : Set (Table G))) (e') (i) (hi : i ∈ t.rounders \ D) :
      t.plan.weightedMask t i (holds D X.crew X.d U e' i) = t.plan.weightedMask t i (holds D X.crew X.d T e i) + w i • μ := by
    have := hμ T e i hi
    rw [mask_view] at this
    rw [Plan.weightedMask, Plan.weightedMask, mask_view, mask_congr (p U hU), this, smul_add, smul_smul]
  have sh (U e' i n) : t.plan.additiveShare t i (holds D X.crew X.d U e' i) n =
      (t.plan.weightedMask t i (holds D X.crew X.d U e' i) n).1 + (pad U i n).1 := rfl
  have w0 : ∑ i ∈ t.rounders \ D, w i = 0 := weights_zero H
  let v₄ (i : Party G) : Vals := cut (2816 * t.candidates, 0) (ofP fun n =>
    t.plan.additiveShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n - t.plan.additiveShare t i (holds D X.crew X.d T₃ e i) n)
  have p₃ (i) : pad T₃ i = pad T i := r₃.pad _ _ _
  have s₃ (i) (hi : i ∈ t.rounders \ D) (n) : t.plan.additiveShare t i (holds D X.crew X.d T₃ e i) n =
      t.plan.additiveShare t i (holds D X.crew X.d T e i) n + (w i).1 * (μ n).1 := by
    rw [sh, sh, wm T₃ (by simp) e i hi, p₃]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul]; ring
  have z₄ : ∑ i ∈ t.rounders \ G.corrupt, v₄ i = 0 := by
    rw [hc]; funext n
    refine Prod.ext ?_ ?_
    · simp only [v₄, Finset.sum_apply, Prod.fst_sum, cut, ofP, Pi.zero_apply, Prod.fst_zero]
      split_ifs
      · rw [sum_sub_distrib, sum_origin H n fun i => t.plan.additiveShare t i (holds D X.crew X.d T e i) n, sum_congr rfl fun i hi => s₃ i hi n,
          sum_add_distrib, ← sum_mul, ← Prod.fst_sum, w0]
        simp [t]
      · simp
    · simp [v₄, Finset.sum_apply, Prod.snd_sum, cut]
  have p₄ (i) (hi : i ∈ t.rounders \ D) : pad T₄ i = pad T i + v₄ i := by
    have := pad_even hR kR T₃ z₄ (u := .rounding) (hc ▸ hi)
    rw [cut_cut, min_eq_right cap, Nat.min_zero] at this
    rw [← p₃]; exact this
  have s₄ (e') (i) (hi : i ∈ t.rounders \ D) (n) (hn : n < 2816 * t.candidates) : t.plan.additiveShare t i (holds D X.crew X.d T₄ e' i) n =
      t.plan.additiveShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n := by
    rw [sh, wm T₄ (by simp) e' i hi, p₄ i hi]
    simp only [v₄, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul, cut, ofP, if_pos hn, s₃ i hi, sh T e i]; ring
  have rs (U : Table G) (i) (hi : i ∈ t.rounders \ D) (hU : ∀ n < 2816 * t.candidates,
      t.plan.additiveShare t i (holds D X.crew X.d U (turned D j X.d e) i) n =
        t.plan.additiveShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n) (n) (hn : n < 2816 * t.candidates) :
      t.plan.roundedShare t i (holds D X.crew X.d U (turned D j X.d e) i) (n / 2816) =
        t.plan.roundedShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) (n / 2816) := by
    rw [Plan.roundedShare, Plan.roundedShare, dither_turned H T U e hi n]
    refine rounded_congr t (fun k hk => ?_) _
    have o : origin D j X.d (2816 * (n / 2816) + k) i = origin D j X.d n i := by
      unfold origin; rw [show (2816 * (n / 2816) + k) / 2816 = n / 2816 by omega]
    rw [after, after, hU _ (by omega), o]
  let F (i : Party G) (n : ℕ) : Fq := (flat (t.plan.roundedShare t i (holds D X.crew X.d T e i) (n / 2816)) (n % 2816) : ℤ)
  have msg (U e' i) (hi : i ∈ t.rounders \ D) (n) : t.plan.roundingMessage t i (holds D X.crew X.d U e' i) n =
      (0, if n < 2816 * t.candidates then ((flat (t.plan.roundedShare t i (holds D X.crew X.d U e' i) (n / 2816)) (n % 2816) : ℤ) : Fq) -
        (t.plan.weightedMask t i (holds D X.crew X.d U e' i) n).2 + (pad U i n).2 else 0) := by
    simp only [Plan.roundingMessage, if_pos (mem_sdiff.1 hi).1, cut, Nat.not_lt_zero, if_false]
    rfl
  let v₅ (i : Party G) : Vals := t.plan.roundingMessage t i (holds D X.crew X.d T e i) -
    t.plan.roundingMessage t i (holds D X.crew X.d T₄ (turned D j X.d e) i)
  have v₅at (i) (hi : i ∈ t.rounders \ D) (n) : v₅ i n =
      (0, if n < 2816 * t.candidates then F i n - F (origin D j X.d n i) n + (w i).2 * (μ n).2 else 0) := by
    simp only [v₅, Pi.sub_apply, msg _ _ i hi, Prod.mk_sub_mk, sub_zero]
    split_ifs with hn
    · rw [rs T₄ i hi (s₄ _ i hi) n hn, wm T₄ (by simp) _ i hi, p₄ i hi]
      simp only [F, v₄, cut, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul, Nat.not_lt_zero, if_false]
      congr 1; ring
    · simp
  have z₅ : ∑ i ∈ t.rounders \ G.corrupt, v₅ i = 0 := by
    rw [hc]; funext n
    rw [Finset.sum_apply, sum_congr rfl fun i hi => v₅at i hi n]
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_sum, Pi.zero_apply, Prod.snd_zero]
    split_ifs
    · rw [sum_add_distrib, sum_sub_distrib, sum_origin H n fun i => F i n, ← sum_mul, ← Prod.snd_sum, w0]
      simp [t]
    · simp
  intro i hi
  have p₅ (n) : pad T' i n = pad T₄ i n + v₅ i n := by
    have a : pad T' i = pad (T₄ + movePads t.rounders .rounding h v₅) i := r.pad _ _ _
    have := pad_even hR kR T₄ z₅ (u := .rounding) (hc ▸ hi)
    rw [a, show pad (T₄ + movePads t.rounders .rounding h v₅) i = _ from this, Pi.add_apply]
    congr 1
    simp only [cut, v₅at i hi]
    split_ifs <;> first | rfl | omega
  have share (n) (hn : n < 2816 * t.candidates) : t.plan.additiveShare t i (holds D X.crew X.d T' (turned D j X.d e) i) n =
      t.plan.additiveShare t (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n := by
    rw [← s₄ e i hi n hn, sh, sh, wm T' (by simp) _ i hi, wm T₄ (by simp) _ i hi, p₅, v₅at i hi]
    simp
  refine ⟨share, funext fun n => ?_⟩
  rw [msg _ _ i hi, msg _ _ i hi]
  split_ifs with hn
  · rw [rs T' i hi share n hn, wm T' (by simp) _ i hi, p₅, v₅at i hi, p₄ i hi, if_pos hn]
    simp only [F, v₄, cut, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul, Nat.not_lt_zero, if_false, Prod.mk.injEq, true_and]
    ring
  · rfl
end MoulinHelped.Adaptive.Patch.Stage
