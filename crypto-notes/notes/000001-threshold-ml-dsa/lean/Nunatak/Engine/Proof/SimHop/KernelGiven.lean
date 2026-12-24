import Nunatak.Engine.Proof.Laws.DeliveryDefs
import Nunatak.Engine.Proof.Laws.Tags
import Nunatak.Engine.Proof.SimHop.Swap
/-! # The kernel is the law of uniform signing fields given what they show

Proof of `Laws.Setting.KernelGiven`: uniform signing fields, given that they fit a view (the roundings of the fresh nonces,
the tags, and the masked high bits of the plan's attempts), have the law of `Laws.Setting.kernel` at that view. The fields
are four independent parts: the nonce pieces, which the roundings condition; the attempt pieces, which nothing conditions;
the values `η`, which the masked high bits fix on the plan's attempts once the pieces are fixed; and the keys, which the tags
condition (`Setting.tags_given_map`). -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Pin
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- A mean over a uniform vector some of whose entries are pinned: the pinned entries fix the vector there, at a factor
that depends only on how many entries are pinned. -/
theorem mean_unif_pinned (P : ι → Prop) [DecidablePred P] (c : ι → X) [∀ v : ι → X, Decidable (∀ a, P a → v a = c a)]
    (ψ : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) (fun v => if ∀ a, P a → v a = c a then ψ v else 0) =
      (Fintype.card ({a // P a} → X) : ℝ≥0∞)⁻¹ *
        mean (unif (ι → X)) (fun e => ψ (fun a => if P a then c a else e a)) := by
  set e := Equiv.piEquivPiSubtypeProd P (fun _ : ι => X)
  have h1 := mean_unif_congr e.symm (fun v => if ∀ a, P a → v a = c a then ψ v else 0)
  have h2 := mean_unif_congr e.symm (fun e' => ψ (fun a => if P a then c a else e' a))
  rw [← h1, ← h2, mean_unif_prod, mean_unif_prod]
  have hc (u : {a // P a} → X) (u' : {a // ¬ P a} → X) :
      (∀ a, P a → e.symm (u, u') a = c a) ↔ u = fun a => c a.1 := by
    constructor
    · intro h; funext a; have := h a.1 a.2
      simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, a.2] using this
    · rintro rfl a ha; simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, ha]
  have hm (u : {a // P a} → X) (u' : {a // ¬ P a} → X) :
      (fun a => if P a then c a else e.symm (u, u') a) = e.symm ((fun a => c a.1), u') := by
    funext a; by_cases ha : P a <;> simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, ha]
  simp only [hc, hm, mean_const]
  rw [show (fun u : {a // P a} → X => mean (unif ({a // ¬ P a} → X)) fun u' =>
      if u = (fun a => c a.1) then ψ (e.symm (u, u')) else 0) =
      fun u => if u = (fun a => c a.1) then mean (unif ({a // ¬ P a} → X)) (fun u' => ψ (e.symm (u, u'))) else 0 from
    funext fun u => by
      by_cases h : u = (fun a => c a.1)
      · simp only [if_pos h]
      · simp only [if_neg h, mean_const]]
  convert SimHop.mean_unif_ite (fun a => c a.1) (fun u => mean (unif ({a // ¬ P a} → X)) fun u' => ψ (e.symm (u, u'))) using 3
  split_ifs <;> rfl

/-- The pinning factor, as a constant that depends only on which entries are pinned. -/
theorem mean_unif_pinned_const [Nonempty ι] (P : ι → Prop) [DecidablePred P] : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧
    ∀ (c : ι → X) (ψ : (ι → X) → ℝ≥0∞),
      mean (unif (ι → X)) (fun v => ind (∀ a, P a → v a = c a) * ψ v) =
        K * mean (unif (ι → X)) (fun e => ψ (fun a => if P a then c a else e a)) := by
  refine ⟨(Fintype.card ({a // P a} → X) : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _),
    ENNReal.inv_ne_top.2 (by simp [Fintype.card_ne_zero]), fun c ψ => ?_⟩
  simp only [ind, ite_mul, one_mul, zero_mul]
  exact mean_unif_pinned P c ψ
end Pin

namespace Setting
variable {F : Field₂} {M : EtaMac} (S : Setting F M)

/-- The values `η` that the kernel gives from the drawn values `e`: fitted to `w` on the plan's attempts, `e` elsewhere. -/
def kernelEta (w : Fin cap → Eta) (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) (e : Fin cap → Eta) :
    Fin cap → Eta :=
  fun a => if a.val < S.rq.plan.attempts.length then w a - S.w1At (shell x p) a - S.ownEta a else e a

/-- The fresh nonces have the roundings `g`. -/
def FreshFits (g : Fin cap → Vec 5 (ZMod 8)) (x : Fin cap → NoncePiece) : Prop :=
  ∀ k : Fin cap, k.val < S.rq.plan.fresh → gOf (S.freshPieces x k) = g k

/-- The kernel in its independent parts: the nonce pieces given the roundings, the attempt pieces, the values `η`, and the
keys fitted to the tags. -/
theorem mean_kernel_parts (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M) (w : Fin cap → Eta) (φ : Fields M → ℝ≥0∞) :
    mean (S.kernel g U w) φ = mean (given (unif (Fin cap → NoncePiece)) (S.FreshFits g)) fun x =>
      mean (unif (Fin cap → AttemptPiece)) fun p => mean (unif (Fin cap → Eta)) fun e =>
        mean (unif (Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M))) fun k =>
          φ ⟨x, p, S.kernelEta w x p e, (S.fitKeys U k).1, (S.fitKeys U k).2⟩ := by
  simp only [kernel, mean_bind', mean_pure', mean_unif_prod]
  refine (mean_comm _ _ _).trans (mean_congr _ fun x _ => ?_)
  refine (mean_comm _ _ _).trans (mean_congr _ fun p _ => ?_)
  have h1 : (fun χ : Chi => mean (unif (Fin cap → M.F)) fun Δ => mean (unif (Fin cap → Eta)) fun e =>
      mean (unif (Fin cap → AttemptKey M)) fun κ =>
        φ ⟨x, p, S.kernelEta w x p e, (S.fitKeys U (χ, Δ, κ)).1, (S.fitKeys U (χ, Δ, κ)).2⟩) =
      fun χ => mean (unif (Fin cap → Eta)) fun e => mean (unif (Fin cap → M.F)) fun Δ =>
        mean (unif (Fin cap → AttemptKey M)) fun κ =>
          φ ⟨x, p, S.kernelEta w x p e, (S.fitKeys U (χ, Δ, κ)).1, (S.fitKeys U (χ, Δ, κ)).2⟩ :=
    funext fun χ => mean_comm _ _ _
  refine (congrArg (mean (unif Chi)) h1).trans ?_
  exact mean_comm _ _ _

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem mul_mean_given_ind {α : Type} (p : PMF α) (test : α → Prop) (φ : α → ℝ≥0∞) :
    p.toOuterMeasure {x | test x} * mean (given p test) φ = mean p fun x => ind (test x) * φ x := by
  rw [mul_mean_given]
  simp only [ind, ite_mul, one_mul, zero_mul]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem mean_unif_fields_split (Φ : Fields M → ℝ≥0∞) :
    mean (unif (Fields M)) Φ = mean (unif (Fin cap → NoncePiece)) fun x => mean (unif (Fin cap → AttemptPiece)) fun p =>
      mean (unif (Fin cap → Eta)) fun η => mean (unif (BatchKey × (Fin cap → AttemptKey M))) fun b =>
        Φ ⟨x, p, η, b.1, b.2⟩ := by
  rw [← mean_unif_congr (Fields.equiv M) Φ, mean_unif_prod]
  refine mean_congr _ fun x _ => ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun p _ => ?_
  rw [mean_unif_prod]
  rfl


theorem fits_iff_parts (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M) (w : Fin cap → Eta) (f : Fields M) :
    S.Fits g U w f ↔ S.FreshFits g f.nonce ∧ (∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
      f.eta a = w a - S.w1At (shell f.nonce f.attempt) a - S.ownEta a) ∧
      S.tags (keyShell (f.batchKey, f.attemptKey)) = U := by
  have ht : S.tags (f, 0) = S.tags (keyShell (f.batchKey, f.attemptKey)) := S.tags_congr rfl rfl
  have he (a : Fin cap) : S.w1At (shell f.nonce f.attempt) a + f.eta a + S.ownEta a = w a ↔
      f.eta a = w a - S.w1At (shell f.nonce f.attempt) a - S.ownEta a := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [Fits, FreshFits, ht, he]
  tauto

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- **The kernel is the law of uniform signing fields given that they fit the view** (`Setting.KernelGiven`). -/
theorem kernelGiven : KernelGiven F M := by
  intro S g U w ⟨f₀, hf₀⟩
  have hU : ∃ b, S.tags (keyShell b) = U := ⟨(f₀.batchKey, f₀.attemptKey), ((S.fits_iff_parts g U w f₀).1 hf₀).2.2⟩
  -- The mean of a test on the fitting fields, split into the four parts.
  set evC := (unif (Fin cap → NoncePiece)).toOuterMeasure {x | S.FreshFits g x}
  set evB := (unif (BatchKey × (Fin cap → AttemptKey M))).toOuterMeasure {b | S.tags (keyShell b) = U}
  obtain ⟨KE, hKE0, hKEt, hKE⟩ := mean_unif_pinned_const (X := Eta) (fun a : Fin cap => a.val < S.rq.plan.attempts.length)
  have Z (φ : Fields M → ℝ≥0∞) : mean (unif (Fields M)) (fun f => ind (S.Fits g U w f) * φ f) =
      evC * (KE * (evB * mean (S.kernel g U w) φ)) := by
    rw [mean_kernel_parts, mean_unif_fields_split]
    have e1 (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) (η : Fin cap → Eta)
        (b : BatchKey × (Fin cap → AttemptKey M)) :
        ind (S.Fits g U w ⟨x, p, η, b.1, b.2⟩) * φ ⟨x, p, η, b.1, b.2⟩ =
          ind (S.FreshFits g x) * (ind (∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
            η a = w a - S.w1At (shell x p) a - S.ownEta a) *
              (ind (S.tags (keyShell b) = U) * φ ⟨x, p, η, b.1, b.2⟩)) := by
      rw [ind_congr (S.fits_iff_parts g U w _), ind_and, ind_and, mul_assoc, mul_assoc]
    simp only [e1, mean_mul]
    -- the keys
    have eB (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) (η : Fin cap → Eta) :
        mean (unif (BatchKey × (Fin cap → AttemptKey M))) (fun b =>
          ind (S.tags (keyShell b) = U) * φ ⟨x, p, η, b.1, b.2⟩) =
        evB * mean (unif (Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M))) fun k =>
          φ ⟨x, p, η, (S.fitKeys U k).1, (S.fitKeys U k).2⟩ := by
      have h := mul_mean_given_ind (unif (BatchKey × (Fin cap → AttemptKey M))) (fun b => S.tags (keyShell b) = U)
        (fun b => φ ⟨x, p, η, b.1, b.2⟩)
      rw [S.tags_given_map hU, mean_map] at h
      exact h.symm
    simp only [eB]
    -- the values η
    have eE (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) :
        mean (unif (Fin cap → Eta)) (fun η => ind (∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
          η a = w a - S.w1At (shell x p) a - S.ownEta a) * (evB * mean (unif (Chi × (Fin cap → M.F) ×
            (Fin cap → AttemptKey M))) (fun k => φ ⟨x, p, η, (S.fitKeys U k).1, (S.fitKeys U k).2⟩))) =
        KE * (evB * mean (unif (Fin cap → Eta)) fun e => mean (unif (Chi × (Fin cap → M.F) ×
            (Fin cap → AttemptKey M))) fun k => φ ⟨x, p, S.kernelEta w x p e, (S.fitKeys U k).1, (S.fitKeys U k).2⟩) := by
      have hh := hKE (fun a => w a - S.w1At (shell x p) a - S.ownEta a) (fun η => evB * mean (unif (Chi × (Fin cap → M.F) ×
          (Fin cap → AttemptKey M))) fun k => φ ⟨x, p, η, (S.fitKeys U k).1, (S.fitKeys U k).2⟩)
      beta_reduce at hh
      rw [hh, mean_mul]
      rfl
    simp only [eE]
    -- the nonce pieces
    have h := mul_mean_given_ind (unif (Fin cap → NoncePiece)) (S.FreshFits g) fun x => KE * (evB *
      mean (unif (Fin cap → AttemptPiece)) fun p => mean (unif (Fin cap → Eta)) fun e =>
        mean (unif (Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M))) fun k =>
          φ ⟨x, p, S.kernelEta w x p e, (S.fitKeys U k).1, (S.fitKeys U k).2⟩)
    simp only [mean_mul] at h
    simp only [mean_mul]
    exact h.symm
  refine ext_mean fun φ => ?_
  have hev : (unif (Fields M)).toOuterMeasure {f | S.Fits g U w f} ≠ 0 := event_ne_zero_iff.2 ⟨f₀, hf₀, by simp⟩
  have hevt : (unif (Fields M)).toOuterMeasure {f | S.Fits g U w f} ≠ ⊤ := event_ne_top _ _
  have h1 := mul_mean_given_ind (unif (Fields M)) (S.Fits g U w) φ
  rw [Z φ] at h1
  have h0 := mul_mean_given_ind (unif (Fields M)) (S.Fits g U w) fun _ => 1
  have z0 := Z fun _ => 1
  simp only [mean_const, mul_one] at h0 z0
  rw [z0] at h0
  have h2 : (unif (Fields M)).toOuterMeasure {f | S.Fits g U w f} * mean (given (unif (Fields M)) (S.Fits g U w)) φ =
      (unif (Fields M)).toOuterMeasure {f | S.Fits g U w f} * mean (S.kernel g U w) φ := by
    rw [h1, h0]; ring
  exact ((ENNReal.mul_right_inj hev hevt).1 h2).symm

end Setting
end Nunatak.Engine.Laws
