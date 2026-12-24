import Nunatak.Engine.Proof.Laws.Defs
import Nunatak.Engine.Proof.Laws.Tools
import Common.Tools.Given
/-! # The dealer's tags on the corrupt signer's values

For a fixed matrix `χ` and fixed values `Δ`, the key tags are a shift of the masks of the batch key, and the tags of an attempt
are a shift of the other three parts of its one-time key. So the keys are in one-to-one correspondence with `χ`, the values
`Δ` and the tags (`keysEquiv`). The tags that the corrupt signer sees are therefore uniform on their shape (`tags_unif`),
and given these tags the keys are those that `keyMasks` and `keyFor` fit to them, under a uniform `χ` and uniform values `Δ`,
with the keys of attempts past the plan uniform (`tags_given`). -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section General
variable {X Y : Type}

/-- Two distributions that vanish off a set and are constant on it are equal. -/
theorem pmf_eq_of_const (ν ν' : PMF Y) (A : Y → Prop) (hs : ∀ y, ¬ A y → ν y = 0) (hs' : ∀ y, ¬ A y → ν' y = 0)
    (hc : ∀ y y', A y → A y' → ν y = ν y') (hc' : ∀ y y', A y → A y' → ν' y = ν' y') : ν = ν' := by
  have key : ∀ (μ : PMF Y), (∀ y, ¬ A y → μ y = 0) → (∀ y y', A y → A y' → μ y = μ y') → ∀ y, A y →
      μ y = (∑' z, if A z then (1 : ℝ≥0∞) else 0)⁻¹ := by
    intro μ h0 h1 y hy
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [← ENNReal.tsum_mul_left]
    refine Eq.trans (tsum_congr fun z => ?_) μ.tsum_coe
    by_cases hz : A z
    · rw [if_pos hz, mul_one, h1 y z hy hz]
    · rw [if_neg hz, mul_zero, h0 z hz]
  ext y
  by_cases hy : A y
  · rw [key ν hs hc y hy, key ν' hs' hc' y hy]
  · rw [hs y hy, hs' y hy]

/-- A distribution that vanishes off a set and is constant on it is the uniform distribution given the set. -/
theorem eq_given_unif [Fintype Y] [Nonempty Y] (ν : PMF Y) (A : Y → Prop) (hA : ∃ y, A y) (hs : ∀ y, ¬ A y → ν y = 0)
    (hc : ∀ y y', A y → A y' → ν y = ν y') : given (unif Y) A = ν := by
  obtain ⟨y₀, hy₀⟩ := hA
  have h : (unif Y).toOuterMeasure {x | A x} ≠ 0 :=
    event_ne_zero_iff.2 ⟨y₀, hy₀, by simp⟩
  refine pmf_eq_of_const _ _ A (fun y hy => ?_) hs (fun y y' hy hy' => ?_) hc
  · rw [given_apply h, if_neg hy, zero_mul]
  · rw [given_apply h, given_apply h, if_pos hy, if_pos hy', unif_apply, unif_apply]

/-- Two values have one chance under the image of a uniform draw if a bijection of the draws matches their fibers. -/
theorem unif_map_apply_eq [Fintype X] [Nonempty X] (G : X → Y) (σ : X ≃ X) (y y' : Y)
    (h : ∀ x, G x = y ↔ G (σ x) = y') : (unif X).map G y = (unif X).map G y' := by
  conv_rhs => rw [← unif_map_equiv σ, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  rw [Function.comp_apply]
  by_cases hx : G x = y
  · rw [if_pos hx.symm, if_pos ((h x).1 hx).symm]
  · rw [if_neg fun e => hx e.symm, if_neg fun e => hx ((h x).2 e.symm)]

/-- The second part of a uniform pair is uniform. -/
theorem unif_map_snd' [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] : (unif (X × Y)).map Prod.snd = unif Y :=
  unif_map_mix (fun (_ : X) (y : Y) => y) _ fun _ => PMF.map_id _
end General

variable {F : Field₂} {M : EtaMac}

theorem keyMasks_keyTags (κ : BatchKey) (s : ModPair) : keyMasks κ.1 s (keyTags κ s) = κ.2 := by
  funext k; simp only [keyMasks, keyTags, add_sub_cancel_left]

theorem keyTags_keyMasks (χ : Chi) (s : ModPair) (U : Fin 256 → Tag) : keyTags (χ, keyMasks χ s U) s = U := by
  funext k; simp only [keyMasks, keyTags, add_sub_cancel]

theorem keyFor_attemptTags (χ : Chi) (κ : AttemptKey M) (v : ModPair) (η : Eta) :
    keyFor χ v η (attemptTags χ κ v η) κ.2.2.1 = κ := by
  simp only [keyFor, attemptTags, EtaMac.tag, add_sub_cancel_left, add_sub_cancel_right]

theorem attemptTags_keyFor (χ : Chi) (v : ModPair) (η : Eta) (T : AttemptTags M) (Δ : M.F) :
    attemptTags χ (keyFor χ v η T Δ) v η = T := by
  simp only [keyFor, attemptTags, EtaMac.tag, add_sub_cancel, sub_add_cancel]

namespace Setting
variable (S : Setting F M)

/-- The true tags on the corrupt signer's values under the keys `b`, for every slot of an attempt. -/
def fullTags (b : BatchKey × (Fin cap → AttemptKey M)) : Tags M :=
  (keyTags b.1 S.key, fun a => attemptTags b.1.1 (b.2 a) (S.tagValue a) (S.ownEta a))

theorem hiddenSeed_batchKey (ω : Hidden M) : (S.hiddenSeed ω S.sid).batchKey = ω.1.batchKey := by
  simp only [hiddenSeed, if_true]

theorem hiddenSeed_attemptKey (ω : Hidden M) : (S.hiddenSeed ω S.sid).attemptKey = ω.1.attemptKey := by
  simp only [hiddenSeed, if_true]

/-- The tags that the corrupt signer sees are the true tags under the hidden keys, restricted to the plan. -/
theorem tags_eq (ω : Hidden M) : S.tags ω = S.shapeTags (S.fullTags (ω.1.batchKey, ω.1.attemptKey)) := by
  simp only [tags, signingTags, hiddenSeed_batchKey, hiddenSeed_attemptKey]
  rfl

/-- The tags read the hidden values only through the keys. -/
theorem tags_congr {ω ω' : Hidden M} (h₁ : ω.1.batchKey = ω'.1.batchKey) (h₂ : ω.1.attemptKey = ω'.1.attemptKey) :
    S.tags ω = S.tags ω' := by
  rw [tags_eq, tags_eq, h₁, h₂]

theorem tags_keyShell (b : BatchKey × (Fin cap → AttemptKey M)) : S.tags (keyShell b) = S.shapeTags (S.fullTags b) :=
  S.tags_eq _

/-- The keys are the matrix `χ`, the values `Δ` and the true tags. -/
def keysEquiv : (BatchKey × (Fin cap → AttemptKey M)) ≃ (Chi × (Fin cap → M.F)) × Tags M where
  toFun b := ((b.1.1, fun a => (b.2 a).2.2.1), S.fullTags b)
  invFun x := ((x.1.1, keyMasks x.1.1 S.key x.2.1), fun a => keyFor x.1.1 (S.tagValue a) (S.ownEta a) (x.2.2 a) (x.1.2 a))
  left_inv b := by
    simp only [fullTags, keyMasks_keyTags, keyFor_attemptTags]
  right_inv x := by
    simp only [fullTags, keyTags_keyMasks, attemptTags_keyFor]
    rfl

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- **The tags are uniform on their shape** when the keys are uniform. -/
theorem tags_unif : (unif (BatchKey × (Fin cap → AttemptKey M))).map (fun b => S.tags (keyShell b)) =
    (unif (Tags M)).map S.shapeTags := by
  have e : (fun b => S.tags (keyShell b)) = S.shapeTags ∘ Prod.snd ∘ S.keysEquiv := funext fun b => S.tags_keyShell b
  rw [e, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv, unif_map_snd']

/-- The keys fitted to the tags `U` under `χ` and the values `Δ`, with the keys `κ` for the attempts past the plan. -/
def fitKeys (U : Tags M) (x : Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M)) : BatchKey × (Fin cap → AttemptKey M) :=
  ((x.1, keyMasks x.1 S.key U.1), fun a => if a.val < S.rq.plan.attempts.length then
    keyFor x.1 (S.tagValue a) (S.ownEta a) (U.2 a) (x.2.1 a) else x.2.2 a)

/-- Fitted keys give the tags that they are fitted to. -/
theorem tags_fitKeys {U : Tags M} (hU : ∃ b, S.tags (keyShell b) = U) (x : Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M)) :
    S.tags (keyShell (S.fitKeys U x)) = U := by
  obtain ⟨b, rfl⟩ := hU
  rw [tags_keyShell, tags_keyShell]
  refine Prod.ext (keyTags_keyMasks _ _ _) (funext fun a => ?_)
  by_cases ha : a.val < S.rq.plan.attempts.length
  · simp only [shapeTags, fullTags, fitKeys, if_pos ha, attemptTags_keyFor]
  · simp only [shapeTags, if_neg ha]

/-- Keys that give the tags `U` are fitted to `U` exactly by their own `χ`, their own values `Δ` at the plan's attempts and
their own keys past the plan. -/
theorem fitKeys_eq_iff {U : Tags M} {y : BatchKey × (Fin cap → AttemptKey M)} (hy : S.tags (keyShell y) = U)
    (x : Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M)) :
    S.fitKeys U x = y ↔ x.1 = y.1.1 ∧ (∀ a : Fin cap, a.val < S.rq.plan.attempts.length → x.2.1 a = (y.2 a).2.2.1) ∧
      ∀ a : Fin cap, ¬ a.val < S.rq.plan.attempts.length → x.2.2 a = y.2 a := by
  constructor
  · rintro rfl
    refine ⟨rfl, fun a ha => ?_, fun a ha => ?_⟩
    · simp only [fitKeys, if_pos ha, keyFor]
    · simp only [fitKeys, if_neg ha]
  · rintro ⟨h₁, h₂, h₃⟩
    subst hy
    rw [tags_keyShell]
    refine Prod.ext (Prod.ext h₁ ?_) (funext fun a => ?_)
    · simp only [fitKeys, shapeTags, fullTags, h₁, keyMasks_keyTags]
    · by_cases ha : a.val < S.rq.plan.attempts.length
      · simp only [fitKeys, shapeTags, fullTags, if_pos ha, h₁, h₂ a ha, keyFor_attemptTags]
      · simp only [fitKeys, if_neg ha, h₃ a ha]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- Given the tags, the keys are the fitted keys under uniform `χ`, `Δ` and keys past the plan, as the image of one
uniform draw. -/
theorem tags_given_map {U : Tags M} (hU : ∃ b, S.tags (keyShell b) = U) :
    given (unif (BatchKey × (Fin cap → AttemptKey M))) (fun b => S.tags (keyShell b) = U) =
      (unif (Chi × (Fin cap → M.F) × (Fin cap → AttemptKey M))).map (S.fitKeys U) := by
  refine eq_given_unif _ _ hU (fun y hy => ?_) (fun y y' hy hy' => ?_)
  · rw [PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun x => if_neg fun e : y = S.fitKeys U x => hy (by rw [e]; exact S.tags_fitKeys hU x)
  · refine unif_map_apply_eq _
      (Equiv.addRight (y'.1.1 - y.1.1, fun a => (y'.2 a).2.2.1 - (y.2 a).2.2.1, y'.2 - y.2)) y y' fun x => ?_
    rw [S.fitKeys_eq_iff hy, S.fitKeys_eq_iff hy']
    simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, add_sub, sub_eq_iff_eq_add,
      add_comm _ (y'.1.1), add_comm _ ((y'.2 _).2.2.1), add_comm _ (y'.2 _), add_right_inj]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- **The keys given the tags.** Given the tags `U` that the corrupt signer sees, the matrix `χ` and the values `Δ` are
uniform, the masks of the key tags and the keys of the plan's attempts are fitted to `U`, and the keys of the other attempts
are uniform. -/
theorem tags_given {U : Tags M} (hU : ∃ b, S.tags (keyShell b) = U) :
    given (unif (BatchKey × (Fin cap → AttemptKey M))) (fun b => S.tags (keyShell b) = U) = (do
      let χ ← unif Chi
      let Δ ← unif (Fin cap → M.F)
      let κ ← unif (Fin cap → AttemptKey M)
      pure ((χ, keyMasks χ S.key U.1), fun a => if a.val < S.rq.plan.attempts.length then
        keyFor χ (S.tagValue a) (S.ownEta a) (U.2 a) (Δ a) else κ a)) := by
  rw [S.tags_given_map hU, unif_prod, PMF.map_bind]
  show _ = PMF.bind _ _
  congr 1; funext χ
  rw [PMF.map_comp, unif_prod, PMF.map_bind]
  show _ = PMF.bind _ _
  congr 1; funext Δ
  rw [PMF.map_comp]
  rfl
end Setting
end Nunatak.Engine.Laws
