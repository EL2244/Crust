import MoulinHelped.Adaptive.Proof.LinkLiftBase
import MoulinHelped.Adaptive.Proof.LinkSays
/-! # The values of round 4 of the tag test, and the bijection that matches them -/
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Elt)
variable {G : Setup} {C : Crowd G} {d : Transcript G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {ε : Party G → OutputShares} {τ : Vals}

/-- The value that round 4 opens under its mask. -/
def gapOf (C : Crowd G) (d : Transcript G) : Elt :=
  tagGap C.r (C.record d C.totT) + (element (C.sums d) 0 - (Crowd.test C 0 * Crowd.test C 1 - Crowd.test C 2))
/-- The part of this value that the key K makes, where tk is the true tag key. -/
def lack (C : Crowd G) (d : Transcript G) (K : Vals) (tk : Elt) : Elt := (tagKey (C.record d C.totT) - tk) * combineBy C.r (shareBlock K)
/-- In one of the two fields x and y differ, and one of them is 0. -/
def Guess (x y : Elt) : Prop := x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0) ∨ x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0)

omit [Bad] in
theorem match_field {F : Type} [Field F] {x y : F} (h : ¬ (x ≠ y ∧ (x = 0 ∨ y = 0))) (T : F) :
    ∃ φ : F ≃ F, ∀ δ, (δ + φ δ) * y + (T + φ δ) * (x - y) = 0 := by
  by_cases e : x = y
  · exact ⟨Equiv.neg F, fun δ => by simp [e]⟩
  have hx : x ≠ 0 := fun c => h ⟨e, .inl c⟩
  have hy : y ≠ 0 := fun c => h ⟨e, .inr c⟩
  refine ⟨⟨fun δ => -(δ * y + T * (x - y)) / x, fun v => -(v * x + T * (x - y)) / y, fun δ => ?_, fun v => ?_⟩, fun δ => ?_⟩
  all_goals dsimp only [Equiv.coe_fn_mk]; field_simp; ring
omit [Bad] in
theorem match_pair {x D : Elt} (h : ¬ Guess x (x - D)) (T : Elt) : ∃ φ : Elt × Elt ≃ Elt × Elt, ∀ δ,
    (φ δ).2 = D - δ.2 ∧ (δ.1 + (φ δ).1) * (x - D) + (T + (φ δ).1) * D = 0 := by
  obtain ⟨φ₁, h₁⟩ := match_field (fun c => h (.inl c)) T.1
  obtain ⟨φ₂, h₂⟩ := match_field (fun c => h (.inr c)) T.2
  refine ⟨(φ₁.prodCongr φ₂).prodCongr (Equiv.subLeft D), fun δ => ⟨rfl, Prod.ext ?_ ?_⟩⟩
  · simpa using h₁ δ.1.1
  · simpa using h₂ δ.1.2

theorem r_hand (ht : C.t = .reshare S key ρ) : C.r = Crowd.test C 7 := by simp only [Crowd.r, Crowd.coinAt, ht, entryCoin, wide_narrow, Crowd.test]
theorem y_eq (C : Crowd G) (d : Transcript G) : C.y d = gapOf C d - Crowd.test C 4 := by
  rw [Crowd.y, entryGap_true (l := C.l d) _ _ _ (entryKey_zero ..) (entryKey_one ..), triples_zero]; rfl
theorem l_zero (C : Crowd G) (d : Transcript G) : element (C.l d) 0 = tagKey (C.record d C.totT) - Crowd.test C 0 := entryKey_zero ..

section
variable (hG : G.Ok) (ok : C.t.Ok) (ht : C.t = .reshare S key ρ)
  (he : ∀ j ∈ C.t.receivers \ G.corrupt, fill C.t j 0 (ε j) .tagTest = vanishing (Tags.land C.t) j • τ ∧ fill C.t j 0 (ε j) .keyMask = 0)
include hG ok ht he
theorem totT_moved : (moved ε C).totT .tagTest = C.totT .tagTest + τ ∧ (moved ε C).totT .keyMask = C.totT .keyMask := by
  have hb : UpTag.Tests C.t := by simp [ht]
  have new := Task.testers_new (new_of_hand ok ht)
  have e : (moved ε C).totT = C.totT + secretOf C.t.testers (C.t.degree true) fun j => fill C.t j 0 (ε j) := total_add ..
  have land : Tags.land C.t = UpTag.land C.t := by rw [ht]; rfl
  have Z (σ) := total_Z hG (s := C.t.testers) (UpTag.testers_eq ok hb).1.le (UpTag.testers_count hG ok hb) σ
  rw [← (UpTag.testers_eq ok hb).2] at Z
  rw [e]
  refine ⟨congrArg (_ + ·) ((total_congr (x' := .tagTest) fun j hj => ?_).trans ((congrFun (Z (Pi.single .tagTest τ)) _).trans (Pi.single_eq_same ..))),
    (congrArg (_ + ·) ((total_congr (x' := .keyMask) fun j hj => ?_).trans (congrFun (Z 0) _))).trans (add_zero _)⟩
  · rw [(he j (new ▸ hj)).1, land, Pi.smul_apply, Pi.single_eq_same]
  · rw [(he j (new ▸ hj)).2, smul_zero]; rfl
theorem test_moved (k : ℕ) : Crowd.test (moved ε C) k = Crowd.test C k + element τ k := by
  rw [Crowd.test, (totT_moved hG ok ht he).1, element_add]; rfl
theorem record_moved : (moved ε C).record d (moved ε C).totT = C.record d C.totT := by
  rw [Hand.record_hand (C := moved ε C) ht, Hand.record_hand ht, handShare, (totT_moved hG ok ht he).2]; rfl
theorem fit_moved (h : Fit (moved ε C)) : Fit C := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := zAt_deg hG ρ
  have new := Task.testers_new (new_of_hand ok ht)
  refine ⟨fun k => c k - z k • cut (48, 96) τ, fun j hj => ?_⟩
  have := hc j hj
  change cut (48, 96) (C.E j .tagTest + fill C.t j 0 (ε j) .tagTest) = curve (C.t.degree true) c _ at this
  rw [(he j (new ▸ hj)).1, ← cutL_apply, map_add, map_smul, cutL_apply, cutL_apply, show Tags.land C.t = ρ by rw [ht]; rfl, Z_eq, hz] at this
  rw [eq_sub_of_add_eq this, show C.t.degree true = G.f ρ by rw [ht]; rfl]
  simp only [curve, smul_sub, sum_sub_distrib, sum_smul, smul_assoc]
variable (calm : ∀ e ∈ [0, 1, 2, 7], element τ e = 0)
include calm
theorem r_moved : (moved ε C).r = C.r := by
  rw [r_hand (C := moved ε C) ht, r_hand ht, test_moved hG ok ht he, calm 7 (by simp), add_zero]
theorem gap_moved (K : Vals) (tk : Elt) : gapOf (moved ε C) d = gapOf C d ∧ lack (moved ε C) d K tk = lack C d K tk := by
  simp only [gapOf, lack, r_moved hG ok ht he calm, record_moved hG ok ht he, test_moved hG ok ht he, calm 0 (by simp), calm 1 (by simp),
    calm 2 (by simp), add_zero, and_true]
  rfl
end
end MoulinHelped.Adaptive.Link
