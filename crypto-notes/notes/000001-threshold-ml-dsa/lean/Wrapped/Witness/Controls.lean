import Wrapped.Proof.Gyre
/-! # The four premises alone give no security

Two preprocessings meet all four premises and protect nothing. In the first, Gyre's attempt also opens a short key of `t`
at each acceptance, and its Fit finds that key by search, so only the reduction is costly. In the second there are no masks,
no attempt passes, and each view is `s₂`, so the MLWE term is an easy problem. They show why an instance must have cheap
parts and hard masks. -/
noncomputable section
namespace Wrapped.Witness
open Classical Function Common

/-- A search with no bound on its work: some short key with the public vector `t`, if there is one. -/
def solve (A : Mat) (t : Vec 6 Fq) : Pair :=
  if h : ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image A s = t then h.choose else (0, 0)

theorem solve_spec (A : Mat) (s : Pair) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    size (solve A (image A s)).1 ≤ 4 ∧ size (solve A (image A s)).2 ≤ 4 ∧ image A (solve A (image A s)) = image A s := by
  have h : ∃ s' : Pair, size s'.1 ≤ 4 ∧ size s'.2 ≤ 4 ∧ image A s' = image A s := ⟨s, h1, h2, rfl⟩
  unfold solve; rw [dif_pos h]; exact h.choose_spec

/-- Adds a key to what an outcome opens. -/
def tag {V R : Type} (k : Pair) (x : V × Option R) : V × Option (R × Pair) := (x.1, x.2.map (·, k))

theorem tag_inj {V R : Type} (k : Pair) : Injective (tag (V := V) (R := R) k) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [tag, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases b <;> cases d <;> simp_all

/-- The same preprocessing, in which an accepted attempt also opens a short key of `t`. Fit finds it by search. -/
abbrev leak (P : Prep) : Prep where
  Kn := P.Kn
  Pub := P.Pub
  Arg := P.Arg
  View := P.View
  Rel := P.Rel × Pair
  Early := P.Early
  Late := P.Late
  pub := P.pub
  zero := P.zero
  early := P.early
  late := P.late
  high := P.high
  Passes := P.Passes
  masks := P.masks
  view := P.view
  real H A s k g a mu := (P.real H A s k g a mu).map fun r => (tag (solve A (image A s)) r.1, r.2)
  fit H A t k g a σ := (P.fit H A t k g a σ).map (Option.map (tag (solve A t)))

theorem leak_masks (P : Prep) (h : P.Masks) : (leak P).Masks := by
  intro H A s k g a mu
  obtain ⟨h1, h2⟩ := h H A s k g a mu
  refine ⟨?_, ?_⟩
  · rw [← h1]; simp only [PMF.map_comp]; rfl
  · intro r hr hn
    simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have := h2 r' hr' hn
    simp [tag, this]

theorem leak_fit (P : Prep) (h : P.Fit) : (leak P).Fit := by
  intro H A s k g a mu x σ h1 h2
  have hf : Injective fun r : (P.View × Option P.Rel) × Option Sig => (tag (solve A (image A s)) r.1, r.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (tag_inj _ e.1) e.2
  by_cases hx : ∃ y, tag (solve A (image A s)) y = x
  · obtain ⟨y, rfl⟩ := hx
    have e1 := map_at_image (P.real H A s k g a mu) hf (y, some σ)
    have e2 := map_at_image (P.fit H A (image A s) k g a σ)
      (Option.map_injective (tag_inj (V := P.View) (R := P.Rel) (solve A (image A s)))) (some y)
    have e := h H A s k g a mu y σ h1 h2
    exact e1.trans (e.trans (by rw [← e2]; rfl))
  · have e1 := map_off_image (P.real H A s k g a mu) (f := fun r => (tag (solve A (image A s)) r.1, r.2)) (x, some σ)
      (fun r e => hx ⟨r.1, (Prod.mk.inj e).1⟩)
    have e2 := map_off_image (P.fit H A (image A s) k g a σ) (f := Option.map (tag (solve A (image A s)))) (some x)
      (fun r e => by
        cases r with
        | none => simp at e
        | some y => exact hx ⟨y, Option.some.inj e⟩)
    exact e1.trans (by rw [show (leak P).fit H A (image A s) k g a σ (some x) = 0 from e2]; simp)

/-- **A preprocessing that opens the key meets the four premises.** It is Gyre's, with Gyre's masks. Where the short key of
`t` is unique, its true attempt is Gyre's with the key added to what an accepted attempt opens. -/
theorem leaky_gyre :
    ((leak gyrePrep).Masks ∧ (leak gyrePrep).Uniform ∧ (leak gyrePrep).Fit ∧ (leak gyrePrep).Rare) ∧
    ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
      (∀ s' : Pair, size s'.1 ≤ 4 → size s'.2 ≤ 4 → image A s' = image A s → s' = s) →
      (leak gyrePrep).real H A s () () d mu =
        (gyrePrep.real H A s () () d mu).map fun r => ((r.1.1, r.1.2.map (·, s)), r.2) := by
  refine ⟨⟨leak_masks _ gyre_masks, gyre_uniform, leak_fit _ gyre_fit, gyre_rare⟩, fun H A s d mu h1 h2 hu => ?_⟩
  show (gyrePrep.real H A s () () d mu).map _ = _
  rw [hu _ (solve_spec A s h1 h2).1 (solve_spec A s h1 h2).2.1 (solve_spec A s h1 h2).2.2]; rfl

/-- It never signs, has no masks, and shows `s₂` as the early part of every attempt. -/
abbrev bare : Prep where
  Kn := Unit
  Pub := Unit
  Arg := Unit
  View := Vec 6 Fq
  Rel := Unit
  Early := Vec 6 Fq
  Late := Unit
  pub _ := PMF.pure ()
  zero := 0
  early v := v
  late _ := ()
  high _ := 0
  Passes _ _ _ _ _ := False
  masks := PMF.pure (0, 0)
  view _ _ s _ _ _ _ b := PMF.pure (b + modq s.2)
  real _ _ s _ _ _ _ := PMF.pure ((modq s.2, none), none)
  fit _ _ _ _ _ _ _ := PMF.pure none

theorem image_zero (A : Mat) : image A (0, 0) = 0 := by
  funext c; simp [Common.image, Mat.app, ringMul, modq]

/-- **A preprocessing with no masks, which shows `s₂` and never signs, meets the four premises.** -/
theorem bare_all : bare.Masks ∧ bare.Uniform ∧ bare.Fit ∧ bare.Rare := by
  refine ⟨fun H A s k g a mu => ⟨?_, ?_⟩, fun H A s k g a mu => ?_, fun H A s k g a mu x σ _ _ => ?_, fun k g t cf => ?_⟩
  · simp [PMF.pure_map, PMF.pure_bind, image_zero]
  · intro r hr _
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; rfl
  · ext v
    show ((unif (Vec 6 Fq)).bind fun b => PMF.pure (b + modq s.2)) v = unif (Vec 6 Fq) v
    rw [PMF.bind_apply, tsum_eq_single (v - modq s.2)]
    · rw [sub_add_cancel, PMF.pure_apply, if_pos rfl, mul_one, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
    · intro b hb
      have : v ≠ b + modq s.2 := fun e => hb (by rw [e, add_sub_cancel_right])
      rw [PMF.pure_apply, if_neg this, mul_zero]
  · simp [PMF.pure_apply]
  · simp
end Wrapped.Witness
