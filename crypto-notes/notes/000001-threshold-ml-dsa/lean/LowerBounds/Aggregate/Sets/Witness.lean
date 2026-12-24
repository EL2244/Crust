import LowerBounds.Aggregate.Sets.Proof.Late
/-! # A scheme that meets the premises, and a control

One set. The honest party knows a secret value `w`, which the verifier's check asks for. It hashes and signs, and the
corrupt side then verifies. In the control the corrupt side does all the work alone. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets.Witness
open Classical Function Finset
variable (M D W C : Type) [Fintype W] [Nonempty W]

/-- The first two calls carry the tag `b`: the honest party signs if `b` holds, and else the corrupt side. -/
def toy (b : Bool) : Combining Unit M D W C where
  Ω := W
  St := W
  Out := (W × C) × M
  Sig := W × C
  before w := .ret w
  session w m := .digest b ((), m) fun d => .hash b (d, w) fun c =>
    .digest false ((), m) fun d' => .hash false (d', w) fun _ => .ret ((w, c), m)
  output o _ := some o.1
  joined o := [o.2]
  reads w _ σ := if σ.1 = w then some σ else none

variable {M} {F : Type} (m : M) (pick : F → M) [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C]
  [Nonempty F]

omit [Nonempty D] [Nonempty C] [Nonempty F] in
theorem premises (b : Bool) {ε : ℝ}
    (h : ∀ t < 2, (Pr fun z : Coins (toy M D W C b).Ω (Unit × M) D W C Unit F => (toy M D W C b).Forges (fun _ => m) pick z t) ≤ ε) :
    (toy M D W C b).Premises (fun _ : Unit => m) pick 0 4 2 1 ε where
  before _ := trivial
  session _ _ := by simp [toy, Run.Within]
  corrupt _ _ _ _ := by cases b <;> simp [toy, Run.calls]
  joined _ := le_rfl
  verified z s w := by
    rintro ⟨σ, h1, h2⟩
    obtain rfl := Option.some.inj h1
    have : w = z.ω := by
      simp only [toy, Combining.st, Combining.run, Run.eval, if_true, Option.some.injEq, Prod.mk.injEq] at h2
      exact h2.1.symm
    simp [toy, Combining.st, Combining.run, Run.eval, Run.calls, this]
  unforged := h

/-- With an honest signer the forger needs two equal digests or two equal hash values. -/
theorem honest : (toy M D W C true).Premises (fun _ : Unit => m) pick 0 4 2 1
    (1 / Fintype.card D + 1 / Fintype.card C) := premises D W C m pick true fun t _ => by
  let lμ : Lens (Coins W (Unit × M) D W C Unit F) D :=
    ⟨fun z => z.μ ((), pick z.f), fun z d => { z with μ := update z.μ ((), pick z.f) d }, by simp, by simp, by simp⟩
  let lH : Lens (Coins W (Unit × M) D W C Unit F) C := ⟨fun z => z.H (z.μ ((), pick z.f), z.ω),
    fun z c => { z with H := update z.H (z.μ ((), pick z.f), z.ω) c }, by simp, by simp, by simp⟩
  have h1 : (Pr fun z : Coins W (Unit × M) D W C Unit F => pick z.f ≠ m ∧ z.μ ((), m) = z.μ ((), pick z.f)) ≤
      1 / Fintype.card D := lμ.Pr_le fun z => Pr_le_inv fun a b ha hb => by
    simp only [lμ, update_self] at ha hb
    rw [update_of_ne (by simpa using ha.1.symm)] at ha hb
    rw [← ha.2, ← hb.2]
  have h2 : (Pr fun z : Coins W (Unit × M) D W C Unit F => z.μ ((), m) ≠ z.μ ((), pick z.f) ∧
      z.H (z.μ ((), m), z.ω) = z.H (z.μ ((), pick z.f), z.ω)) ≤ 1 / Fintype.card C :=
    lH.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [lH, update_self] at ha hb
      rw [update_of_ne (by simpa using ha.1)] at ha hb
      rw [← ha.2, ← hb.2]
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add h1 h2))
  obtain ⟨s, w, e1, ⟨σ, e2, e3⟩, e4⟩ := hz
  cases t with
  | succ t => simp [toy, Combining.run, redirect] at e1
  | zero =>
    simp [toy, Combining.run, Combining.st, Run.eval, redirect, Run.pinned] at e1 e2 e3 e4
    subst e1
    by_cases c : z.μ ((), m) = z.μ ((), pick z.f)
    · exact .inl ⟨e4, c⟩
    · exact .inr ⟨c, congrArg Prod.snd (Option.some.inj (e2.trans e3.2))⟩

/-- **Control.** If the corrupt side can sign alone, only unforgeability fails (`ε = 1`), and a set is always completed
with no honest call. -/
theorem control : (toy M D W C false).Premises (fun _ : Unit => m) pick 0 4 2 1 1 ∧
    ∀ z : Coins W (Unit × M) D W C Unit F, ∃ s w, (toy M D W C false).Completed (fun _ => m) z s w ∧
      ¬ (toy M D W C false).Served (fun _ => m) z s w :=
  ⟨premises D W C m pick false fun _ _ => Pr_le_one _, fun z => ⟨(), z.ω,
    ⟨_, rfl, by simp [toy, Combining.run, Combining.st, Run.eval]⟩,
    by simp [Combining.Served, toy, Combining.run, Run.calls]⟩⟩
end LowerBounds.Aggregate.Sets.Witness
