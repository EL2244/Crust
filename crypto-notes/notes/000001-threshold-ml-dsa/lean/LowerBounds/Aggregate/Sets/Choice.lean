import LowerBounds.Aggregate.Sets.Proof.Chosen
/-! # A late choice between two sets succeeds half of the time

The honest party makes one call. The coins hold a choice between two sets, and the combiner gives an output for the chosen
set if the honest party has signed it. If the party always signs the first set, its call does not depend on the choice, and
the chosen set is completed with probability `1/2`. This meets the first term `h p` of `Chosen`. In the control the party
learns the choice before its call. All other premises hold, and the chosen set is always completed. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets.Choice
open Classical Function Finset
variable (M D W C : Type) [Fintype W] [Nonempty W]

/-- The honest party signs the chosen set if `early` holds, and else the first set. The corrupt side checks the signature for
the chosen set. -/
def choice (early : Bool) : Combining Bool M D W C where
  Ω := W × Bool
  St := W × Bool
  Out := Option Bool × (W × C) × M
  Sig := W × C
  before ω := .ret ω
  session ω m := .digest false (early && ω.2, m) fun d => .hash true (d, ω.1) fun c =>
    .digest false (ω.2, m) fun d' => .hash false (d', ω.1) fun _ =>
    .ret (if (early && ω.2) = ω.2 then some ω.2 else none, (ω.1, c), m)
  output o s := if o.1 = some s then some o.2.1 else none
  joined o := [o.2.2]
  reads ω _ σ := if σ.1 = ω.1 then some σ else none

variable {M} {Γ F : Type} (msg : Γ → M) (pick : F → M)

theorem lands {b : Bool} {z : Coins (W × Bool) (Bool × M) D W C Γ F} {c : C} {m m' : M} {s : Bool} {w : W} :
    (choice M D W C b).Lands z (if (b && z.ω.2) = z.ω.2 then some z.ω.2 else none, (z.ω.1, c), m) s m' w ↔
      (b && z.ω.2) = z.ω.2 ∧ s = z.ω.2 ∧ w = z.ω.1 ∧ c = z.H (z.μ (s, m'), w) := by
  show (∃ σ : W × C, (if (if (b && z.ω.2) = z.ω.2 then some z.ω.2 else none) = some s then some (z.ω.1, c) else none) = some σ ∧
    (if σ.1 = z.ω.1 then some σ else none) = some (w, z.H (z.μ (s, m'), w))) ↔ _
  by_cases h : (b && z.ω.2) = z.ω.2 <;> by_cases e : s = z.ω.2 <;> simp [h, e, eq_comm]

theorem completed {b : Bool} {z : Coins (W × Bool) (Bool × M) D W C Γ F} :
    (∃ w, (choice M D W C b).Completed msg z z.ω.2 w) ↔ (b && z.ω.2) = z.ω.2 :=
  ⟨fun ⟨_, h⟩ => ((lands D W C).1 h).1, fun h => ⟨z.ω.1, (lands D W C).2 ⟨h, rfl, rfl, congrArg (fun s => z.H (z.μ (s, msg z.g), z.ω.1)) h⟩⟩⟩

variable [Fintype M] [Fintype D] [Fintype C] [Fintype Γ] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty Γ] [Nonempty F]

theorem premises (b : Bool) : (choice M D W C b).Premises msg pick 0 4 1 1 (1 / Fintype.card D + 1 / Fintype.card C) where
  before _ := trivial
  session _ _ := by simp [choice, Run.Within]
  corrupt _ _ _ _ := by simp [choice, Run.calls]
  joined _ := le_rfl
  verified z s w h := by
    obtain ⟨-, rfl, rfl, -⟩ := (lands D W C).1 h
    simp [choice, Combining.st, Combining.run, Run.eval, Run.calls]
  unforged t ht := by
    obtain rfl : t = 0 := by omega
    let lμ : Lens (Coins (W × Bool) (Bool × M) D W C Γ F) D :=
      ⟨fun z => z.μ (z.ω.2, pick z.f), fun z d => { z with μ := update z.μ (z.ω.2, pick z.f) d }, by simp, by simp, by simp⟩
    let lH : Lens (Coins (W × Bool) (Bool × M) D W C Γ F) C := ⟨fun z => z.H (z.μ (z.ω.2, pick z.f), z.ω.1),
      fun z c => { z with H := update z.H (z.μ (z.ω.2, pick z.f), z.ω.1) c }, by simp, by simp, by simp⟩
    have h1 : (Pr fun z : Coins (W × Bool) (Bool × M) D W C Γ F =>
        pick z.f ≠ msg z.g ∧ z.μ (z.ω.2, msg z.g) = z.μ (z.ω.2, pick z.f)) ≤ 1 / Fintype.card D :=
      lμ.Pr_le fun z => Pr_le_inv fun a b ha hb => by
        simp only [lμ, update_self] at ha hb
        rw [update_of_ne (by simpa using ha.1.symm)] at ha hb
        rw [← ha.2, ← hb.2]
    have h2 : (Pr fun z : Coins (W × Bool) (Bool × M) D W C Γ F => z.μ (z.ω.2, msg z.g) ≠ z.μ (z.ω.2, pick z.f) ∧
        z.H (z.μ (z.ω.2, msg z.g), z.ω.1) = z.H (z.μ (z.ω.2, pick z.f), z.ω.1)) ≤ 1 / Fintype.card C :=
      lH.Pr_le fun z => Pr_le_inv fun a b ha hb => by
        simp only [lH, update_self] at ha hb
        rw [update_of_ne (by simpa using ha.1)] at ha hb
        rw [← ha.2, ← hb.2]
    refine (Pr_mono fun z ⟨s, w, _, e2, e3⟩ => ?_).trans ((Pr_or _ _).trans (add_le_add h1 h2))
    have r : (redirect z.H z.μ (msg z.g) (pick z.f) ((choice M D W C b).run msg z) [] 0).1 =
        (if (b && z.ω.2) = z.ω.2 then some z.ω.2 else none, (z.ω.1, z.H (z.μ (b && z.ω.2, msg z.g), z.ω.1)), msg z.g) := by
      simp [choice, Combining.run, Combining.st, Run.eval, redirect, Run.pinned]
    obtain ⟨a1, rfl, rfl, a2⟩ := (lands D W C).1 (r ▸ e2)
    rw [a1] at a2
    by_cases c : z.μ (z.ω.2, msg z.g) = z.μ (z.ω.2, pick z.f)
    · exact .inl ⟨fun x => e3 (r ▸ List.mem_singleton.2 x), c⟩
    · exact .inr ⟨c, a2⟩

/-- **Witness.** The premises of `Chosen` hold with `h = 1` and a uniform choice between two sets, and the chosen set is completed with chance `1/2`. -/
theorem half : (choice M D W C false).Premises msg pick 0 4 1 1 (1 / Fintype.card D + 1 / Fintype.card C) ∧
    (∀ z : Coins (W × Bool) (Bool × M) D W C Γ F, ((choice M D W C false).honestCalls msg z).length ≤ 1) ∧
    (∀ (z : Coins (W × Bool) (Bool × M) D W C Γ F) s, (choice M D W C false).honestCalls msg { z with ω := (z.ω.1, s) } =
      (choice M D W C false).honestCalls msg z) ∧
    (Pr fun z : Coins (W × Bool) (Bool × M) D W C Γ F => ∃ w, (choice M D W C false).Completed msg z z.ω.2 w) = 1 / 2 := by
  refine ⟨premises D W C msg pick false, fun z => le_rfl, fun z s => rfl, ?_⟩
  let l : Lens (Coins (W × Bool) (Bool × M) D W C Γ F) Bool :=
    ⟨fun z => z.ω.2, fun z s => { z with ω := (z.ω.1, s) }, by simp, by simp, by simp⟩
  rw [Pr_congr fun z => completed D W C msg]
  refine (l.Pr_get fun s => (false && s) = s).trans ?_
  rw [Pr, card_eq_one.2 ⟨false, by ext s; cases s <;> simp⟩]
  simp

/-- **Control.** If the one honest call depends on the choice, the chosen set is always completed. -/
theorem control : (choice M D W C true).Premises msg pick 0 4 1 1 (1 / Fintype.card D + 1 / Fintype.card C) ∧
    ∀ z : Coins (W × Bool) (Bool × M) D W C Γ F, ((choice M D W C true).honestCalls msg z).length ≤ 1 ∧
      ∃ w, (choice M D W C true).Completed msg z z.ω.2 w :=
  ⟨premises D W C msg pick true, fun _ => ⟨le_rfl, (completed D W C msg).2 (Bool.true_and _)⟩⟩

set_option exponentiation.threshold 600 in
/-- At the sizes of FIPS 204 the bound of `Chosen` for these schemes is below `0.51`. -/
theorem bound_small (g : ℕ) :
    (1 : ℝ) / 2 + 2 ^ 2 / 2 ^ 512 + error 0 4 1 1 g (2 ^ 256) (2 ^ 512) (1 / 2 ^ 512 + 1 / 2 ^ 384) < 0.51 := by
  norm_num [error]
end LowerBounds.Aggregate.Sets.Choice
