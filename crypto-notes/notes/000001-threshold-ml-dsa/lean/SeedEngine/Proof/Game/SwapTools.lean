import SeedEngine.Statement.Rules
import Pingo.Engine.Proof.Shift
/-! Two families of hosts, linked by a public state and by tests on a hidden value. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
open Pingo.Engine.Proof
variable {Ω Z A D : Type} [Fintype Ω] [Nonempty Ω]

/-- The uniform value that passes the test. -/
abbrev among (K : Ω → Prop) : PMF Ω := given (unif Ω) K

/-- One step from the public state `z`. The left side counts only where `ok` holds. -/
def Linked (Inv : Z → Prop) (L R : Z → Ω → Prop) (z : Z) (ok : Ω → Prop) (p p' : Ω → PMF (A × Z)) : Prop :=
  ∀ u u' : A × Z → Ω → ℝ≥0∞,
    (∀ r, Inv r.2 → (∃ ω, L r.2 ω) → (∃ ω, R r.2 ω) → mean (among (L r.2)) (u r) ≤ mean (among (R r.2)) (u' r)) →
    mean (among (L z)) (fun ω => ind (ok ω) * mean (p ω) (u · ω)) ≤ mean (among (R z)) fun ω => mean (p' ω) (u' · ω)

/-- Drawing `ω` given `K` and then `m` from `ν ω` is drawing `m` from `μ` and then `ω` given `K' m`. -/
structure Draws (K : Ω → Prop) (ν : Ω → PMF D) (μ : PMF D) (K' : D → Ω → Prop) : Prop where
  eq : ∀ F : D → Ω → ℝ≥0∞, mean (among K) (fun ω => mean (ν ω) (F · ω)) = mean μ fun m => mean (among (K' m)) (F m)
  ne : ∀ m ∈ μ.support, ∃ ω, K' m ω

section Links
variable {Inv : Z → Prop} {L R : Z → Ω → Prop} {z : Z} {ok : Ω → Prop} {p p' : Ω → PMF (A × Z)}

theorem Linked.unfair (hl : ∃ ω, L z ω) (h : ∀ ω, L z ω → ¬ ok ω) : Linked Inv L R z ok p p' := fun u u' _ =>
  (mean_le _ fun ω hω => by rw [ind_neg (h ω (on_passes hl hω)), zero_mul]).trans zero_le

theorem Linked.draws (hl : ∃ ω, L z ω) (hr : ∃ ω, R z ω) {ν ν' : Ω → PMF D} {μ : PMF D} {L' R' : D → Ω → Prop}
    (dl : Draws (L z) ν μ L') (dr : Draws (R z) ν' μ R') (κ : D → PMF (A × Z))
    (el : ∀ ω, L z ω → ok ω → p ω = (ν ω).bind κ) (er : ∀ ω, R z ω → p' ω = (ν' ω).bind κ)
    (h : ∀ m ∈ μ.support, ∀ r ∈ (κ m).support, Inv r.2 ∧ L r.2 = L' m ∧ R r.2 = R' m) : Linked Inv L R z ok p p' := by
  intro u u' hu
  calc _ ≤ mean (among (L z)) fun ω => mean (ν ω) fun m => mean (κ m) (u · ω) := mean_mono _ fun ω hω => by
        by_cases k : ok ω
        · rw [ind_pos k, one_mul, el ω (on_passes hl hω) k, mean_bind]
        · rw [ind_neg k, zero_mul]; exact zero_le
    _ = mean μ fun m => mean (among (L' m)) fun ω => mean (κ m) (u · ω) := dl.eq fun m ω => mean (κ m) (u · ω)
    _ ≤ mean μ fun m => mean (among (R' m)) fun ω => mean (κ m) (u' · ω) := mean_mono _ fun m hm => by
        rw [mean_comm (among (L' m)), mean_comm (among (R' m))]
        refine mean_mono _ fun r k => ?_
        obtain ⟨a, b, c⟩ := h m hm r k
        have := hu r a (b ▸ dl.ne m hm) (c ▸ dr.ne m hm)
        rwa [b, c] at this
    _ = mean (among (R z)) fun ω => mean (ν' ω) fun m => mean (κ m) (u' · ω) := (dr.eq fun m ω => mean (κ m) (u' · ω)).symm
    _ = _ := mean_congr _ fun ω hω => by rw [er ω (on_passes hr hω), mean_bind]

theorem Draws.const {K : Ω → Prop} (h : ∃ ω, K ω) (μ : PMF D) : Draws K (fun _ => μ) μ fun _ => K :=
  ⟨fun F => mean_comm _ _ fun ω m => F m ω, fun _ _ => h⟩

theorem Linked.static (hl : ∃ ω, L z ω) (hr : ∃ ω, R z ω)
    (h : ∀ ω ω', L z ω → ok ω → R z ω' → p ω = p' ω' ∧ ∀ r ∈ (p ω).support, Inv r.2 ∧ L r.2 = L z ∧ R r.2 = R z) :
    Linked Inv L R z ok p p' := by
  by_cases k : ∃ ω, L z ω ∧ ok ω
  · obtain ⟨ω₁, a, b⟩ := k
    obtain ⟨ω₂, c⟩ := id hr
    refine Linked.draws hl hr (Draws.const hl (.pure ())) (Draws.const hr (.pure ())) (fun _ => p ω₁)
      (fun ω d e => ?_) (fun ω d => ?_) fun _ _ => (h ω₁ ω₂ a b c).2
    · rw [PMF.pure_bind, (h ω ω₂ d e c).1, (h ω₁ ω₂ a b c).1]
    · rw [PMF.pure_bind, (h ω₁ ω a b d).1]
  · exact Linked.unfair hl fun ω a b => k ⟨ω, a, b⟩

/-- A common first draw. -/
theorem Linked.bind (hl : ∃ ω, L z ω) (hr : ∃ ω, R z ω) (κ : PMF D) {q q' : D → Ω → PMF (A × Z)}
    (el : ∀ ω, L z ω → ok ω → p ω = κ.bind (q · ω)) (er : ∀ ω, R z ω → p' ω = κ.bind (q' · ω))
    (h : ∀ t ∈ κ.support, Linked Inv L R z ok (q t) (q' t)) : Linked Inv L R z ok p p' := by
  intro u u' hu
  calc _ = mean (among (L z)) fun ω => mean κ fun t => ind (ok ω) * mean (q t ω) (u · ω) := mean_congr _ fun ω hω => by
        by_cases k : ok ω
        · rw [el ω (on_passes hl hω) k, mean_bind, mean_mul]
        · simp only [ind_neg k, zero_mul, mean_const]
    _ ≤ mean (among (R z)) fun ω => mean κ fun t => mean (q' t ω) (u' · ω) := by
        rw [mean_comm (among (L z)), mean_comm (among (R z))]
        exact mean_mono _ fun t ht => h t ht u u' hu
    _ = _ := mean_congr _ fun ω hω => by rw [er ω (on_passes hr hω), mean_bind]
end Links

/-- A value of `ω` is shown. -/
theorem Draws.shows {K : Ω → Prop} (h : ∃ ω, K ω) (φ : Ω → D) {μ : PMF D} (law : (among K).map φ = μ) :
    Draws K (fun ω => .pure (φ ω)) μ fun m ω => K ω ∧ φ ω = m := by
  subst law
  refine ⟨fun F => ?_, fun m hm => ?_⟩
  · simp only [mean_pure]; exact mean_on_split h φ F
  · obtain ⟨ω, a, b⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
    exact ⟨ω, on_passes h a, b⟩

section Run
variable {Q α : Type} {Ans : Q → Type}

/-- The mean of `g` over the runs whose calls all meet `ok`. -/
def worth (H : Ω → (c : Q) → Z → PMF (Ans c × Z)) (ok : Ω → Q → Z → Prop) (g : α → ℝ≥0∞) (ω : Ω) : Prog Q Ans α → Z → ℝ≥0∞
  | .ret a, _ => g a
  | .draw p k, z => mean p fun b => worth H ok g ω (k b) z
  | .ask c k, z => ind (ok ω c z) * mean (H ω c z) fun r => worth H ok g ω (k r.1) r.2

theorem linked_run {Inv : Z → Prop} {L R : Z → Ω → Prop} {H H' : Ω → (c : Q) → Z → PMF (Ans c × Z)} {ok : Ω → Q → Z → Prop}
    (step : ∀ c z, Inv z → (∃ ω, L z ω) → (∃ ω, R z ω) →
      Linked Inv L R z (fun ω => ok ω c z) (fun ω => H ω c z) fun ω => H' ω c z)
    (g : α → ℝ≥0∞) (p : Prog Q Ans α) (z : Z) (hz : Inv z) (hl : ∃ ω, L z ω) (hr : ∃ ω, R z ω) :
    mean (among (L z)) (fun ω => worth H ok g ω p z) ≤ mean (among (R z)) fun ω => worth H' (fun _ _ _ => True) g ω p z := by
  induction p generalizing z with
  | ret a => simp only [worth, mean_const, le_refl]
  | draw p k ih =>
    simp only [worth]
    rw [mean_comm (among (L z)), mean_comm (among (R z))]
    exact mean_mono _ fun b _ => ih b z hz hl hr
  | ask c k ih =>
    simp only [worth, ind_pos trivial, one_mul]
    exact step c z hz hl hr (fun r ω => worth H ok g ω (k r.1) r.2) (fun r ω => worth H' (fun _ _ _ => True) g ω (k r.1) r.2)
      fun r a b d => ih r.1 r.2 a b d
end Run

end SeedEngine.Proof.Game.Swap
