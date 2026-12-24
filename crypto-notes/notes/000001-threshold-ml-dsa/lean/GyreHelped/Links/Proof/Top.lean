import GyreHelped.Links.Proof.Flatten
import GyreHelped.Links.Proof.Keeps
import GyreHelped.Links.Proof.Kem
import GyreHelped.Links.Proof.Tools
/-! # From the steps to the claims -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped BigOperators ENNReal
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- Each cell of the deep tables holds a value of a finite type. -/
theorem deep_countable (x : Deep p L κ) : Countable x.Out := by
  rcases x with (x | x | x) | x <;> cases x <;> infer_instance

theorem mean_split {α : Type} (l : PMF α) (A B : α → Prop) :
    mean l (fun y => ind (A y ∨ B y)) ≤ mean l (fun y => ind (A y ∧ ¬ B y)) + mean l fun y => ind (B y) :=
  (mean_ind_mono l (E' := fun y => (A y ∧ ¬ B y) ∨ B y) fun _ _ h => by tauto).trans (mean_ind_or_le _ _ _)
/-- On the deep tables, a bound for whole tables gives one for game A. -/
theorem far_le (h₄ : Blocks) {α β : Type} (c : Prog (Far p L κ) Far.Out α) (c' : Table p L → Below p L κ β) (φ : α → ℝ≥0∞)
    (φ' : Table p L → β → ℝ≥0∞) (h : ∀ ω g, mean (fixed g (c.via (down ω))) φ ≤ mean (fixed g (c' ω)) (φ' ω)) :
    mean (lazy Far.law c fun _ => none) φ ≤ mean (unif (Table p L)) fun ω => mean (lazy Deep.law (c' ω) fun _ => none) (φ' ω) := by
  rw [h₄ p L κ α c, mean_bind]
  have := deep_countable (p := p) (L := L) (κ := κ)
  exact mean_mono _ fun ω _ => lazy_le_of_fixed Deep.law (c.via (down ω)) (c' ω) φ (φ' ω) (h ω)
theorem real_bound {α : Type} (l : PMF α) {f g : α → ℝ≥0∞} {b : ℝ} (Q : ℕ) (h1 : ∀ a, g a ≤ 1)
    (h : ∀ a, f a ≤ g a + (Q : ℝ≥0∞) ^ 2 / 2 ^ 512) (hb : (mean l g).toReal ≤ b) : (mean l f).toReal ≤ b + (Q : ℝ) ^ 2 / 2 ^ 512 := by
  refine le_trans ?_ (add_le_add hb le_rfl)
  refine toReal_le_add_ofReal (mean_ne_top _ h1) (by positivity) ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ← mean_add_const]
  exact mean_mono _ fun a _ => h a
theorem mimics_of (h₁ : Flattens) (h₂ : Relabels) (h₃ : Rare) (h₄ : Blocks) (h₅ : Follows) (h₆ : Lifts) (h₇ : Keeps) : Mimics :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc => by
  refine ⟨?_, h₇ p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc⟩
  refine (h₁ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc).trans_le ?_
  refine real_bound _ Q (fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) (fun z => ?_)
    (h₆ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc)
  have e₂ := h₂ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  have e₃ := h₃ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  have e₅ := h₅ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  dsimp only at e₂ e₃ e₅ ⊢
  generalize run₂ cap H E sl 𝒜 = c₂, runA cap H E sl 𝒜 = cA, runI cap H E sl 𝒜 = cI, Wins H E count n = W,
    IdealWins H E count n = W' at e₂ e₃ e₅ ⊢
  refine (e₂ z fun y => W y.1.1 y.1.2 ∨ y.2.Clash).trans ?_
  refine (mean_split (lazy Far.law (cA z) fun _ => none) (fun y => W y.1.1 y.1.2 ∨ y.2.1.Clash) fun y => y.2.2.bad).trans
    (add_le_add ?_ (e₃ z))
  exact far_le h₄ (cA z) (cI z) _ (fun ω y => ind (W' ω y.1.1 y.2.2)) (e₅ z)

section Counts
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (count n : ℕ) (𝒜 : Adversary p L κ)
/-- The game makes the calls of the links that the parties' code makes. -/
theorem game_calls {o : (net p L).Ask κ → Bool} {oc : Call p L κ → Bool} (h : ∀ x, o x → oc (.inl x)) {keys} {m : ℕ}
    (hs : (served cap H E sl 𝒜 keys).Calls oc m) : (game cap H E sl count n 𝒜 keys).Calls o m := by
  simp only [game, accepts_fixed, pure_bind]
  refine calls_after (calls_aside _ ?_) fun _ => trivial
  have := Prog.Calls.via (o' := Sum.elim o fun _ => false) (g := wired) (k := 1) (fun x => ?_) hs
  · rwa [one_mul] at this
  · rw [one_mul]
    rcases x with x | x | x
    · refine (Prog.Calls.call _).mono ?_
      have := h x
      cases e : o x <;> simp_all
    · exact .call_zero rfl _
    · trivial
end Counts

theorem linked_of (h₁ : Kem.Provides) (h₂ : Hides) (h₃ : Mimics) : Linked :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc => by
  obtain ⟨e₃, b⟩ := h₃ p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  refine ⟨?_, b⟩
  have e₁ := h₁ κ _ _ (net p L).host (Net.onKem cap.runs (game cap.n H E sl count n 𝒜))
  have e₂ := h₂ (net p L) κ (game cap.n H E sl count n 𝒜) cap.runs Q Nn (image_subset_image (filter_subset _ _))
    (fun keys => game_calls _ _ _ _ _ _ _ (fun x hx => by cases x <;> first | rfl | cases hx) (hc keys).1)
    fun keys a => game_calls _ _ _ _ _ _ _ (fun _ hx => hx) ((hc keys).2.1 a)
  rw [terms]
  linarith
theorem unforgeable_of (h : Linked) (e : Engine.Unforgeable) : Unforgeable :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp => by
  obtain ⟨h₁, h₂⟩ := h p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  exact h₁.trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl h₂ hp) le_rfl)
theorem unforgeable65_of (h : Linked) (e : Engine.Unforgeable65) : Unforgeable65 :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp => by
  obtain ⟨h₁, h₂⟩ := h p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  exact h₁.trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl h₂ hp) le_rfl)
theorem asks_of (h : Keeps) (e : Engine.Asks) : Asks := by
  intro p L sl κ cap H E 𝒜 g n Q Nn Qc QG Qb Rk passes ok hl hc
  have b := h p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc
  generalize simulator cap H E sl 𝒜 = S at b ⊢
  exact e p L sl H E S n Qc QG Qb Rk passes g ok hl b
end GyreHelped.Links
