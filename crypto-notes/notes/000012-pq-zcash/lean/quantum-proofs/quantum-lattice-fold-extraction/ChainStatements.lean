import LatticeFold.DigestChain
/-! The statements on digest chains. The chain and the hybrid adversaries are defined in LatticeFold/DigestChain.lean. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F K Mv Bt Pi Nu Dg : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K]
  [Fintype Mv] [Fintype Bt] [Fintype Pi] [Fintype Nu]

/-- The gap for full preimages is at most the sum of the gaps of three adversaries, against h and the two levels. -/
theorem digest_chain {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)] [∀ κ, InnerProductSpace ℂ (G κ)]
    [∀ κ, FiniteDimensional ℂ (G κ)] (wK : K → ℝ) (c : K → Chain Mv Bt Pi Nu Dg) {g : ∀ κ, Game E (G κ) (Mv × Bt × Nu) Dg}
    (hg : ∀ κ, Fair (g κ)) (ψ : E) :
    (∀ κ, Fair ((c κ).toHash (g κ)) ∧ Fair ((c κ).toSecond (g κ)) ∧ Fair ((c κ).toFirst (g κ))) ∧
    gap wK (fun κ => (c κ).valid) g ψ ≤ gap wK (fun κ => (c κ).hash) (fun κ => (c κ).toHash (g κ)) ψ
      + gap wK (fun κ => (c κ).second) (fun κ => (c κ).toSecond (g κ)) ψ
      + gap wK (fun κ => (c κ).first) (fun κ => (c κ).toFirst (g κ)) ψ := by
  refine ⟨fun κ => ⟨hybrid_fair (hg κ) _ _ _, hybrid_fair (hg κ) _ _ _, hybrid_fair (hg κ) _ _ _⟩, ?_⟩
  simp only [gap, mean, fun κ => (c κ).split (hg κ) ψ, mul_add, sum_add_distrib]
  exact abs_add_three _ _ _

/-- Collisions. The finder φ names one of two rounds (with the chains c κ r, which share the second level), a digest
and two full preimages. It wins at most as often as it collides under h, plus twice the gaps of the adversaries that
submit its pair for the second level and for the first level of each round. -/
theorem chain_collisions {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (c : K → Bool → Chain Mv Bt Pi Nu Dg)
    (V₂ : K → Pi → Bt → Prop) (h₂ : ∀ κ r, (c κ r).second = V₂ κ)
    (φ : K → Prog E ℂ (Bool × Dg × (Mv × Bt × Nu) × (Mv × Bt × Nu))) (ψ : E) :
    mean wK (fun κ => (φ κ).pr (fun t => Clash (c κ t.1).valid t.2) ψ)
      ≤ mean wK (fun κ => (φ κ).pr (fun t => Clash (c κ t.1).hash (t.2.1, (c κ t.1).top t.2.2.1, (c κ t.1).top t.2.2.2)) ψ)
        + 2 * (gap wK V₂ (fun κ => clashGame (V₂ κ)
            (readAs (φ κ) fun t => ((c κ t.1).short t.2.2.1.2.1, t.2.2.1.2.1, t.2.2.2.2.1))) ψ
          + ∑ r, gap wK (fun κ => (c κ r).first) (fun κ => clashGame (c κ r).first
            (readAs (φ κ) fun t => (t.2.2.1.2.1, t.2.2.1.1, t.2.2.2.1))) ψ) := by
  have key : ∀ κ (t : Bool × Dg × (Mv × Bt × Nu) × (Mv × Bt × Nu)), Clash (c κ t.1).valid t.2 →
      Clash (c κ t.1).hash (t.2.1, (c κ t.1).top t.2.2.1, (c κ t.1).top t.2.2.2) ∨
      Clash (V₂ κ) ((c κ t.1).short t.2.2.1.2.1, t.2.2.1.2.1, t.2.2.2.2.1) ∨
      Clash (c κ true).first (t.2.2.1.2.1, t.2.2.1.1, t.2.2.2.1) ∨
      Clash (c κ false).first (t.2.2.1.2.1, t.2.2.1.1, t.2.2.2.1) := by
    rintro κ ⟨r, d, M, M'⟩ ⟨ne, v, v'⟩
    by_cases a : (c κ r).top M = (c κ r).top M'; swap
    · exact .inl ⟨a, v.2.2, v'.2.2⟩
    simp only [Chain.top, Prod.mk.injEq] at a
    by_cases b : M.2.1 = M'.2.1
    · have : Clash (c κ r).first (M.2.1, M.1, M'.1) :=
        ⟨fun e => ne (Prod.ext e (Prod.ext b a.2)), v.1, by simpa only [b] using v'.1⟩
      cases r; exacts [.inr (.inr (.inr this)), .inr (.inr (.inl this))]
    · exact .inr (.inl ⟨b, h₂ κ r ▸ v.2.1, by simpa only [a.1, h₂] using v'.2.1⟩)
  rw [mul_add, mul_sum, ← clash_mean k0]
  simp only [← clash_mean k0, mean, Fintype.sum_bool, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ?_ (k0 κ)
  simp only [Prog.pr, Prog.ex, readAs]
  refine le_of_le_of_eq (sum_le_sum fun k _ => ?_) (sum_add_distrib.trans (congrArg _
    (sum_add_distrib.trans (congrArg _ sum_add_distrib))))
  exact ite_four (sq_nonneg _) (key κ _)

/-- The adversaries in that bound are fair if the finder is a quantum process. -/
theorem chain_finders_fair {α Lb X : Type} [Fintype X] (V : Lb → X → Prop) {φ : Prog E ℂ α} (h : ∀ ψ, φ.wt ψ ≤ ‖ψ‖ ^ 2)
    (f : α → Lb × X × X) : Fair (clashGame V (readAs φ f)) := clash_fair V h

/-- The chain in which only h, the second level or the first level accepts two values (i = 0, 1, 2). -/
def loose (i : Fin 3) : Chain Bool Bool Unit Bool Unit :=
  ⟨fun _ => (), fun _ m => i = 2 ∨ m = false, fun _ b => i = 1 ∨ b = false, fun _ y => i = 0 ∨ y.2 = false⟩
/-- No term can be dropped: for each map there is a chain with a fair adversary of gap 1/2, while every adversary
against the other two maps has gap 0. -/
theorem chain_terms_needed (i : Fin 3) :
    (∃ g : Game ℂ (Reg (Bool × Bool × Bool) ℂ) _ _, Fair g ∧
      gap (fun _ : Unit => 1) (fun _ => (loose i).valid) (fun _ => g) (1 : ℂ) = 1 / 2) ∧
    (i ≠ 0 → ∀ (g : Unit → Game E F _ _) ψ, gap (fun _ => 1) (fun _ => (loose i).hash) g ψ = 0) ∧
    (i ≠ 1 → ∀ (g : Unit → Game E F _ _) ψ, gap (fun _ => 1) (fun _ => (loose i).second) g ψ = 0) ∧
    (i ≠ 2 → ∀ (g : Unit → Game E F _ _) ψ, gap (fun _ => 1) (fun _ => (loose i).first) g ψ = 0) := by
  refine ⟨⟨_, pair_wins _ () (a := (false, false, false)) (b := (decide (i = 2), decide (i = 1), decide (i = 0))) ?_ ?_ ?_⟩,
    fun h => gap_unique fun _ _ m m' a b => Prod.ext rfl ((a.resolve_left h).trans (b.resolve_left h).symm),
    fun h => gap_unique fun _ _ m m' a b => (a.resolve_left h).trans (b.resolve_left h).symm,
    fun h => gap_unique fun _ _ m m' a b => (a.resolve_left h).trans (b.resolve_left h).symm⟩ <;>
  fin_cases i <;> simp [loose, Chain.valid, Chain.top]
end LatticeFold
