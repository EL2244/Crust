import OracleKit.Static
/-! The classical forms of K1, K2 and K3a. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]


omit [Inhabited M] [Inhabited C] in
theorem point_next {O H' : X → Y} {o : Op X Y M C n T} {v : St Y M n T → ℂ}
    (h : ∀ V h, o = .act V h → ∀ c, ∃ σ : Equiv.Perm (M × (Fin n → Y)), ∀ v, V c *ᵥ v = v ∘ σ)
    (one : ∀ w w', v w ≠ 0 → v w' ≠ 0 → w = w') (e : o.Out) :
    ∀ w w', o.kraus O H' e v w ≠ 0 → o.kraus O H' e v w' ≠ 0 → w = w' := by
  have sub : ∀ u : St Y M n T → ℂ, (∀ w, u w ≠ 0 → v w ≠ 0) → ∀ w w', u w ≠ 0 → u w' ≠ 0 → w = w' :=
    fun u k w w' a b => one w w' (k w a) (k w' b)
  have ct : ∀ (P : St Y M n T → Prop) w, cut P v w ≠ 0 → v w ≠ 0 := fun P w a z => a (by simp [cut, z])
  cases o with
  | act V u =>
    rintro ⟨c, w⟩ ⟨c', w'⟩ a b
    choose σ hσ using h V u rfl
    simp only [Op.kraus, hσ, Function.comp] at a b
    obtain ⟨rfl, k⟩ := Prod.ext_iff.1 (one _ _ a b)
    rw [(σ c).injective k]
  | round inp =>
    cases e
    · exact sub _ (ct _)
    rintro ⟨c, m, η⟩ ⟨c', m', η'⟩ a b
    simp only [Op.kraus, query] at a b
    split_ifs at a b with k k'
    · have := one _ _ a b
      simp only [Prod.mk.injEq, Fin.mk.injEq] at this
      obtain ⟨e1, rfl, e2⟩ := this
      exact Prod.ext (Fin.ext (by dsimp only at *; omega)) (Prod.ext rfl (funext fun j => sub_left_injective (congrFun e2 j)))
    all_goals contradiction
  | read => exact sub _ (ct _)
  | coin => exact sub _ fun w => right_ne_zero_of_mul
  | call => exact sub _ fun w a z => a (by simp only [Op.kraus]; split_ifs <;> simp [z])
  | _ => exact one

/-- The two worlds agree until an input lies in S. -/
theorem classic_fixed (P : Prog X Y M C n T) (cl : P.Classic) {HL HR : X → Y} (H' : X → Y) {S : Finset X}
    (agree : ∀ x ∉ S, HL x = HR x) (E : C → St Y M n T → Prop) : P.pr HR H' E ≤ P.pr HL H' E + P.hits HR H' S := by
  have := Prog.sum_le (f := fun _ _ => 0) (g := fun c => wt (E c.lab) (c.ψ HR H'))
    (f' := fun c o => wt (o.Hits S) (c.ψ HR H')) (g' := fun c => wt (E c.lab) (c.ψ HL H'))
    (fun c => ∀ w w', c.ψ HR H' w ≠ 0 → c.ψ HR H' w' ≠ 0 → w = w')
    (fun c => if c.ψ HL H' = c.ψ HR H' then 0 else nm (c.ψ HR H') ^ 2) (fun c o e a r => point_next a r e)
    (fun c _ => by
      split_ifs with k
      · simp [k]
      · rw [wt_eq]
        exact (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2).trans (le_add_of_nonneg_left (wt_nonneg _ _)))
    (fun c o _ r => ?_) P .start cl fun w w' a b => by
      simp only [Cfg.start, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at a b; rw [a, b]
  · rw [if_pos (by rfl), add_zero] at this
    simpa [Prog.pr, Prog.hits, Prog.leaves, Prog.nodes, ← Prog.sum_add] using this
  have all : ∑ e, (if (c.next o e).ψ HL H' = (c.next o e).ψ HR H' then 0 else nm ((c.next o e).ψ HR H') ^ 2)
      ≤ nm (c.ψ HR H') ^ 2 :=
    (sum_le_sum fun e _ => by split_ifs; exacts [sq_nonneg _, le_rfl]).trans_eq (kraus_iso _ _ o _)
  have w0 := wt_nonneg (o.Hits S) (c.ψ HR H')
  rw [zero_add]
  split_ifs with k
  swap; · linarith
  by_cases hit : ∃ w, c.ψ HR H' w ≠ 0 ∧ o.Hits S w
  · obtain ⟨w, z, a⟩ := hit
    rw [wt_eq, cut_of_on fun w' z' => r w w' z z' ▸ a, add_zero]; exact all
  refine le_trans (le_of_eq (sum_eq_zero fun e _ => if_pos ?_)) (by linarith)
  simp only [Cfg.next, k]
  cases o with
  | round inp =>
    cases e
    · rfl
    funext w
    simp only [Op.kraus, query]
    split_ifs with a
    swap; · rfl
    by_cases s : ∃ j, ∃ x ∈ S, inp w.2.1 j = some x
    · have : ∀ η, c.ψ HR H' (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η) = 0 := fun η =>
        by_contra fun z => hit ⟨_, z, by simp only [Fits]; omega, s⟩
      rw [this, this]
    · congr 3
      funext j
      cases a : inp w.2.1 j with
      | none => rfl
      | some x => simp only [Option.elim, merge, agree x fun m => s ⟨j, x, m, a⟩]
  | _ => rfl

theorem pr_not (P : Prog X Y M C n T) (H H' : X → Y) (E : C → St Y M n T → Prop) :
    P.pr H H' (fun l w => ¬ E l w) = 1 - P.pr H H' E := by
  rw [← P.pr_true H H', eq_sub_iff_add_eq]
  simp only [Prog.pr, Prog.leaves, ← Prog.sum_add, add_zero]
  congr 1; funext c
  simp only [wt, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases k : E c.lab w <;> simp [k]

theorem k1_classic {Ω : Type} [Fintype Ω] (μ : Dist Ω) (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (cl : ∀ ω, (P ω).Classic) (E : Ω → C → St Y M n T → Prop) :
    |(μ.mean fun ω => (P ω).pr (HL ω) (H' ω) (E ω)) - μ.mean fun ω => (P ω).pr (HR ω) (H' ω) (E ω)|
      ≤ μ.mean fun ω => (P ω).hits (HR ω) (H' ω) (S ω) := by
  simp only [Dist.mean, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (μ.nonneg ω)]
  have a := classic_fixed _ (cl ω) (H' ω) (agree ω) (E ω)
  have b := classic_fixed _ (cl ω) (H' ω) (agree ω) fun l w => ¬ E ω l w
  rw [pr_not, pr_not] at b
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (μ.nonneg ω)

theorem k2_classic {Z : Type} [Fintype Z] (μ : Dist Z) (P : Z → Prog X Y M C n T) (H' : Z → X → Y) {g : ℕ}
    (cl : ∀ a, (P a).Classic) (Tg : Z → X → Y → Prop) (e : Z → ℝ) (e0 : ∀ a, 0 ≤ e a) (thin : ∀ a x, Thin (Tg a x) (e a))
    (out : Z → C → St Y M n T → Fin g → X) :
    (μ.mean fun a => 𝔼 H, (P a).pr H (H' a) fun l w => ∃ i, Tg a (out a l w i) (H (out a l w i))) ≤ (T + g) * μ.mean e := by
  obtain ⟨ν, marg, hid⟩ := search_coupling μ Tg e e0 thin
  let S : Z × (X → Y) × (X → Y) → Finset X := fun ω => {x | Tg ω.1 x (ω.2.1 x) ∨ ω.2.1 x ≠ ω.2.2 x}
  let z : Z × (X → Y) × (X → Y) → Z × (X → Y) := fun ω => (ω.1, ω.2.2)
  have me : (ν.mean fun ω => e ω.1) = μ.mean e := by simpa using marg fun a _ => e a
  have d := (abs_le.1 (k1_classic ν (fun ω => P ω.1) (·.2.1) (·.2.2) (fun ω => H' ω.1) S (fun ω x k => by
    by_contra ne; exact k (by simp [S, ne])) (fun ω => cl ω.1) fun ω l w => ∃ i, out ω.1 l w i ∈ S ω)).2
  have al := k1_alpha ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) (fun b => e0 b.1) hid
  have ou := k1_out ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) hid fun b => out b.1
  simp only [z, me] at al ou
  rw [← marg]
  refine le_trans (b := ν.mean fun ω => (P ω.1).pr ω.2.1 (H' ω.1) fun l w => ∃ i, out ω.1 l w i ∈ S ω) (sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (pr_mono _ _ _ fun l w ⟨i, k⟩ => ⟨i, by simp [S, k]⟩) (ν.nonneg ω)) (by linarith)

theorem k3a_classic {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] {U : ℕ} (row : K × Ms ↪ X)
    (P : (Fin U → Ms → Y) → Prog X Y M C n T) (G : (Fin U → Ms → Y) → X → Y) (cl : ∀ f, (P f).Classic)
    (E : (Fin U → K) → (X → Y) → C → St Y M n T → Prop) :
    |(𝔼 k, 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E k H)) -
      𝔼 k, 𝔼 H, 𝔼 H', (P (rows row k H')).pr H (G (rows row k H')) (E k (merge (rowSet row k) H' H))|
      ≤ T * U / Fintype.card K := by
  let Ω := (Fin U → K) × (X → Y) × (X → Y)
  let z : Ω → (Fin U → Ms → Y) × (X → Y) := fun ω => (rows row ω.1 ω.2.2, ω.2.1)
  let m : Ω → X → Y := fun ω => merge (rowSet row ω.1) ω.2.2 ω.2.1
  have d := k1_classic (unif Ω) (fun ω => P (z ω).1) m (·.2.1) (fun ω => G (z ω).1) (fun ω => rowSet row ω.1)
    (fun ω x k => if_neg k) (fun ω => cl _) fun ω => E ω.1 (m ω)
  have al := k1_alpha (unif Ω) z (fun b => P b.1) (·.2) (fun b => G b.1) (fun ω => rowSet row ω.1)
    (fun _ => U / Fintype.card K) (fun _ => by positivity) (rows_hidden row)
  rw [unif_mean fun _ => (U : ℝ) / Fintype.card K, Fintype.expect_const, ← mul_div_assoc] at al
  rw [rows_real row fun k f H => (P f).pr H (G f) (E k H),
    unif_three fun k H H' => (P (rows row k H')).pr H (G (rows row k H')) (E k (merge (rowSet row k) H' H))] at d
  exact d.trans al

end OracleKit
