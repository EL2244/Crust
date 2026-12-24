import Spec.DsprForms
import Proof.DsprClassical
/-! Kudinov's form of the game, and the classical bound for DM-DSPR. -/
set_option linter.unusedSectionVars false
open Sylvanite Sylvanite.Privacy Sylvanite.Hidden ENNReal Classical Finset
namespace Upgrade.Dspr

section
variable {S T M Y : Type} [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y] (D : Finset M)

theorem game_claims (B : Namer S T M Y) :
    game D B.claims = (bits D B).map fun o => o.bind fun x => if x.1 then none else some (!x.2) := by
  simp only [game, bits, Namer.claims, bind, PMF.map_bind]
  congr 1; funext H; congr 1; funext P
  erw [Comp.run_bind, PMF.bind_bind]
  congr 1; funext ⟨⟨x, b⟩, s⟩
  rw [Comp.run_pure, PMF.pure_bind]
  simp only [pure, PMF.pure_map]
  cases b <;> by_cases h : x ∈ s.targets <;> simp [h]

theorem advantage_eq (B : Namer S T M Y) : advantage D B = max 0 (right D B.claims - wrong D B.claims) := by
  have fin : ∀ o, bits D B o ≠ ⊤ := PMF.apply_ne_top _
  simp only [advantage, right, wrong, game_claims, ← pr_point, Pr_map]
  simp only [Pr_eq_tsum]
  simp [Fintype.sum_option, Fintype.sum_prod_type, toReal_add, fin]

theorem row_classical (B : Namer S T M Y) (q : ℕ) (hD : Fintype.card Y ≤ D.card) (h : B.Cost cost q) :
    advantage D B ≤ (2 * q + 1) / Fintype.card Y := by
  rw [advantage_eq]
  refine max_le (by positivity) ((classical D _ q hD (h.bind (m := 0) fun _ => .pure _ _)).1.trans ?_)
  gcongr; have : (0 : ℝ) ≤ q := by positivity
  linarith

/-- The row for quantum queries follows from the theorem's bound for the attacker that makes the claims. -/
theorem row_quantum {G : Quantum.Reg (S × T × M)} (B : QNamer S T M Y G) (q : ℕ) (h : B.Cost (Quantum.weight 1 cost) q)
    (bound : ∀ A : QAttacker S T M Y G, 32 ≤ Fintype.card Y → A.Cost (Quantum.weight 1 cost) q →
      right D A.den - wrong D A.den ≤ 32 * q ^ 2 / Fintype.card Y) :
    advantage D B.den ≤ 32 * (q + 1) ^ 2 / Fintype.card Y := by
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have q0 : (0 : ℝ) ≤ q := by positivity
  rw [advantage_eq]
  refine max_le (by positivity) ?_
  rcases le_total 32 (Fintype.card Y) with l | l
  · have e : B.den.claims = QAttacker.den (Functor.map (f := Comp _ _) (fun o => if o.2 then none else some o.1) B) := by
      simp only [Namer.claims, QNamer.den, QAttacker.den, Quantum.den, Comp.sim_map]
      simp only [Comp.map_def, Comp.bind_assoc', Comp.pure_bind']
      exact Comp.bind_assoc' _ _ _
    rw [e]
    refine (bound _ l (h.map _)).trans ?_
    gcongr; linarith
  · have := right_add_wrong D B.den.claims
    have w : 0 ≤ wrong D B.den.claims := toReal_nonneg
    have l : (Fintype.card Y : ℝ) ≤ 32 := by exact_mod_cast l
    have : (1 : ℝ) ≤ 32 * (q + 1) ^ 2 / Fintype.card Y := by rw [le_div_iff₀ hN]; nlinarith
    linarith
end

namespace Keys
variable {K M Y : Type} [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y]

theorem ex_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : α ≃ β) (f : β → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype β) f = Ex (PMF.uniformOfFintype α) fun a => f (e a) := by
  simp only [Ex, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact (e.tsum_eq _).symm

/-- With the messages fixed, an attacker is one in the second stage of the game with a single seed. -/
def reduce (msg : K → M) (A : Attacker K M Y) : Dspr.Attacker Unit K M Y :=
  Functor.map (f := Comp _ _) (Option.map fun k => (k, msg k)) <| A.subst fun
    | .inl x => Comp.ask (R := Dspr.Answer Unit Y) (.query ((), x))
    | .inr k => .pure (msg k)

/-- Every key is a target. -/
noncomputable def start (msg : K → M) : State K M := ⟨univ.toList, univ.toList.map fun k => (k, msg k), true⟩

theorem pr_game (A : Attacker K M Y) (E : Option Bool → Prop) :
    Pr (game A) E = Ex (PMF.uniformOfFintype (K → M)) fun msg => Ex (PMF.uniformOfFintype (Unit × K × M → Y)) fun H =>
      chance univ H () (reduce msg A) (start msg) fun o => E (verdict univ H () o) := by
  rw [ex_comm, ex_equiv (Equiv.arrowCongr (Equiv.uniqueProd (K × M) Unit).symm (Equiv.refl Y))]
  simp only [game, bind, pr_bind_ex, chance]
  congr! 4 with H msg
  rw [reduce, Comp.run_map, Comp.run_subst, ← Pr_map (f := verdict univ _ ()), PMF.map_comp]
  rw [show (fun (c : Call K M) (s : State K M) => _) = fun c s => PMF.pure (answer H msg c, s) from ?_, Comp.eval_eq_run,
    PMF.map_comp, Pr_map, pr_eq_ex]
  · congr 1; funext o
    rw [pr_eq_ex]; refine (ex_pure _ _).trans ?_
    cases o <;> simp [verdict, start, Lone]
  · funext c s
    cases c
    · simp only [Comp.run_ask]; rfl
    · rfl

theorem cost_reduce (msg : K → M) {A : Attacker K M Y} {q : ℕ} (h : A.Cost cost q) : (reduce msg A).Cost Dspr.cost q :=
  (h.subst fun c => by cases c; exacts [Comp.Cost.ask _, .pure _ _]).map _

theorem classical (A : Attacker K M Y) (q : ℕ) (hM : Fintype.card Y ≤ Fintype.card M) (h : A.Cost cost q) :
    right A - wrong A ≤ (q + 1) / Fintype.card Y ∧ ((q + 1 : ℝ) ≤ 0.3 * Fintype.card Y → right A ≤ wrong A) := by
  refine gain_le (game A) (d := (univ : Finset M).card) hM ?_
  rw [pr_game, pr_game, ← ex_mul_const]
  refine ex_mono _ fun msg _ => ?_
  have := right_le_run univ () q _ q 0 (fun _ => none) (start msg) (cost_reduce msg h) le_rfl
    ⟨by simp [start], by simp [seen]⟩
  simp only [show ∀ H : Unit × K × M → Y, lay (fun _ => none) H = H from fun _ => rfl] at this
  convert this

end Keys
end Upgrade.Dspr
