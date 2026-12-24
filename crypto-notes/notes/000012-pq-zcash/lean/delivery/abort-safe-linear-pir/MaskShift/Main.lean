import MaskShift.SessionBound
import MaskShift.SmallBiasMask
import Mathlib.Algebra.Field.ZMod
/-! The main bound from the bias; the sum over hybrids; an instance and broken variants. -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace MaskShift
open Law
section
variable {F : Type} [Field F] {G G' M Y Y' Mg S C St A Vw Tr O : Type} [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
  [Fintype G] [Fintype G'] [Fintype M] [Fintype Y] [DecidableEq Y] [Fintype Y'] [Fintype Mg] [Fintype S] [Fintype St] [Fintype A] {ε lam ν : ℝ}
structure Sess.Ok (P : Sess F G G' M Y Y' Mg S C St A Vw Tr O) (ε lam ν : ℝ) : Prop where
  exact : P.Exact ν
  bias : ∀ σ, Bias (P.need σ) P.ρ P.Lm (lam ^ 2)
  one : ∀ c, Hides P.gen ε (P.late.dOne c)
  two : Hides P.gen ε P.late.dTwo
  star : ∀ c, Hides P.gen ε (P.late.dStar c)
/-- The main bound, one session -/
theorem session_safe {P : Sess F G G' M Y Y' Mg S C St A Vw Tr O} (h : P.Ok ε lam ν) : P.Adv ≤ 2 * ε + √(lam ^ 2 + 8 * ε) + 2 * ν ∧
    P.Adv ≤ 2 * ε + √(2 * (P.abort false + ν) * (lam ^ 2 + 8 * ε)) + 2 * ν :=
  have m := fun σ => mask (sq_nonneg lam) (h.bias σ); ⟨Sess.adv1 h.exact (sq_nonneg _) m h.two h.one, Sess.adv2 h.exact (sq_nonneg _) m h.two h.star⟩
/-- The ideal run reads the need only through the value that a pass releases. So a server that treats two needs' values alike cannot tell the needs apart. -/
theorem two_needs {P : Sess F G G' M Y Y' Mg S C St A Vw Tr O} {need : St → Need F G} {out : St → Y → O} (h : P.Ok ε lam ν) (h' : Sess.Ok { P with need := need, out := out } ε lam ν)
    (e : ∀ σ a, P.a3 a (some (out σ (P.tab σ (need σ).f0))) = P.a3 a (some (P.want σ))) :
    |(P.view true).p - (Sess.view { P with need := need, out := out } true).p| ≤ 2 * (2 * ε + √(lam ^ 2 + 8 * ε) + 2 * ν) := by
  have i : Sess.view { P with need := need, out := out } false = P.view false := by
    simp only [Sess.view]; congr 1; funext ω
    show P.a3 _ (if P.pass ω then some (out _ (P.tab _ (need _).f0)) else none) = P.a3 _ (if P.pass ω then some (P.want _) else none)
    split; exact e ..; rfl
  have a := (session_safe h).1; have b := (session_safe h').1
  rw [Sess.Adv] at a b; rw [i] at b; rw [abs_le] at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
/-- The sum over hybrids H 0, ..., H n, where neighbours are the two views of P i. -/
theorem hybrids {n} {P : Fin n → Sess F G G' M Y Y' Mg S C St A Vw Tr O} {H : ℕ → ℝ} (h : ∀ i, (P i).Ok ε lam ν)
    (link : ∀ i, ((P i).view true).p = H i ∧ ((P i).view false).p = H (i + 1)) : |H 0 - H n| ≤ n * (2 * ε + √(lam ^ 2 + 8 * ε) + 2 * ν) ∧
    |H 0 - H n| ≤ n * (2 * ε + 2 * ν) + √(2 * n * (∑ i, (P i).abort false + n * ν) * (lam ^ 2 + 8 * ε)) := by
  have a : |H 0 - H n| ≤ ∑ i, (P i).Adv := by
    rw [← sum_range_sub', ← Fin.sum_univ_eq_sum_range fun i => H i - H (i + 1)]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by rw [Sess.Adv, (link i).1, (link i).2])
  refine ⟨a.trans ((sum_le_sum fun i _ => (session_safe (h i)).1).trans (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])), a.trans ((sum_le_sum fun i _ => (session_safe (h i)).2).trans ?_)⟩
  have b : ∑ i, √(2 * ((P i).abort false + ν) * (lam ^ 2 + 8 * ε)) ≤ √(2 * n * (∑ i, (P i).abort false + n * ν) * (lam ^ 2 + 8 * ε)) := by
    refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
    rw [sum_congr rfl fun i _ => Real.sq_sqrt (by
      have k := h i; have : 0 ≤ ε := (abs_nonneg _).trans k.two
      have : 0 ≤ ν := (le_E _ fun _ => ind_nn _).trans (k.exact.err true); have : 0 ≤ (P i).abort false := le_E _ fun _ => ind_nn _
      positivity), ← sum_mul, ← mul_sum, sum_add_distrib]; simp; ring
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
end
/-! Instance: F_2, tau = id, the reply is a coefficient (honest: 1), the family mixA with J = 1, query 0. The server sends y, then gamma = y delta. -/
abbrev B := ZMod 2
def toy (y : B) : Sess B B B B B B Unit B B Unit Unit Unit Unit B where
  gen := (unif B).map fun r => ((), r, r)
  dec s y := y * s
  ρ := unif B
  Lm r' := LinearMap.mulRight B r'
  Λ μ x := μ * x
  acc _ _ a b := a.2 = a.1 && b.2 = b.1
  a1 _ := .pure ()
  vw := id
  y _ := y
  need _ := ⟨0, ⊥⟩
  out _ := id
  a2 _ v := .pure (y * v.2, v.1, ())
  tr := id
  a3 _ o := .pure o.isSome
  has _ := True
  tab _ := .id
  tab' _ := id
  pred _ v z := z.2.1 = v.1
theorem EB (f : B → ℝ) : (unif B).E f = (f 0 + f 1) / 2 := by rw [E_unif]; exact congrArg₂ _ (Fin.sum_univ_two f) (by simp)
theorem toy_ok (y) : (toy y).Ok 0 √(1 / 2) 0 := by
  have h : ∀ A, Hides (toy y).gen 0 A := fun A => by simp [Hides, toy]
  refine ⟨⟨fun c => E_le _ fun ω => (ind_neg (by simp [toy, Sess.pass, Sess.good])).le, by simp [toy], by simp [toy], by simp [toy, Sess.want]⟩, fun _ z nz _ => ?_, fun _ => h _, h _, fun _ => h _⟩
  rw [Real.sq_sqrt (by norm_num), Pr, show (toy y).ρ = unif B from rfl, EB, ind_neg (p := ∀ μ, z ((toy y).Lm 1 μ) = 0) fun k => nz (LinearMap.ext fun μ => by simpa [toy] using k μ)]
  linarith [ind_le (∀ μ, z ((toy y).Lm 0 μ) = 0)]
theorem toy_gap : (toy 0).Adv = 1 / 4 ∧ (toy 1).abort true ≤ 0 := by
  refine ⟨?_, by simpa using Sess.live (toy_ok 1).exact (t := fun _ => 0) (ec := 0) true (by simp [toy, Pr, ind]) (by simp [toy, Pr, ind])⟩
  have z : ∀ σ (x : ((toy 0).need σ).G0), (x : B) = 0 := fun _ x => (Submodule.mem_bot B).1 x.2
  have o : (1 + 1 : B) = 0 := by decide
  simp only [Sess.Adv, Sess.view, Sess.run, Sess.step3, Law.p, ideal, ite_true, E_bind, E_map, z, E_const]
  simp [Sess.pass, Sess.R, Sess.rb, toy, EB, o]; norm_num
/-! Broken variants lose the game. -/
/-- The toy with no check. The server adds 1 to gamma and is shown the output. -/
def unchecked : Sess B B B B B B Unit B B Unit Unit Unit Unit B :=
  { toy 1 with acc := fun _ _ _ _ => true, a2 := fun _ v => .pure (v.2 + 1, v.1, ()), a3 := fun _ o => .pure (o = some 0) }
theorem unchecked_gap : unchecked.Adv = 1 := by
  have z : ∀ σ (x : (unchecked.need σ).G0), (x : B) = 0 := fun _ x => (Submodule.mem_bot B).1 x.2
  have o : (1 + 1 : B) = 0 := by decide
  simp only [Sess.Adv, Sess.view, Sess.run, Sess.step3, Law.p, ideal, ite_true, E_bind, E_map, z, E_const]
  simp [Sess.pass, Sess.R, Sess.got, Sess.want, unchecked, toy, EB, o]
section
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
/-- The toy over any field with no subspace: delta = f - r, a perfect box and an exact check. The server answers 0, which is right only for the query 0. -/
def unmasked : Sess F F Unit F F Unit Unit F Unit Unit Unit Unit Unit F where
  gen := (unif F).map fun r => ((), r, r)
  dec _ _ := 0
  ρ := .pure ()
  Lm _ := 0
  Λ _ _ := 0
  acc _ _ a _ := a.2 = a.1
  a1 _ := .pure ()
  vw := id
  y := id
  need _ := ⟨0, ⊥⟩
  out _ := id
  a2 _ _ := .pure (0, (), ())
  tr := id
  a3 _ o := .pure o.isSome
  has _ := True
  tab _ := .id
  tab' _ := id
  pred _ _ _ := true
theorem hit_one {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] (a : G) : (unif G).E (fun x => ((decide (a = x)).toNat : ℝ)) = 1 / Fintype.card G := by
  rw [E_unif, sum_eq_single a (fun b _ n => by simp [n.symm]) (by simp)]; simp
theorem unmasked_gap : (unmasked F).Exact 0 ∧ (unmasked F).Adv = 1 - 1 / Fintype.card F := by
  refine ⟨⟨fun c => E_le _ fun ω => (ind_neg (by simp [unmasked, Sess.pass, Sess.good])).le, by simp [unmasked], by simp [unmasked], by simp [unmasked, Sess.want]⟩, ?_⟩
  have z : ∀ σ (x : ((unmasked F).need σ).G0), (x : F) = 0 := fun _ x => (Submodule.mem_bot F).1 x.2
  have e : ∀ r d : F, (0 = r + d) = (-r = d) := fun r d => propext (by rw [neg_eq_iff_add_eq_zero, eq_comm])
  have c : 1 / (Fintype.card F : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast Fintype.card_pos
  have i : ∀ (b : Bool) (x : F), (if b then some x else none).isSome = b := fun b x => by cases b <;> rfl
  simp only [Sess.Adv, Sess.view, Sess.run, Sess.step3, Law.p, ideal, ite_true, E_bind, E_map, z, E_const]
  simp only [unmasked, E_pure, E_map, E_bind, i, Sess.pass, Sess.R, Sess.rb, Bool.false_eq_true, ite_false, add_zero, e, hit_one, E_const]
  simpa using c
end
/-- A box that uploads its mask does not hide it. -/
theorem clear_box {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] {ε} (h : Hides ((unif G).map fun r => (r, r, r)) ε fun m r => .pure (m = r)) : 1 - 1 / Fintype.card G ≤ ε := by
  simp only [Hides, Law.p, E_map, E_pure, hit_one, E_const] at h
  simpa using (le_abs_self _).trans h
end MaskShift
#print axioms MaskShift.two_needs
#print axioms MaskShift.unchecked_gap
#print axioms MaskShift.unmasked_gap
#print axioms MaskShift.clear_box
#print axioms MaskShift.session_safe
#print axioms MaskShift.toy_gap
