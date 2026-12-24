import Graupel.KeyChain.Statement
import Common.Tools.Law
import Common.Tools.Mean
/-! # The hybrid over keys -/
noncomputable section
namespace Graupel.KeyChain
open Classical Common Finset
variable {Q : Type} {R : Q → Type} {O : Type} {M I : ℕ → Type}
  [∀ j, CommRing (M j)] [∀ j, Fintype (M j)] [∀ j, Fintype (I j)] (P : Plan M I O) (E : Env Q R)
  (D : List (Σ j, Rows M I j) → Prog Q R Prop)

/-- True rows under the first keys, and uniform rows after them. -/
def mixed (j n : ℕ) : Prog Q R Prop := do
  let x ← sample (run P j); let r ← sample (blank M I j n); D (x.1 ++ r)

theorem unif_shift {α β : Type} [Fintype α] [AddCommGroup α] (c : α) (f : α → PMF β) :
    (unif α).bind f = (unif α).bind fun a => f (a + c) := by
  conv_lhs => rw [← unif_map_add c]
  rw [PMF.bind_map]; congr 1; funext a; simp [add_comm]

theorem pb {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pp {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl

theorem real_eq (j n : ℕ) : E.law (do
      let a ← sample (unif (I j → M j))
      reduction P j n D a ((fun a (x : O × (I j → M j)) i => a i * P.red j x.1 + x.2 i) a
        (← sample (do let s ← P.key j; let e ← P.err j; pure (s, e) : PMF _)))) = E.law (mixed P D (j + 1) n) := by
  simp only [reduction, mixed, E.law_sample_seq]
  simp only [run, stage, pb, pp, PMF.bind_bind, PMF.pure_bind]
  have h : ∀ F : (I j → M j) → O → (I j → M j) → List (Σ j, Rows M I j) × List O → PMF Prop,
      ((unif (I j → M j)).bind fun a => (P.key j).bind fun s => (P.err j).bind fun e => (run P j).bind fun x => F a s e x) =
      (run P j).bind fun x => (P.key j).bind fun s => (unif (I j → M j)).bind fun a => (P.err j).bind fun e => F a s e x := by
    intro F
    rw [PMF.bind_comm (unif _) (P.key j), PMF.bind_comm (run P j) (P.key j)]
    congr 1; funext s
    rw [PMF.bind_comm (run P j) (unif _)]
    congr 1; funext a
    rw [PMF.bind_comm]
  rw [h]
  congr 1; funext x; congr 1; funext s
  rw [unif_shift (P.mul j x.2)]
  congr 1; funext a; congr 1; funext e; congr 1; funext rest
  congr 2
  simp only [List.append_assoc, List.singleton_append, add_sub_cancel_right]
  congr 4
  funext i
  simp only [Pi.add_apply]; ring

theorem ideal_eq (j n : ℕ) : E.law (do
      let a ← sample (unif (I j → M j))
      reduction P j n D a (← sample (unif (I j → M j)))) = E.law (mixed P D j (n + 1)) := by
  simp only [reduction, mixed, E.law_sample_seq]
  simp only [blank, pb, pp, PMF.bind_bind, PMF.pure_bind, unif_prod, PMF.bind_map]
  have h : ∀ F : (I j → M j) → (I j → M j) → List (Σ j, Rows M I j) × List O → PMF Prop,
      ((unif (I j → M j)).bind fun a => (unif (I j → M j)).bind fun b => (run P j).bind fun x => F a b x) =
      (run P j).bind fun x => (unif (I j → M j)).bind fun a => (unif (I j → M j)).bind fun b => F a b x := by
    intro F
    rw [PMF.bind_comm (run P j) (unif _)]
    congr 1; funext a
    rw [PMF.bind_comm]
  rw [h]
  congr 1; funext x
  rw [unif_shift (P.mul j x.2)]
  congr 1; funext a
  rw [unif_shift (-P.add j x.2)]
  congr 1; funext b
  simp

theorem step (j n : ℕ) : ringLwe P E j (reduction P j n D) = E.Pr (mixed P D (j + 1) n) - E.Pr (mixed P D j (n + 1)) := by
  simp only [ringLwe, lwe, Env.Pr]
  rw [← real_eq, ← ideal_eq]

theorem chain (k : ℕ) : tableAdv P E k D = ∑ j ∈ range k, ringLwe P E j (reduction P j (k - 1 - j) D) := by
  have h : ∀ j ∈ range k, ringLwe P E j (reduction P j (k - 1 - j) D) =
      E.Pr (mixed P D (j + 1) (k - (j + 1))) - E.Pr (mixed P D j (k - j)) := by
    intro j hj
    have hj := mem_range.1 hj
    rw [step, show k - 1 - j + 1 = k - j by omega, show k - 1 - j = k - (j + 1) by omega]
  rw [sum_congr rfl h, sum_range_sub (fun j => E.Pr (mixed P D j (k - j)))]
  simp only [tableAdv, mixed, Env.Pr, E.law_sample_seq, Nat.sub_self, Nat.sub_zero]
  simp [run, blank, pp]
end Graupel.KeyChain
