import OracleKit.Lazy
import OracleKit.Compressed
/-! The classical form of K4c. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

omit [AddCommGroup Y] in
/-- Cells outside a set that the outcome determines may be drawn afresh. -/
theorem redraw [Nonempty Y] (Λ : (X → Y) → Finset X) (h : ∀ H G, Λ (merge (Λ H) H G) = Λ H) (f : (X → Y) → ℝ) :
    𝔼 H, f H = 𝔼 H, 𝔼 G, f (merge (Λ H) H G) := by
  let e : (X → Y) × (X → Y) ≃ (X → Y) × (X → Y) := Function.Involutive.toPerm
    (fun q => (merge (Λ q.1) q.1 q.2, merge (Λ q.1) q.2 q.1)) fun q => by
      ext x <;> simp only [h] <;> simp only [merge] <;> split_ifs <;> rfl
  rw [← expect_product', univ_product_univ, Fintype.expect_equiv e (fun q => f (merge (Λ q.1) q.1 q.2)) (fun q => f q.1)
    fun _ => rfl, ← univ_product_univ, expect_product]
  simp

section fresh
variable {B : DB X Y → Prop} {δ : ℕ → ℝ}
  (flip : ∀ s Γ x, Γ x = none → entries Γ < s → s ≤ T → ¬ B Γ → Thin (Flips B Γ x) (δ s)) (δ0 : ∀ s, 0 ≤ δ s)
include flip δ0
/-- New inputs get uniform answers, one at a time. -/
theorem fresh_answers (L : Finset X) (H : X → Y) (A : Finset X) : #(L ∪ A) ≤ T →
    𝔼 G, (if B (listed (L ∪ A) (merge L H G)) then 1 else 0 : ℝ)
      ≤ (if B (listed L H) then 1 else 0) + ∑ s ∈ Ioc #L #(L ∪ A), δ s := by
  induction A using Finset.induction_on with
  | empty =>
    intro _
    have : ∀ G, listed L (merge L H G) = listed L H := fun G => funext fun x => by
      simp only [listed, merge]; split_ifs <;> rfl
    simp [this]
  | insert x A _ ih =>
    intro le
    rw [union_insert] at le ⊢
    by_cases m : x ∈ L ∪ A
    · rw [insert_eq_of_mem m] at le ⊢; exact ih le
    rw [card_insert_of_notMem m] at le ⊢
    rw [sum_Ioc_succ_top (card_le_card subset_union_left), ← add_assoc, ← merge_mean {x}]
    refine le_trans (expect_le_expect fun G _ => ?_) ((expect_add_distrib _ _ _).le.trans
      (add_le_add (ih (by omega)) (Fintype.expect_const _).le))
    set Γ := listed (L ∪ A) (merge L H G) with hΓ
    have xL : x ∉ L := fun k => m (mem_union_left _ k)
    have e : ∀ G', listed (insert x (L ∪ A)) (merge L H (merge {x} G' G)) = Function.update Γ x (some (G' x)) := fun G' =>
      funext fun z => by
        by_cases k : z = x
        · simp [k, listed, merge, xL]
        · simp [k, listed, merge, hΓ]
    have n : Γ x = none := if_neg m
    simp only [e]
    refine ((restrict_mean (fun _ : Unit => x) (fun _ _ _ => rfl)
      fun g => if B (Function.update Γ x (some (g ()))) then (1 : ℝ) else 0).trans
      (Fintype.expect_equiv (Equiv.funUnique _ _) _ (fun y => if B (Function.update Γ x (some y)) then (1 : ℝ) else 0)
        fun _ => rfl)).le.trans ?_
    split_ifs with b
    · exact (expect_le univ_nonempty fun _ _ => by split_ifs <;> simp).trans (le_add_of_nonneg_right (δ0 _))
    have t := (flip _ Γ x n (Nat.lt_succ_of_le (card_le_card fun z => by
      by_cases k : z ∈ L ∪ A <;> simp [hΓ, listed, k, -mem_union])) le b).mono (J' := fun y => B (Function.update Γ x (some y)))
      fun y a k => b (by have := k.1 a; rwa [← n, Function.update_eq_self] at this)
    rw [zero_add, expect_eq_sum_div_card, sum_boole, card_univ, div_le_iff₀ card_pos']
    unfold Thin at t
    convert t
end fresh

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y) (Bad : C → DB X Y → Prop)
theorem k4c_classic (cl : P.Classic) (start : ¬ Bad default fun _ => none) (δ : ℕ → ℝ) (δ0 : ∀ s, 0 ≤ δ s)
    (flip : ∀ s l Γ x, Γ x = none → entries Γ < s → s ≤ T → ¬ Bad l Γ → Thin (Flips (Bad l) Γ x) (δ s)) :
    P.badList H' Bad ≤ P.etaList H' Bad + ∑ s ∈ Icc 1 T, δ s := by
  have := Prog.sumL_le (f := fun _ _ _ => 𝔼 _ : X → Y, 0)
    (g := fun c L => 𝔼 H, wt (fun _ => Bad c.lab (listed (L H H') H)) (c.ψ H H'))
    (f' := fun c L o => 𝔼 H, wt (fun _ => ¬ Bad c.lab (listed (L H H') H) ∧ ∃ l, o = .note l ∧ Bad l (listed (L H H') H)) (c.ψ H H'))
    (g' := fun _ _ => 𝔼 _ : X → Y, 0) Lazy
    (fun c L => 𝔼 H, ((if Bad c.lab (listed (L H H') H) then 1 else 0) + ∑ s ∈ Ioc #(L H H') T, δ s) * nm (c.ψ H H') ^ 2)
    (fun c L o e a r => r.next a e) (fun c L r => ?_) (fun c L o a r => ?_) P .start _ cl lazy_start
  · rw [Prog.sumL_expect, Prog.sumL_expect] at this
    refine this.trans (add_le_add le_rfl (le_of_eq ?_))
    have m : ∀ H, nm ((Cfg.start : Cfg X Y M C n T).ψ H H') ^ 2 = 1 := fun H => by
      simpa [Prog.pr, Prog.leaves, Prog.sum, wt, nm_sq] using (Prog.stop : Prog X Y M C n T).pr_true H H'
    have b : ∀ H, ¬ Bad (Cfg.start : Cfg X Y M C n T).lab (listed ∅ H) := fun H => start
    simp only [m, b, if_false, zero_add, mul_one, card_empty, Fintype.expect_const]
    rfl
  · rw [← expect_add_distrib]
    refine expect_le_expect fun H _ => ?_
    have := mul_nonneg (sum_nonneg fun s (_ : s ∈ Ioc #(L H H') T) => δ0 s) (sq_nonneg (nm (c.ψ H H')))
    rw [wt_const, add_mul]; split_ifs <;> linarith
  obtain ⟨l, hl, nl⟩ : ∃ l, (∀ e, (c.next o e).lab = l) ∧ (l = c.lab ∨ o = .note l) := by
    cases o <;> first | exact ⟨_, fun _ => rfl, Or.inl rfl⟩ | exact ⟨_, fun _ => rfl, Or.inr rfl⟩
  have iso : ∀ H, ∑ e, nm ((c.next o e).ψ H H') ^ 2 = nm (c.ψ H H') ^ 2 := fun H => kraus_iso _ _ o _
  simp only [hl, ← expect_sum_comm, ← mul_sum, iso, Fintype.expect_const, zero_add, ← expect_add_distrib]
  rcases nl with rfl | rfl
  swap
  · refine expect_le_expect fun H _ => ?_
    have : L.next c (.note l) H H' = L H H' := by simp [Log.next, Op.Hits]
    have n := sq_nonneg (nm (c.ψ H H'))
    simp only [this, wt_const, add_mul, Op.note.injEq, exists_eq_left']
    by_cases a : Bad c.lab (listed (L H H') H) <;> by_cases b : Bad l (listed (L H H') H) <;> simp [a, b, n]
  let Λ : (X → Y) → Finset X := fun H => if c.ψ H H' = 0 then univ else L H H'
  have hΛ : ∀ H G, Λ (merge (Λ H) H G) = Λ H := fun H G => by
    by_cases z : c.ψ H H' = 0
    · rw [show merge (Λ H) H G = H from funext fun x => by simp [merge, Λ, z]]
    · obtain ⟨s, t⟩ := r.fst H H' (merge (L H H') H G) z fun x m => if_pos m
      simp only [Λ, z, if_false, s, t]
  rw [redraw Λ hΛ]
  refine expect_le_expect fun H _ => le_trans ?_ (le_add_of_nonneg_left (wt_nonneg _ _))
  by_cases z : c.ψ H H' = 0
  · have : ∀ G, merge (Λ H) H G = H := fun G => funext fun x => by simp [merge, Λ, z]
    simp [this, z, nm_zero]
  have k := fun G => r.fst H H' (merge (L H H') H G) z fun x m => if_pos m
  have le : #(L.next c o H H') ≤ T := by
    obtain ⟨w, ne⟩ := Function.ne_iff.1 z
    rcases r.grow (o := o) H H' ne with e | ⟨inp, -, f, e⟩
    exacts [e ▸ r.le z, e.trans f]
  have nx : ∀ G, L.next c o (merge (L H H') H G) H' = L.next c o H H' := fun G => by simp only [Log.next, (k G).1, (k G).2]
  simp only [Λ, z, if_false, nx, fun G => (k G).1, ← expect_mul, expect_add_distrib, Fintype.expect_const]
  refine mul_le_mul_of_nonneg_right ((add_le_add (fresh_answers (flip · c.lab) δ0 _ H _ le) le_rfl).trans_eq ?_) (sq_nonneg _)
  rw [add_assoc]
  exact congrArg _ (sum_Ioc_consecutive _ (card_le_card subset_union_left) le)

theorem collision_classic (cl : P.Classic) {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p)
    (R : X → X → Prop) : P.badList H' (fun _ => Collide dig R) ≤ T ^ 2 * p / 2 := by
  have := k4c_classic P H' (fun _ => Collide dig R) cl (fun ⟨_, _, _, _, _, _, k, _⟩ => nomatch k)
    (fun s => (s - 1 : ℕ) * p) (fun _ => by positivity) fun s _ Γ x hx lt _ _ => collide_flip flat p0 R hx lt
  have e : P.etaList H' (fun _ => Collide dig R) = 0 := by
    have : ∀ a : Prop, ∀ q : C → Prop, (¬ a ∧ ∃ l, q l ∧ a) = False := fun a q => by simp +contextual
    simp only [Prog.etaList, this, wt_const, if_false, Prog.sumL_free (fun _ _ => 0) fun _ => 0]
    rw [show P.sum (fun _ _ => 0) (fun _ => 0) .start = 0 from nodes_zero P, Fintype.expect_const]
  rw [e, zero_add, ← sum_mul] at this
  rw [mul_div_right_comm]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ p0)
  have sum : ∀ T : ℕ, ∑ i ∈ Icc 1 T, ((i - 1 : ℕ) : ℝ) ≤ T ^ 2 / 2 := fun T => by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_Icc_succ_top (by omega)]; push_cast [Nat.add_sub_cancel]; nlinarith
  exact sum T

end OracleKit
