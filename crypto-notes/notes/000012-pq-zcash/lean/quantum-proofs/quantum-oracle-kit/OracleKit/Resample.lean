import OracleKit.Closed
/-! K3b. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Prog
/-- The same run, with a Release after each coined Close. -/
def releasing : Prog X Y M C n T → Prog X Y M C n T
  | stop => stop
  | step (@Op.coin _ _ _ _ _ _ _ _ E _ μ Z b b0 le) k =>
    step (.coin E μ Z b b0 le) fun e => step (.release (Z e)) fun _ => (k e).releasing
  | step o k => step o fun e => (k e).releasing

/-- The condition of Plain at one node. -/
abbrev plain (_ : Cfg X Y M C n T) (o : Op X Y M C n T) : Prop :=
  (∀ a, o ≠ .call a) ∧ (∀ Z, o ≠ .close Z) ∧ ∀ Z, o ≠ .release Z

theorem exists_depth : ∀ (P : Prog X Y M C n T) (c), ∃ D, P.All (fun c o => o.IsRound → c.rounds < D) c
  | stop, _ => ⟨0, trivial⟩
  | step o k, c => by
    choose D h using fun e => exists_depth (k e) (c.next o e)
    exact ⟨c.rounds + 1 + ∑ e, D e, fun _ => by omega, fun e => All.mono (fun _ _ a r => (a r).trans_le
      ((single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans (Nat.le_add_left _ _))) (h e)⟩

theorem releasing_all {p : ℝ} : ∀ (P : Prog X Y M C n T) (c c'), P.All plain c →
    P.All (fun c o => ∀ e, (c.next o e).coined ≤ p) c → c'.coined = c.coined →
    P.releasing.All (fun c o => (∀ a, o = .call a → a ∈ c.cl) ∧ ∀ Z, o = .release Z → Z ⊆ c.cl) c' ∧
    P.releasing.All (fun c o => ∀ Z, o = .close Z → c.closes < 0) c' ∧
    P.releasing.All (fun c o => ∀ e, (c.next o e).coined ≤ p) c'
  | stop, _, _, _, _, _ => ⟨trivial, trivial, trivial⟩
  | step o k, c, c', ⟨a, a'⟩, ⟨b, b'⟩, h => by
    have ih := fun e => releasing_all (p := p) (k e)
    cases o with
    | call x => exact (a.1 x rfl).elim
    | close Z => exact (a.2.1 Z rfl).elim
    | release Z => exact (a.2.2 Z rfl).elim
    | coin E μ Z s s0 le =>
      have i := fun e => ih e _ ((c'.next (.coin E μ Z s s0 le) e).next (.release (Z e)) ()) (a' e) (b' e)
        (congrArg (· + s) h)
      have m : ∀ e, (c'.next (.coin E μ Z s s0 le) e).coined ≤ p := fun e => (congrArg (· + s) h).trans_le (b e)
      exact ⟨⟨⟨nofun, nofun⟩, fun e => ⟨⟨nofun, fun _ z => by cases z; exact subset_union_right⟩, fun _ => (i e).1⟩⟩,
        ⟨nofun, fun e => ⟨nofun, fun _ => (i e).2.1⟩⟩, m, fun e => ⟨fun _ => m e, fun _ => (i e).2.2⟩⟩
    | _ =>
      have i := fun e => ih e _ (c'.next _ e) (a' e) (b' e) h
      exact ⟨⟨⟨nofun, nofun⟩, fun e => (i e).1⟩, ⟨nofun, fun e => (i e).2.1⟩, fun e => h.trans_le (b e), fun e => (i e).2.2⟩

theorem releasing_hits (H H' : X → Y) : ∀ (P : Prog X Y M C n T) (c c'), P.All plain c → c'.rel = c'.cl →
    P.releasing.sum (fun c o => wt (o.Hits (c.cl \ c.rel)) (c.ψ H H')) (fun _ => 0) c' = 0
  | stop, _, _, _, _ => rfl
  | step o k, c, c', ⟨a, a'⟩, h => by
    have ih := fun e => releasing_hits H H' (k e)
    have z : ∀ v : St Y M n T → ℂ, wt (fun _ => False) v = 0 := fun v => by simp [wt]
    cases o with
    | call x => exact (a.1 x rfl).elim
    | close Z => exact (a.2.1 Z rfl).elim
    | release Z => exact (a.2.2 Z rfl).elim
    | coin E μ Z s s0 le =>
      exact (congrArg₂ (· + ·) (z _) (sum_eq_zero fun e _ => (congrArg₂ (· + ·) (z _) (sum_eq_zero fun _ _ =>
        ih e _ _ (a' e) (congrArg (· ∪ Z e) h))).trans (add_zero _))).trans (add_zero _)
    | round inp =>
      exact (congrArg₂ (· + ·) (show wt _ _ = 0 by simp [wt, Op.Hits, h]) (sum_eq_zero fun e _ =>
        ih e _ (c'.next _ e) (a' e) h)).trans (add_zero _)
    | _ => exact (congrArg₂ (· + ·) (z _) (sum_eq_zero fun e _ => ih e _ (c'.next _ e) (a' e) h)).trans (add_zero _)

theorem releasing_left (H : X → Y) (E : C → St Y M n T → Prop) : ∀ (P : Prog X Y M C n T) (c c'),
    c'.lab = c.lab → c'.ψ H H = c.ψ H H →
    P.releasing.sum (fun _ _ => 0) (fun c => wt (E c.lab) (c.ψ H H)) c' = P.sum (fun _ _ => 0) (fun c => wt (E c.lab) (c.ψ H H)) c
  | stop, _, _, a, b => by simp only [releasing, Prog.sum, a, b]
  | step o k, c, c', a, b => by
    have ih := fun e => releasing_left H E (k e)
    have s : ∀ e, (c'.next o e).ψ H H = (c.next o e).ψ H H := fun e => by simp only [Cfg.next, merge_same, b]
    cases o with
    | coin F μ Z t t0 le =>
      exact congrArg (0 + ·) (sum_congr rfl fun e _ => (zero_add _).trans ((Fintype.sum_unique (ι := Unit) _).trans
        (ih e _ _ a (s e))))
    | note l => exact congrArg (0 + ·) (sum_congr rfl fun e _ => ih e _ _ rfl (s e))
    | _ => exact congrArg (0 + ·) (sum_congr rfl fun e _ => ih e _ _ a (s e))

theorem resampled_mass (E : C → St Y M n T → (X → Y) → Prop → Prop) : ∀ (P : Prog X Y M C n T) (l U ov H v),
    0 ≤ P.resampled E l U ov H v ∧ P.resampled E l U ov H v ≤ nm v ^ 2 ∧
      (ov → (E = fun _ _ _ ov => ov) → P.resampled E l U ov H v = nm v ^ 2)
  | stop, l, U, ov, H, v => ⟨wt_nonneg _ _, (wt_eq _ _).trans_le (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2),
      fun a b => by simp [resampled, b, a, wt, nm_sq]⟩
  | step o k, l, U, ov, H, v => by
    have ih := fun e => resampled_mass E (k e)
    have iso := kraus_iso H H o v
    cases o with
    | coin F μ Z t t0 le =>
      have i := fun e G => ih e l (U ∪ Z e) (ov ∨ ¬ Disjoint U (Z e)) (merge (Z e) G H) ((√(μ.p e) : ℂ) • v)
      exact ⟨Finset.sum_nonneg fun e _ => expect_nonneg fun G _ => (i e G).1,
        (sum_le_sum fun e _ => expect_le univ_nonempty fun G _ => (i e G).2.1).trans_eq iso, fun a b =>
        (sum_congr rfl fun e _ => (expect_congr rfl fun G _ => (i e G).2.2 (.inl a) b).trans
          (expect_const univ_nonempty _)).trans iso⟩
    | note l' => exact ih () l' U ov H v
    | _ =>
      have i := fun e => ih e l U ov H (Op.kraus H H _ e v)
      exact ⟨Finset.sum_nonneg fun e _ => (i e).1, (sum_le_sum fun e _ => (i e).2.1).trans_eq iso,
        fun a b => (sum_congr rfl fun e _ => (i e).2.2 a b).trans iso⟩

variable (E : C → St Y M n T → (X → Y) → Prop)
/-- World R from a node on. -/
def rightFrom (P : Prog X Y M C n T) (c : Cfg X Y M C n T) : ℝ :=
  𝔼 H, 𝔼 H', P.sum (fun _ _ => 0) (fun c => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H')) c
/-- The resampling run from a node on. -/
def freshFrom (E : C → St Y M n T → (X → Y) → Prop → Prop) (P : Prog X Y M C n T) (c : Cfg X Y M C n T) (ov : Prop) : ℝ :=
  𝔼 H, 𝔼 H', P.resampled E c.lab c.cl ov (merge c.cl H' H) (c.ψ H H')
theorem rightFrom_step (o : Op X Y M C n T) (k c) :
    rightFrom E (step o k) c = ∑ e, rightFrom E (k e) (c.next o e) := by
  simp only [rightFrom, Prog.sum, zero_add, expect_sum_comm]
theorem rightFrom_mem (P : Prog X Y M C n T) (c) : 0 ≤ rightFrom E P c ∧ rightFrom E P c ≤ nn c.ψ :=
  ⟨expect_nonneg fun _ _ => expect_nonneg fun _ _ => P.sum_nonneg (fun _ _ => le_rfl) (fun _ => wt_nonneg _ _) _,
    expect_le_expect fun H _ => expect_le_expect fun H' _ => (P.sum_mono (fun _ _ => le_rfl) (fun _ =>
      (wt_eq _ _).trans_le (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2)) _).trans_eq (mass_from H H' P c)⟩
theorem freshFrom_step (E) {o : Op X Y M C n T} (k c ov) (h : c.rel = c.cl) (a : plain c o)
    (b : ∀ e, (c.next o e).cl = c.cl) (d : ∀ H v, (step o k).resampled E c.lab c.cl ov H v
      = ∑ e, (k e).resampled E (c.next o e).lab c.cl ov H (o.kraus H H e v)) :
    freshFrom E (step o k) c ov = ∑ e, freshFrom E (k e) (c.next o e) ov := by
  simp only [freshFrom, d, expect_sum_comm, b]
  refine sum_congr rfl fun e _ => expect_congr rfl fun H _ => expect_congr rfl fun H' _ => ?_
  exact congrArg _ (kraus_congr e _ (fun _ => h ▸ rfl) fun x z => (a.1 x z).elim)

theorem right_fresh : ∀ (P : Prog X Y M C n T) (c c' ov), P.All plain c → c'.rel = c'.cl → Ind c'.cl c'.ψ → ¬ ov →
    |rightFrom E P.releasing c' - freshFrom (fun l w H _ => E l w H) P c' ov| ≤ freshFrom (fun _ _ _ ov => ov) P c' ov
  | stop, _, c', ov, _, _, _, _ => by
    rw [show rightFrom E stop.releasing c' = freshFrom (fun l w H _ => E l w H) stop c' ov from rfl, sub_self, abs_zero]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => wt_nonneg _ _
  | step o k, c, c', ov, ⟨a, a'⟩, h, i, z => by
    have ih := fun e => right_fresh (k e)
    have i' := fun e => Cfg.next_ind (o := o) e h.le i fun x m => (a.1 x m).elim
    have quiet : (∀ e, (c'.next o e).cl = c'.cl) → (∀ e, (c'.next o e).rel = c'.rel) →
        ((step o k).releasing = step o fun e => (k e).releasing) →
        (∀ E H v, (step o k).resampled E c'.lab c'.cl ov H v
          = ∑ e, (k e).resampled E (c'.next o e).lab c'.cl ov H (o.kraus H H e v)) →
        |rightFrom E (step o k).releasing c' - freshFrom (fun l w H _ => E l w H) (step o k) c' ov|
          ≤ freshFrom (fun _ _ _ ov => ov) (step o k) c' ov := fun b r s d => by
      rw [freshFrom_step _ k c' ov h a b (d _), freshFrom_step _ k c' ov h a b (d _), s, rightFrom_step, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ =>
        ih e _ _ _ (a' e) ((r e).trans (h.trans (b e).symm)) (i' e) z)
    cases o with
    | call x => exact (a.1 x rfl).elim
    | close Z => exact (a.2.1 Z rfl).elim
    | release Z => exact (a.2.2 Z rfl).elim
    | coin F μ Z t t0 le =>
      let o : Op X Y M C n T := .coin F μ Z t t0 le
      let d := fun e => (c'.next o e).next (.release (Z e)) ()
      let f := fun E e => 𝔼 H, 𝔼 H', 𝔼 G, (k e).resampled E c'.lab (c'.cl ∪ Z e) (ov ∨ ¬ Disjoint c'.cl (Z e))
        (merge (Z e) G (merge c'.cl H' H)) ((d e).ψ H H')
      have e1 : ∀ E, freshFrom E (step o k) c' ov = ∑ e, f E e := fun E =>
        (expect_congr rfl fun _ _ => expect_sum_comm ..).trans (expect_sum_comm ..)
      have e2 : rightFrom E (step o k).releasing c' = ∑ e, rightFrom E (k e).releasing (d e) :=
        (rightFrom_step ..).trans (sum_congr rfl fun e _ => (rightFrom_step ..).trans (Fintype.sum_unique (ι := Unit) _))
      rw [e1, e1, e2, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
      by_cases dj : Disjoint c'.cl (Z e)
      · have e3 : ∀ E, f E e = freshFrom E (k e) (d e) (ov ∨ ¬ Disjoint c'.cl (Z e)) := fun E => by
          refine expect_congr rfl fun H _ => ?_
          refine Eq.trans ?_ (expect_merge (Z e) _)
          refine expect_congr rfl fun H' _ => expect_congr rfl fun G _ => ?_
          have off : ∀ x ∈ c'.cl, merge (Z e) G H' x = H' x := fun x m => if_neg (disjoint_left.1 dj m)
          congr 1
          · funext x
            show merge _ _ _ x = merge (c'.cl ∪ Z e) _ _ x
            by_cases m : x ∈ Z e <;> simp [merge, m]
          · exact congrArg ((√(μ.p e) : ℂ) • ·) (i H _ _ off).symm
        rw [e3, e3]
        exact ih e _ _ _ (a' e) (congrArg (· ∪ Z e) h) (i' e) (by simp [z, dj])
      · have m := fun E H H' G => resampled_mass E (k e) c'.lab (c'.cl ∪ Z e) (ov ∨ ¬ Disjoint c'.cl (Z e))
          (merge (Z e) G (merge c'.cl H' H)) ((d e).ψ H H')
        have m0 : 0 ≤ f (fun l w H _ => E l w H) e :=
          expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => (m ..).1
        have m1 : f (fun l w H _ => E l w H) e ≤ nn (d e).ψ := expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
          expect_le univ_nonempty fun _ _ => (m ..).2.1
        have m2 : f (fun _ _ _ ov => ov) e = nn (d e).ψ := expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
          (expect_congr rfl fun _ _ => (m ..).2.2 (.inr dj) rfl).trans (expect_const univ_nonempty _)
        have r := rightFrom_mem E (k e).releasing (d e)
        exact abs_le.2 ⟨by linarith [r.1], by linarith [r.2]⟩
    | note l => exact quiet (fun _ => rfl) (fun _ => rfl) rfl fun _ _ _ => by simp [resampled, Cfg.next, Op.kraus]
    | _ => exact quiet (fun _ => rfl) (fun _ => rfl) rfl fun _ _ _ => by rw [resampled] <;> first | rfl | nofun
end Prog

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) {p : ℝ}
theorem k3b (plain : P.Plain) (coined : P.Coined p) (p0 : 0 ≤ p) (E : C → St Y M n T → (X → Y) → Prop) :
    |P.prL E - P.prF fun l w H _ => E l w H| ≤ 2 * √(T * p) + P.prF (fun _ _ _ ov => ov) ∧
    √(P.prL E) ≤ 2 * √(T * p) + √((P.prF fun l w H _ => E l w H) + P.prF fun _ _ _ ov => ov) := by
  obtain ⟨D, d⟩ := P.releasing.exists_depth .start
  obtain ⟨a, b, c⟩ := P.releasing_all _ .start plain coined rfl
  have k := k3 P.releasing a d b c p0 E
  have l : P.releasing.prL E = P.prL E := expect_congr rfl fun H _ => P.releasing_left H (fun l w => E l w H) _ _ rfl rfl
  have z : P.releasing.alpha = 0 := by
    simp only [Prog.alpha, Prog.nodes, fun H H' => P.releasing_hits H H' _ .start plain rfl, expect_const_zero]
  have f : ∀ E, Prog.freshFrom E P .start False = P.prF E := fun E => expect_congr rfl fun H _ => by
    simp only [Cfg.start, merge_empty, expect_const univ_nonempty]
  have r := Prog.right_fresh E P _ .start False plain rfl (fun _ _ _ _ => rfl) id
  rw [f, f, show Prog.rightFrom E P.releasing .start = P.releasing.prR E from rfl] at r
  simp only [l, z, mul_zero, Real.sqrt_zero, range_zero, sum_empty, zero_add, Near] at k
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add k.1 r), ?_⟩
  have := Real.sqrt_le_sqrt (show P.releasing.prR E ≤ (P.prF fun l w H _ => E l w H) + P.prF fun _ _ _ ov => ov by
    linarith [(abs_le.1 r).2])
  linarith [(abs_le.1 k.2).2]

end OracleKit
