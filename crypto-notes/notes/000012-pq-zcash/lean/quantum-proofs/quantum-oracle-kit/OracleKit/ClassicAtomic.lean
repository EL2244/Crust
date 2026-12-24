import OracleKit.PartyDefs
import OracleKit.ClassicClosed
import OracleKit.Atomic
/-! The classical form of K3c. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Lay
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem closed_nth {G : X → Y} {x : X} : ∀ {t : Lay X Y} {π}, t.Ans G π → x ∈ t.closed π → ∃ j, x ∈ t.nth G j
  | done, _, _, m => absurd m (notMem_empty _)
  | shut _ k, _, a, m => (mem_union.1 m).elim (⟨0, ·⟩) fun m => (closed_nth (t := k) a m).elim fun j k => ⟨j + 1, k⟩
  | call _ _, π, a, m => (closed_nth a.2 m).imp fun j k => by rw [nth, a.1]; exact k
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Ok.nth_eq {G G' : X → Y} {V : Finset X} (h : ∀ x ∉ V, G x = G' x) :
    ∀ {t : Lay X Y} {l U Z}, t.Ok l U Z → V ⊆ U → Disjoint Z V → ∀ j, t.nth G j = t.nth G' j
  | done, _, _, _, _, _, _, _ => rfl
  | shut _ _, _, _, _, _, _, _, 0 => rfl
  | shut _ _, _, _, _, k, s, _, j + 1 => k.2.2.nth_eq h (s.trans subset_union_left) (k.2.1.mono_right s) j
  | call a _, _, _, _, k, s, d, j => by
    rw [nth, nth, h a (disjoint_left.1 d k.1)]; exact (k.2 _).nth_eq h s d j
theorem log_still (L : Log X Y) (c : Cfg X Y M C n T) {o : Op X Y M C n T} (r : ¬ o.IsRound) : L.next c o = L :=
  funext₂ fun H H' => union_eq_left.2 fun x m => by
    obtain ⟨w, -, a⟩ := (mem_filter.1 m).2.2
    cases o <;> first | exact a.elim | exact (r trivial).elim
theorem prog_sumL {f : Cfg X Y M C n T → Log X Y → Op X Y M C n T → ℝ} (g) (L) (f1 : ∀ c Z, f c L (.layer Z) = 0)
    (f2 : ∀ c a, f c L (.call a) = 0) :
    ∀ (t : Lay X Y) (rest) (c), (t.prog rest).sumL f g c L = ∑ π, (rest π).sumL f g (t.fin c π) L
  | done, rest, c => (Fintype.sum_unique (ι := Unit) fun π => (rest π).sumL f g c L).symm
  | shut Z k, rest, c => by
    rw [prog, Prog.sumL, f1, zero_add, log_still L c id]
    exact (Fintype.sum_unique (ι := Unit) _).trans (k.prog_sumL g L f1 f2 rest _)
  | call a k, rest, c => by
    rw [prog, Prog.sumL, f2, zero_add, sum_call, log_still L c id]
    exact sum_congr rfl fun y _ => (k y).prog_sumL g L f1 f2 _ _
theorem fin_keeps {L : Log X Y} {H H' : X → Y} : ∀ {t : Lay X Y} {l U Z} {c : Cfg X Y M C n T}, t.Ok l U Z → Z ⊆ c.cl →
    Lazy c L → Tied c L → ∀ π, Lazy (t.fin c π) L ∧ Tied (t.fin c π) L ∧ (Agreed H H' c L → (t.fin c π).ψ H H' ≠ 0 →
      (∀ x ∈ t.closed π, x ∉ L H H') → Agreed H H' (t.fin c π) L)
  | done, _, _, _, _, _, _, z, s, _ => ⟨z, s, fun a _ _ => a⟩
  | shut Z k, _, _, _, c, h, _, z, s, π => by
    have lw : lawful c (.layer Z) := ⟨nofun, nofun⟩
    have z' := z.next (o := .layer Z) nofun ()
    have s' := s.next lw ()
    rw [log_still L c id] at z' s'
    have ih := fin_keeps (H := H) (H' := H') h.2.2 subset_union_right z' s' π
    refine ⟨ih.1, ih.2.1, fun a ne m => ih.2.2 ?_ ne fun x u => m x (mem_union_right _ u)⟩
    have ne' : (c.next (.layer Z) ()).ψ H H' ≠ 0 := fun e => ne (((k.fin_eq _ π).2.2.2.2 H H').trans (by rw [e, ite_self]))
    have := a.next z s lw () (alive_before ne') (fun _ _ => id)
      (fun x u => m x (mem_union_left _ ((mem_union.1 (mem_sdiff.1 u).1).resolve_left (mem_sdiff.1 u).2))) fun _ => id
    rwa [log_still L c id] at this
  | call y k, _, _, _, c, h, sub, z, s, π => by
    have lw : lawful c (.call y) := ⟨fun _ e => by cases e; exact sub h.1, nofun⟩
    have z' := z.next (o := .call y) nofun π.1
    have s' := s.next lw π.1
    rw [log_still L c id] at z' s'
    have ih := fin_keeps (H := H) (H' := H') (c := c.next (.call y) π.1) (h.2 π.1) sub z' s' π.2
    refine ⟨ih.1, ih.2.1, fun a ne m => ih.2.2 ?_ ne m⟩
    have ne' : (c.next (.call y) π.1).ψ H H' ≠ 0 := fun e =>
      ne ((((k π.1).fin_eq _ π.2).2.2.2.2 H H').trans (by rw [e, ite_self]))
    have := a.next z s lw π.1 (alive_before ne') (fun _ _ => id) (fun x u => absurd (mem_sdiff.1 u).1 (mem_sdiff.1 u).2) fun _ => id
    rwa [log_still L c id] at this
end Lay

theorem paid_list (H : X → Y) (E : C → St Y M n T → (X → Y) → Prop) {P : Prog X Y M C n T} {c b} (paid : PaidList P c b) :
    ∀ L, P.All (fun c o => perm c o ∧ lawful c o) c → Lazy c L → Tied c L →
    𝔼 H', P.sumL (fun _ _ _ => 0) (fun c _ => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H')) c L
      ≤ 𝔼 H', (P.sumL (fun c L o => wt (o.Hits (c.cl \ c.rel)) (c.ψ H H')
          + wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H'))
        (fun c _ => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ (merge c.cl H' H) (merge c.cl H' H))) c L
        + ((if Agreed H H' c L then 0 else 1) + T * b) * nm (c.ψ H H') ^ 2) := by
  induction paid with
  | @stop c b b0 =>
    refine fun L _ _ _ => expect_le_expect fun H' _ => ?_
    have n : 0 ≤ T * b * nm (c.ψ H H') ^ 2 := by positivity
    simp only [Prog.sumL, add_mul]
    split_ifs with k
    · rw [k.1]; linarith
    · have := wt_nonneg (fun w => E c.lab w (merge c.cl H' H)) (c.ψ (merge c.cl H' H) (merge c.cl H' H))
      have : wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H') ≤ nm (c.ψ H H') ^ 2 := by
        rw [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2
      linarith
  | @step o k c b _ ih =>
    intro L a z t
    simp only [Prog.sumL, zero_add, expect_sum_comm]
    refine (sum_le_sum fun e _ => ih e _ (a.2 e) (z.next a.1.1 e) (t.next a.1.2 e)).trans ?_
    rw [← expect_sum_comm]
    refine expect_le_expect fun H' _ => ?_
    have := agreed_step (H := H) (H' := H') z t a.1.2
    rw [show o.coinBound = o.bound by cases o <;> rfl] at this
    simp only [add_mul, sum_add_distrib, ← mul_sum, show ∑ e, nm ((c.next o e).ψ H H') ^ 2 = _ from kraus_iso _ _ o _]
    linarith
  | @run F _ μ t rest l q c b q0 ok mass _ ih =>
    intro L a z s
    have z' := fun e => Lay.log_still L c (o := .draw μ) id ▸ z.next a.1.1 e
    have s' := fun e => Lay.log_still L c (o := .draw μ) id ▸ s.next a.1.2 e
    have fk := fun H' e => Lay.fin_keeps (H := H) (H' := H') (ok e) (empty_subset _) (z' e) (s' e)
    have sm : ∀ f g, (∀ c Z, f c L (.layer Z) = 0) → (∀ c a, f c L (.call a) = 0) → f c L (.draw μ) = 0 →
        (Prog.step (.draw μ) fun e => (t e).prog (rest e)).sumL f g c L
          = ∑ e, ∑ π, (rest e π).sumL f g ((t e).fin (c.next (.draw μ) e) π) L := fun f g f1 f2 f3 => by
      rw [Prog.sumL, f3, zero_add, Lay.log_still L c id]
      exact sum_congr rfl fun e _ => Lay.prog_sumL g L f1 f2 _ _ _
    rw [expect_congr rfl fun H' _ => sm _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl,
      expect_congr rfl fun H' _ => congrArg (· + _) (sm _ _ (fun _ _ => by simp [wt, Op.Hits, Op.layer])
        (fun _ _ => by simp [wt, Op.Hits]) (by simp [wt, Op.Hits, Op.draw]))]
    simp only [expect_sum_comm]
    refine (sum_le_sum fun e _ => sum_le_sum fun π _ => ih e π L (Lay.prog_all (a.2 e) π) (fk 0 e π).1 (fk 0 e π).2.1).trans ?_
    simp only [expect_add_distrib, sum_add_distrib, expect_sum_comm]
    refine add_le_add le_rfl ?_
    simp only [← expect_sum_comm]
    have sq : ∀ H' e, nm ((c.next (.draw μ) e).ψ H H') ^ 2 = μ.p e * nm (c.ψ H H') ^ 2 := fun H' e => by
      simp [Cfg.next, Op.draw, Op.kraus, nm_sq, mul_pow, Real.sq_sqrt (μ.nonneg e), mul_sum]
    have pt : ∀ H', ∑ e, ∑ π, ((if Agreed H H' ((t e).fin (c.next (.draw μ) e) π) L then 0 else 1) + T * (b - q))
        * nm (((t e).fin (c.next (.draw μ) e) π).ψ H H') ^ 2
        ≤ ((if Agreed H H' c L then 0 else 1) + T * (b - q)) * nm (c.ψ H H') ^ 2
          + ∑ x ∈ L H H', (μ.mean fun e => if ∃ j, x ∈ (t e).nth H' j then 1 else 0) * nm (c.ψ H H') ^ 2 := fun H' => by
      rw [show ∀ x : ℝ, x * nm (c.ψ H H') ^ 2 = ∑ e, μ.p e * (x * nm (c.ψ H H') ^ 2) from fun x => by
        rw [← sum_mul, μ.total, one_mul]]
      simp only [Dist.mean, sum_mul]
      rw [sum_comm (s := L H H'), ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      refine le_trans (sum_le_sum fun π _ => ?_) ((t e).ans_one H' _).le
      have fe := ((t e).fin_eq (c.next (.draw μ) e) π).2.2.2.2 H H'
      by_cases an : (t e).Ans H' π
      swap; · simp [fe, an, nm_zero]
      rw [if_pos an] at fe ⊢
      rw [fe, show nm ((c.next (.draw μ) e).ψ H H') ^ 2 = _ from sq H' e]
      have n := mul_nonneg (μ.nonneg e) (sq_nonneg (nm (c.ψ H H')))
      have n2 : ∀ x ∈ L H H', 0 ≤ μ.p e * (if ∃ j, x ∈ (t e).nth H' j then 1 else 0) * nm (c.ψ H H') ^ 2 := fun x _ =>
        mul_nonneg (mul_nonneg (μ.nonneg e) (by split_ifs <;> simp)) (sq_nonneg _)
      have n3 := sum_nonneg n2
      by_cases m : ∃ x ∈ (t e).closed π, x ∈ L H H'
      · obtain ⟨x, u, v⟩ := m
        have := single_le_sum n2 v
        rw [if_pos (Lay.closed_nth an u)] at this
        split_ifs <;> nlinarith
      by_cases ne : (c.next (.draw μ) e).ψ H H' = 0
      · have := sq H' e
        rw [ne, nm_zero] at this
        split_ifs <;> nlinarith
      by_cases k : Agreed H H' c L
      · have k' := k.next z s a.1.2 e (alive_before ne) (fun _ _ => id) (fun x u => by simp [Cfg.next, Op.draw] at u) fun _ => id
        rw [Lay.log_still L c id] at k'
        rw [if_pos ((fk H' e π).2.2 k' (fe ▸ ne) fun x u v => m ⟨x, u, v⟩), if_pos k]
        nlinarith
      · rw [if_neg k]; split_ifs <;> nlinarith
    refine (expect_le_expect fun H' _ => pt H').trans ?_
    suffices 𝔼 H', ∑ x ∈ L H H', (μ.mean fun e => if ∃ j, x ∈ (t e).nth H' j then 1 else 0) * nm (c.ψ H H') ^ 2
        ≤ 𝔼 H', T * q * nm (c.ψ H H') ^ 2 by
      rw [expect_add_distrib]
      refine (add_le_add le_rfl this).trans_eq ?_
      rw [← expect_add_distrib]
      exact expect_congr rfl fun _ _ => by ring
    rw [← merge_mean c.cl, expect_comm]
    refine expect_le_expect fun H' _ => ?_
    have e1 := fun G => s.2 H H' (merge c.cl H' G) fun x m => if_pos m
    have e2 : ∀ G e j, (t e).nth (merge c.cl H' G) j = (t e).nth G j := fun G e =>
      (ok e).nth_eq (fun x m => if_neg m) Subset.rfl (disjoint_empty_left _)
    simp only [(e1 _).1, (e1 _).2, e2, expect_sum_comm, ← expect_mul]
    by_cases ne : c.ψ H H' = 0
    · simp [ne, nm_zero]
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((sum_le_card_nsmul _ _ q fun x _ => le_trans (le_of_eq ?_) (mass x)).trans ?_) (sq_nonneg _)
    · simp only [Dist.mean, expect_sum_comm, mul_expect]
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (z.le ne)) q0

variable [Inhabited M] [Inhabited C]
theorem k3c_classic (P : Prog X Y M C n T) {p : ℝ} (cl : P.Classic) (lg : P.Legal) (paid : PaidList P .start p)
    (E : C → St Y M n T → (X → Y) → Prop) : |P.prL E - P.prR E| ≤ P.alpha + P.betaList + T * p :=
  both_sides P (fun E => by
    have := expect_le_expect fun H (_ : H ∈ univ) => paid_list H E paid _ (Prog.All.and cl lg) lazy_start
      ⟨Subset.rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    have ag : ∀ H H' : X → Y, Agreed H H' (Cfg.start : Cfg X Y M C n T) fun _ _ => ∅ := fun _ _ => ⟨rfl, rfl⟩
    have sp : ∀ f f' (g : Cfg X Y M C n T → ℝ), P.sumL (fun c L o => f c o + f' c L o) (fun c _ => g c) .start (fun _ _ => ∅)
        = P.leaves g + P.nodes f + P.sumL f' (fun _ _ => 0) .start fun _ _ => ∅ := fun f f' g => by
      rw [Prog.leaves, Prog.nodes, ← Prog.sum_add, ← Prog.sumL_free, ← Prog.sumL_add]; simp
    simp only [Prog.sumL_free, sp, if_pos (ag _ _), zero_add, expect_add_distrib,
      fun H H' => show nm ((Cfg.start : Cfg X Y M C n T).ψ H H') ^ 2 = 1 from mass_one (.stop : Prog X Y M C n T) H H',
      mul_one, Fintype.expect_const] at this
    rw [leaves_merge P fun c H => wt (fun w => E c.lab w H) (c.ψ H H)] at this
    exact this.trans_eq (by simp only [add_assoc]; rfl)) E

end OracleKit
