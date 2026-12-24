import OracleKit.Lazy
import OracleKit.Resample
/-! The classical forms of K3 and K3b. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- The branch depends on H' only on Cl. -/
def Tied (c : Cfg X Y M C n T) (L : Log X Y) : Prop :=
  c.rel ⊆ c.cl ∧ ∀ H H' G', (∀ x ∈ c.cl, G' x = H' x) → c.ψ H G' = c.ψ H H' ∧ L H G' = L H H'
abbrev lawful (c : Cfg X Y M C n T) (o : Op X Y M C n T) : Prop := (∀ a, o = .call a → a ∈ c.cl) ∧ ∀ Z, o = .release Z → Z ⊆ c.cl

variable {c : Cfg X Y M C n T} {L : Log X Y} {o : Op X Y M C n T}
omit [Fintype X] in
theorem cl_grows (e : o.Out) : c.cl ⊆ (c.next o e).cl := by
  cases o <;> first | exact Subset.rfl | exact subset_union_left
theorem Tied.next (h : Tied c L) (a : lawful c o) (e : o.Out) : Tied (c.next o e) (L.next c o) := by
  refine ⟨?_, fun H H' G' k => ?_⟩
  · cases o with
    | release Z => exact union_subset h.1 (a.2 Z rfl)
    | close Z => exact h.1.trans subset_union_left
    | coin => exact h.1.trans subset_union_left
    | _ => exact h.1
  · have k' := fun x m => k x (cl_grows e m)
    obtain ⟨s, t⟩ := h.2 H H' G' k'
    refine ⟨?_, by simp only [Log.next, s, t]⟩
    simp only [Cfg.next, s]
    refine kraus_same (fun w x _ _ => ?_) (fun x b => k' x (a.1 x b)) e
    unfold merge
    split_ifs with r
    exacts [k' x (h.1 r), rfl]

/-- No bad step so far: world L under the merged oracle has the same branch and the same list. -/
def Agreed (H H' : X → Y) (c : Cfg X Y M C n T) (L : Log X Y) : Prop :=
  c.ψ (merge c.cl H' H) (merge c.cl H' H) = c.ψ H H' ∧ L (merge c.cl H' H) (merge c.cl H' H) = L H H'
theorem Agreed.next {H H' : X → Y} (h : Agreed H H' c L) (z : Lazy c L) (t : Tied c L) (a : lawful c o) (e : o.Out)
    (ne : c.ψ H H' ≠ 0) (hit : ∀ w, c.ψ H H' w ≠ 0 → ¬ o.Hits (c.cl \ c.rel) w)
    (meet : ∀ x ∈ (c.next o e).cl \ c.cl, x ∉ L H H') (still : (c.next o e).cl ≠ c.cl → ¬ o.IsRound) :
    Agreed H H' (c.next o e) (L.next c o) := by
  set m := merge c.cl H' H with hm
  set m' := merge (c.next o e).cl H' H with hm'
  have on : ∀ x ∈ c.cl, m' x = m x := fun x k => by simp [hm, hm', merge, k, cl_grows e k]
  have off : ∀ x ∈ L m m, m' x = m x := fun x k => by
    by_cases b : x ∈ c.cl
    · exact on x b
    · simp only [hm, hm', merge, b, if_false]
      exact if_neg fun d => meet x (mem_sdiff.2 ⟨d, b⟩) (h.2 ▸ k)
  obtain ⟨s1, t1⟩ := z.fst m m m' (h.1 ▸ ne) off
  obtain ⟨s2, t2⟩ := t.2 m' m m' on
  have s : c.ψ m' m' = c.ψ H H' := s2.trans (s1.trans h.1)
  refine ⟨?_, by simp only [Log.next, ← hm', s, t2.trans (t1.trans h.2)]⟩
  show o.kraus (merge c.rel m' m') m' e (c.ψ m' m') = o.kraus (merge c.rel H' H) H' e (c.ψ H H')
  rw [s]
  refine kraus_same (fun w x k b => ?_) (fun x b => by simp [hm', merge, cl_grows e (a.1 x b)]) e
  have same : (c.next o e).cl = c.cl := by_contra fun d => still d (by cases o <;> first | trivial | exact b.elim)
  simp only [merge, ite_self, hm', same]
  by_cases r : x ∈ c.rel
  · simp [r, t.1 r]
  · rw [if_neg r, if_neg fun d => hit w k ?_]
    cases o <;> first | exact b.elim | skip
    obtain ⟨f, j, x', u, v⟩ := b
    exact ⟨f, j, x, mem_sdiff.2 ⟨d, r⟩, mem_singleton.1 u ▸ v⟩

/-- The bound of a coined Close. -/
def Op.coinBound : Op X Y M C n T → ℝ
  | @coin _ _ _ _ _ _ _ _ _ _ _ _ b _ _ => b
  | _ => 0
theorem meet_list {E : Type} [Fintype E] (μ : Dist E) (Z : E → Finset X) {b : ℝ} (le : ∀ x, μ.pr (x ∈ Z ·) ≤ b) (A : Finset X) :
    μ.pr (fun e => ∃ x ∈ A, x ∈ Z e) ≤ #A * b := by
  refine le_trans ?_ ((sum_le_card_nsmul A _ b fun x _ => le x).trans_eq (nsmul_eq_mul _ _))
  simp only [Dist.pr]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  have n := μ.nonneg e
  split_ifs with k
  · obtain ⟨x, m, k⟩ := k
    refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> simp [n]) m)
    exact (if_pos k).ge
  · exact sum_nonneg fun _ _ => by split_ifs <;> simp [n]

theorem agreed_step {H H' : X → Y} (z₁ : Lazy c L) (t₁ : Tied c L) (a₁ : lawful c o) :
    ∑ e, (if Agreed H H' (c.next o e) (L.next c o) then 0 else 1) * nm ((c.next o e).ψ H H') ^ 2
      ≤ wt (o.Hits (c.cl \ c.rel)) (c.ψ H H') + wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H')
        + (if Agreed H H' c L then 0 else 1) * nm (c.ψ H H') ^ 2 + T * o.coinBound * nm (c.ψ H H') ^ 2 := by
  have iso : ∑ e, nm ((c.next o e).ψ H H') ^ 2 = nm (c.ψ H H') ^ 2 := kraus_iso _ _ o _
  have w1 := wt_nonneg (o.Hits (c.cl \ c.rel)) (c.ψ H H')
  have w2 := wt_nonneg (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H')
  set b := o.coinBound with eb
  have b0 : 0 ≤ b := by cases o <;> first | exact le_rfl | assumption
  have tb : 0 ≤ T * b * nm (c.ψ H H') ^ 2 := by positivity
  have all : ∑ e, (if Agreed H H' (c.next o e) (L.next c o) then 0 else 1) * nm ((c.next o e).ψ H H') ^ 2 ≤ nm (c.ψ H H') ^ 2 :=
    (sum_le_sum fun e _ => by split_ifs <;> simp [sq_nonneg]).trans_eq iso
  by_cases ne : c.ψ H H' = 0
  · rw [ne, nm_zero] at all; simpa [ne, nm_zero, wt] using all
  split_ifs with k
  swap; · linarith
  by_cases hit : ∃ w, c.ψ H H' w ≠ 0 ∧ o.Hits (c.cl \ c.rel) w
  · obtain ⟨w, z, d⟩ := hit
    rw [wt_eq (o.Hits _), cut_of_on fun w' z' => z₁.one H H' w w' z z' ▸ d]; linarith
  have nx := fun e => k.next z₁ t₁ a₁ e ne fun w z d => hit ⟨w, z, d⟩
  have quiet : (∀ e, (c.next o e).cl = c.cl) →
      ∑ e, (if Agreed H H' (c.next o e) (L.next c o) then 0 else 1) * nm ((c.next o e).ψ H H') ^ 2 = 0 := fun d =>
    sum_eq_zero fun e _ => by rw [if_pos (nx e (by simp [d e]) fun u => absurd (d e) u), zero_mul]
  cases o with
  | close Z =>
    by_cases m : ∃ x ∈ Z \ c.cl, x ∈ L H H'
    · rw [wt_const, if_pos ⟨Z, rfl, m⟩]; linarith
    · rw [sum_eq_zero fun e _ => by
        rw [if_pos (nx e (fun x u v => m ⟨x, by simpa [Cfg.next, union_sdiff_left] using u, v⟩) fun _ => id), zero_mul]]
      linarith
  | coin F μ Z b' b0' le =>
    have m := mul_le_mul_of_nonneg_right ((meet_list μ Z le (L H H')).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (z₁.le ne)) b0')) (sq_nonneg (nm (c.ψ H H')))
    refine le_trans (sum_le_sum fun e _ => ?_) (((sum_mul _ _ _).ge.trans m).trans (by change _ ≤ _ + T * b' * _; linarith))
    have : nm ((c.next (.coin F μ Z b' b0' le) e).ψ H H') ^ 2 = μ.p e * nm (c.ψ H H') ^ 2 := by
      simp [Cfg.next, Op.kraus, nm_sq, mul_pow, Real.sq_sqrt (μ.nonneg e), mul_sum]
    rw [this]
    by_cases d : ∃ x ∈ L H H', x ∈ Z e
    · rw [if_pos d]; split_ifs <;> simp [mul_nonneg (μ.nonneg e) (sq_nonneg _)]
    · rw [if_neg d, if_pos (nx e (fun x u v => d ⟨x, v, by
        have := mem_sdiff.1 u; exact (mem_union.1 this.1).resolve_left this.2⟩) fun _ => id), zero_mul, zero_mul]
  | _ => rw [quiet fun _ => rfl]; linarith

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) {p : ℝ}
theorem closed_fixed (cl : P.Classic) (lg : P.Legal) (coined : P.Coined p) (p0 : 0 ≤ p) (H H' : X → Y)
    (E : C → St Y M n T → (X → Y) → Prop) :
    P.leaves (fun c => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H'))
      ≤ P.leaves (fun c => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ (merge c.cl H' H) (merge c.cl H' H)))
      + P.nodes (fun c o => wt (o.Hits (c.cl \ c.rel)) (c.ψ H H'))
      + P.sumL (fun c L o => wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H')) (fun _ _ => 0)
        .start (fun _ _ => ∅) + T * p := by
  have := Prog.sumL_le (f := fun _ _ _ => 0) (g := fun c _ => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H'))
    (f' := fun c L o => (0 + wt (o.Hits (c.cl \ c.rel)) (c.ψ H H'))
      + wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H'))
    (g' := fun c _ => (wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ (merge c.cl H' H) (merge c.cl H' H)) + 0) + 0)
    (fun c L => Lazy c L ∧ Tied c L ∧ c.coined ≤ p)
    (fun c L => ((if Agreed H H' c L then 0 else 1) + T * (p - c.coined)) * nm (c.ψ H H') ^ 2)
    (fun c L o e a r => ⟨r.1.next a.1.1 e, r.2.1.next a.1.2 e, a.2 e⟩) (fun c L r => ?_) (fun c L o a r => ?_) P .start _
    ((Prog.All.and cl lg).and coined) ⟨lazy_start, ⟨Subset.rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩, p0⟩
  · rw [Prog.sumL_add, Prog.sumL_add, Prog.sumL_free, Prog.sumL_free, Prog.sumL_free, if_pos ⟨rfl, rfl⟩,
      show nm ((Cfg.start : Cfg X Y M C n T).ψ H H') ^ 2 = 1 from mass_one (.stop : Prog X Y M C n T) H H'] at this
    exact this.trans_eq (congrArg _ (by simp [Cfg.start]))
  · have n : 0 ≤ T * (p - c.coined) * nm (c.ψ H H') ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 r.2.2)) (sq_nonneg _)
    rw [add_mul]
    split_ifs with k
    · rw [k.1]; linarith
    · have := wt_nonneg (fun w => E c.lab w (merge c.cl H' H)) (c.ψ (merge c.cl H' H) (merge c.cl H' H))
      have : wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H') ≤ nm (c.ψ H H') ^ 2 := by
        rw [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2
      linarith
  have iso : ∑ e, nm ((c.next o e).ψ H H') ^ 2 = nm (c.ψ H H') ^ 2 := kraus_iso _ _ o _
  have hb : ∀ e, (c.next o e).coined = c.coined + o.coinBound := fun e => by cases o <;> first | rfl | exact (add_zero _).symm
  simp only [add_mul, sum_add_distrib, hb, ← mul_sum, iso, zero_add]
  linarith [agreed_step (H := H) (H' := H') r.1 r.2.1 a.1.2]

theorem both_sides {d : ℝ} (one : ∀ E, P.prR E ≤ P.prL E + d) (E : C → St Y M n T → (X → Y) → Prop) : |P.prL E - P.prR E| ≤ d := by
  have nL : (P.prL fun l w H => ¬ E l w H) = 1 - P.prL E := by
    simp only [Prog.prL, pr_not, expect_sub_distrib, Fintype.expect_const]
  have nR : (P.prR fun l w H => ¬ E l w H) = 1 - P.prR E := by
    rw [eq_sub_iff_add_eq, ← Fintype.expect_const (ι := X → Y) (1 : ℝ)]
    simp only [Prog.prR, ← expect_add_distrib]
    refine expect_congr rfl fun H _ => (expect_congr rfl fun H' _ => ?_).trans (Fintype.expect_const _)
    rw [← P.pr_true H H']
    simp only [Prog.pr, Prog.leaves, ← Prog.sum_add, add_zero]
    congr 1; funext c
    simp only [wt, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by by_cases k : E c.lab w (merge c.cl H' H) <;> simp [k]
  have := one fun l w H => ¬ E l w H
  rw [nL, nR] at this
  exact abs_le.2 ⟨by linarith [one E], by linarith⟩
theorem k3_classic (cl : P.Classic) (lg : P.Legal) (coined : P.Coined p) (p0 : 0 ≤ p) (E : C → St Y M n T → (X → Y) → Prop) :
    |P.prL E - P.prR E| ≤ P.alpha + P.betaList + T * p := by
  have one : ∀ E, P.prR E ≤ P.prL E + P.alpha + P.betaList + T * p := fun E => by
    have := expect_le_expect fun H (_ : H ∈ univ) => expect_le_expect fun H' (_ : H' ∈ univ) =>
      closed_fixed P cl lg coined p0 H H' E
    simp only [expect_add_distrib, Fintype.expect_const] at this
    rw [leaves_merge P fun c H => wt (fun w => E c.lab w H) (c.ψ H H)] at this
    exact this
  exact both_sides P (fun E => by linarith [one E]) E

omit [Inhabited M] [Inhabited C] in
theorem releasing_perm : ∀ (P : Prog X Y M C n T) (c c'), P.All perm c → P.releasing.All perm c'
  | .stop, _, _, _ => trivial
  | .step o k, c, c', ⟨a, a'⟩ => by
    have ih := fun e => releasing_perm (k e)
    cases o with
    | coin => exact ⟨nofun, fun e => ⟨nofun, fun _ => ih e _ _ (a' e)⟩⟩
    | _ => exact ⟨a, fun e => ih e _ _ (a' e)⟩
theorem k3b_classic (cl : P.Classic) (plain : P.Plain) (coined : P.Coined p) (p0 : 0 ≤ p)
    (E : C → St Y M n T → (X → Y) → Prop) :
    |P.prL E - P.prF fun l w H _ => E l w H| ≤ T * p + P.prF fun _ _ _ ov => ov := by
  obtain ⟨a, b, c⟩ := P.releasing_all _ .start plain coined rfl
  have k := k3_classic P.releasing (releasing_perm P _ _ cl) a c p0 E
  have l : P.releasing.prL E = P.prL E := expect_congr rfl fun H _ => P.releasing_left H (fun l w => E l w H) _ _ rfl rfl
  have z : P.releasing.alpha = 0 := by
    simp only [Prog.alpha, Prog.nodes, fun H H' => P.releasing_hits H H' _ .start plain rfl, expect_const_zero]
  have z' : P.releasing.betaList ≤ 0 := expect_le univ_nonempty fun H _ => expect_le univ_nonempty fun H' _ => by
    have := Prog.sumL_le (f := fun c L o => wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H'))
      (g := fun _ _ => 0) (f' := fun _ _ _ => 0) (g' := fun _ _ => 0) (fun _ _ => True) (fun _ _ => 0) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ => by simp) (fun c L o a _ => by
        rw [wt_const, if_neg fun ⟨Z, e, _⟩ => Nat.not_lt_zero _ (a Z e)]; simp) P.releasing .start (fun _ _ => ∅) b trivial
    rw [Prog.sumL_free, add_zero] at this
    exact this.trans_eq (by simpa using P.releasing.sum_mul (f := fun _ _ => 0) (g := fun _ => 0) 0 .start)
  have f : ∀ E, Prog.freshFrom E P .start False = P.prF E := fun E => expect_congr rfl fun H _ => by
    simp only [Cfg.start, merge_empty, expect_const univ_nonempty]
  have r := Prog.right_fresh E P _ .start False plain rfl (fun _ _ _ _ => rfl) id
  rw [f, f, show Prog.rightFrom E P.releasing .start = P.releasing.prR E from rfl] at r
  rw [l, z] at k
  exact (abs_sub_le _ _ _).trans (add_le_add (by linarith) r)

end OracleKit
