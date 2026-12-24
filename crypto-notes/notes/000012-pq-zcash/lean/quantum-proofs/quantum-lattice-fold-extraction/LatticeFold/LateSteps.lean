import LatticeFold.ViewSteps
/-! Steps (v) and (vi) of the extraction theorem, under one key. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)
open Late LatticeFold.Late

/-- The weight of the event that Fin passes and the views are not a witness. -/
def lostW : ℝ := ∑ a, ∑ W, if 𝔯.P.Wit a.1.1 (a.2.1 0) W then 0 else ‖𝔯.extract a W (𝔯.start 1)‖ ^ 2
theorem stop_world0 : 𝔯.viewStop (fun _ => ()) = 𝔯.w0
    - ∑ a, ‖(𝔯.holds a * (seq (𝔯.forkEq a))† * seq (𝔯.forkEq a) * 𝔯.holds a) (𝔯.start 1)‖ ^ 2 := by
  simp only [stop_val, ext_unit, Fintype.sum_unique]
theorem stop_world1 : 𝔯.viewStop viewOf = 𝔯.w0 - ∑ a, ∑ W, ‖𝔯.extract a W (𝔯.start 1)‖ ^ 2 := stop_val 𝔯 viewOf
theorem stale_world0 : 𝔯.viewStale (fun _ => ()) = world1 (𝔯.P.valid 0) 𝔯.gameFirst 1 := by
  rw [gameFirst, (𝔯.game_worlds _ _ _ _ fun b g => g.1.1 0).2, seen_same 𝔯 _ (fun b => lead (𝔯.out b.1)) _
    fun b b' => by simp [lead, and_assoc], stale_val, seen]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique, mul_assoc]
  refine Eq.trans (congrArg _ ?_) (ev_conj 𝔯.loop 𝔯.staleAny _).symm
  rw [loop, LinearMap.sum_apply]
  exact sum_congr rfl fun a _ => by rw [← ext_lead, ext_unit]
theorem fail_eq : 𝔯.fail = 𝔯.viewStop viewOf + 𝔯.lostW := by
  rw [stop_world1, fail, lostW, w0, sub_add, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]; exact sum_congr rfl fun W _ => by split_ifs <;> simp

namespace Late
theorem lost_ap (W x) : 𝔯.lost W x = ∑ a, if ¬ 𝔯.P.Wit a.1.1 (a.2.1 0) W then ext 𝔯 viewOf a W x else 0 := by
  rw [lost, LinearMap.sum_apply]; refine sum_congr rfl fun a _ => ?_
  by_cases e : 𝔯.P.Wit a.1.1 (a.2.1 0) W <;> simp only [e, if_true, if_false, not_true, not_false_iff] <;> rfl
theorem lost_norm (W x) : ‖𝔯.lost W x‖ ^ 2 = ∑ a, if ¬ 𝔯.P.Wit a.1.1 (a.2.1 0) W then ‖ext 𝔯 viewOf a W x‖ ^ 2 else 0 := by
  rw [lost_ap]; convert ext_norm 𝔯 viewOf (fun a => ¬ 𝔯.P.Wit a.1.1 (a.2.1 0) W) W x
theorem lostW_eq : 𝔯.lostW = ∑ W, ‖𝔯.lost W (𝔯.start 1)‖ ^ 2 := by
  rw [lostW, sum_comm]; refine sum_congr rfl fun W _ => ?_
  rw [lost_norm]; exact sum_congr rfl fun a _ => (ite_not _ _ _).symm
theorem lost_le (x) : ∑ W, ‖𝔯.lost W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [lost_norm]; rw [sum_comm]
  refine (sum_le_sum fun a _ => (sum_le_sum fun W _ => ?_).trans (ext_le 𝔯 viewOf a x)).trans ((holds_orth 𝔯).sum_le _ x)
  split_ifs <;> first | exact le_rfl | positivity
theorem lost_comm (p : 𝕊.Prf → (𝕊.Pt → 𝕊.Val) → Prop) (W) :
    (𝔯.diag fun _ b => p (𝔯.out b.1) b.2) * 𝔯.lost W = 𝔯.lost W * 𝔯.diag fun _ b => p (𝔯.out b.1) b.2 := by
  rw [lost, mul_sum, sum_mul]; refine sum_congr rfl fun a _ => ?_
  split_ifs
  · simp
  · exact ext_comm 𝔯 viewOf p a W
theorem lost_fix (W) {p : 𝔯.Bs → Prop} (h : ∀ b, 𝔯.good b → ¬ 𝔯.P.Wit (𝔯.out b.1).1.1 ((𝔯.out b.1).2.1 0) W → p b) :
    (𝔯.diag fun _ => p) * 𝔯.lost W = 𝔯.lost W ∧ 𝔯.lost W * (𝔯.diag fun _ => p) = 𝔯.lost W := by
  have e : ∀ a : 𝕊.Prf, ¬ 𝔯.P.Wit a.1.1 (a.2.1 0) W → (𝔯.diag fun _ => p) * 𝔯.holds a = 𝔯.holds a := fun a w => by
    rw [holds, diag_mul]
    exact diag_congr 𝔯 fun s b => and_iff_right_of_imp fun k => h b k.1 (k.2 ▸ w)
  rw [lost, mul_sum, sum_mul]
  constructor <;> refine sum_congr rfl fun a _ => ?_ <;> split_ifs with w
  · simp
  · simp only [extract, ← mul_assoc, e a w]
  · simp
  · rw [extract, mul_assoc _ (𝔯.holds a), show 𝔯.holds a * _ = _ from (diag_comm 𝔯 _ _).trans (e a w)]
/-- The challenge of round j lies in its bad set. -/
def bad (j : Fin 𝕊.r) (W : Fin 𝕊.k → 𝕊.Zm) (a : 𝕊.Prf) (g : 𝕊.Pt → 𝕊.Val) : Prop :=
  chal a.1 g j.castSucc ∈ 𝔯.P.Bad j a.1.1 a.2.1 (Fin.init (chal a.1 g)) W
theorem lost_bad (W) : (𝔯.diag fun _ b => ¬ ∃ j, bad 𝔯 j W (𝔯.out b.1) b.2) * 𝔯.lost W = 0 := by
  rw [lost_comm 𝔯 fun a g => ¬ ∃ j, bad 𝔯 j W a g, lost, sum_mul]
  refine sum_eq_zero fun a _ => ?_
  split_ifs with w
  · simp
  let eqs (g : 𝕊.Pt → 𝕊.Val) (i : Fin 𝕊.k) : Prop := 𝔯.P.Com (W i) = 𝔯.P.U (a.2.1 0) i ∧
    𝔯.P.Ev a.1.1 (a.2.1 0) (Fin.init (chal a.1 g)) (W i) = 𝔯.P.Y (a.2.1 (Fin.last _)) i
  let t (i : Fin 𝕊.k) (g : 𝕊.Pt → 𝕊.Val) : Prop :=
    𝔯.P.Acc a (chal a.1 g) ∧ (¬ ∃ j, bad 𝔯 j W a g) ∧ ∃ h : ∃ i, ¬ eqs g i, h.choose = i
  have e : 𝔯.holds a * (𝔯.diag fun _ b => ¬ ∃ j, bad 𝔯 j W (𝔯.out b.1) b.2)
      = (∑ i, 𝔯.diag fun _ b => t i b.2) * 𝔯.holds a := by
    rw [diag_sum _ _ fun i _ j _ s b ⟨_, _, _, x⟩ ⟨_, _, _, y⟩ => x.symm.trans y, holds, diag_mul, diag_mul]
    refine diag_congr 𝔯 fun s b => ⟨fun ⟨k, n⟩ => ⟨?_, k⟩, fun ⟨⟨i, _, x⟩, k⟩ => ⟨k, k.2 ▸ x.2.1⟩⟩
    have acc := k.1.1
    rw [k.2] at acc n
    have h : ∃ i, ¬ eqs b.2 i := not_forall.1 fun q => n (𝔯.P.lucky _ _ _ W w acc.2.2.2.1 q)
    exact ⟨_, mem_univ _, acc, n, h, rfl⟩
  rw [extract, mul_assoc _ (𝔯.holds a), e, ← mul_assoc, mul_assoc _ (seq _), mul_sum, sum_eq_zero fun i _ => ?_, mul_zero,
    zero_mul]
  refine seq_kill (fun j => 𝔯.fork_tab j a.1 _ (t i)) i ?_
  rw [𝔯.fork_congr i a.1 (q := fun _ _ => False) (t i) fun s b f ⟨acc, _, h, x⟩ => ⟨fun k => ?_, False.elim⟩, fork_false,
    zero_mul]
  have := (pair_opens 𝔯 f acc k.1).2
  rw [k.2] at this
  exact (x ▸ h.choose_spec) this
theorem diag_norm (p) (x : 𝔯.X) : ‖𝔯.diag p x‖ ^ 2 = ∑ n, ∑ b, if p n.2 b then ‖x n b‖ ^ 2 else 0 := by
  rw [reg_norm]; exact sum_congr rfl fun n _ => pj_norm _ _
theorem lost_union (W x) : ‖𝔯.lost W x‖ ^ 2 ≤ ∑ j, ‖(𝔯.diag fun _ b => bad 𝔯 j W (𝔯.out b.1) b.2) (𝔯.lost W x)‖ ^ 2 := by
  have z := diag_norm 𝔯 (fun _ b => ¬ ∃ j, bad 𝔯 j W (𝔯.out b.1) b.2) (𝔯.lost W x)
  rw [← Module.End.mul_apply, lost_bad] at z
  have o := diag_norm 𝔯 (fun _ _ => True) (𝔯.lost W x)
  rw [diag_true, Module.End.one_apply] at o
  simp only [diag_norm]
  rw [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero] at z
  refine le_of_le_of_eq ?_ ((congrArg₂ _ rfl z.symm).trans (add_zero _))
  rw [o, sum_comm (t := (univ : Finset 𝔯.N)), ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have nn : ∀ j ∈ univ, 0 ≤ if bad 𝔯 j W (𝔯.out b.1) b.2 then ‖𝔯.lost W x n b‖ ^ 2 else 0 := fun j _ => by
    split_ifs <;> positivity
  rw [if_pos trivial]
  by_cases e : ∃ j, bad 𝔯 j W (𝔯.out b.1) b.2
  · rw [if_neg (not_not.2 e), add_zero]
    obtain ⟨j, e⟩ := e
    exact (if_pos e).ge.trans (single_le_sum nn (mem_univ j))
  · rw [if_pos e]; exact le_add_of_nonneg_left (sum_nonneg nn)
theorem diag_one {L : Type} [Fintype L] (f : 𝔯.Bs → L) : ∑ l, 𝔯.diag (fun _ b => f b = l) = 1 := by
  rw [diag_sum _ _ fun _ _ _ _ _ _ a b => a.symm.trans b, ← diag_true]; exact diag_congr 𝔯 fun _ _ => by simp

/-- The point of round j and the earlier challenges. -/
def past (j : Fin 𝕊.r) (a : 𝕊.Prf) (g : 𝕊.Pt → 𝕊.Val) : 𝕊.Pt × (Fin 𝕊.r → Option 𝕊.Val) :=
  (pt j.castSucc a.1, fun i => if i < j then some (chal a.1 g i.castSucc) else none)
/-- The second stage of the games of step (vi). -/
def tail (j : Fin 𝕊.r) : 𝔯.X →ₗ[ℂ] 𝔯.X := ∑ W, (𝔯.lost W)† * (blk fun _ => 𝔯.stale j) * 𝔯.lost W
/-- Its weight after the full preimages before round t are measured. -/
def level (j : Fin 𝕊.r) (t : ℕ) : ℝ := 𝔯.seen (fun b => (past j (𝔯.out b.1) b.2, 𝔯.before t b)) fun _ => tail 𝔯 j
theorem ev_tail (j x) : ev (tail 𝔯 j) x = ∑ W, ev (blk fun _ => 𝔯.stale j) (𝔯.lost W x) := by
  rw [tail, ev_sum]; exact sum_congr rfl fun W _ => by rw [mul_assoc]; exact ev_conj _ _ _
theorem pt_eq {j : Fin (𝕊.r + 1)} {y y' : 𝕊.Head} : pt j y = pt j y' ↔ y.1 = y'.1 ∧ ∀ i ≤ j, y.2 i = y'.2 i := by
  refine ⟨fun e => ⟨congrArg (·.2.1) e, fun i h => ?_⟩, fun e => ?_⟩
  · simpa [pt, h] using congrFun (congrArg (·.2.2) e) i
  · refine Prod.ext rfl (Prod.ext e.1 (funext fun i => ?_))
    by_cases h : i ≤ j <;> simp [pt, h, e.2 i]
theorem before_eq {t : ℕ} {b b' : 𝔯.Bs} :
    𝔯.before t b = 𝔯.before t b' ↔ ∀ i : Fin (𝕊.r + 1), (i : ℕ) < t → (𝔯.out b.1).2.1 i = (𝔯.out b'.1).2.1 i := by
  simp only [funext_iff, before]
  exact forall_congr' fun i => by by_cases h : (i : ℕ) < t <;> simp [h]
theorem rise_eq (j : Fin 𝕊.r) (t : Fin (𝕊.r + 1)) (h : t ≤ j.castSucc) :
    rise (𝔯.P.valid t) (𝔯.gameLate j t) = level 𝔯 j (t + 1) - level 𝔯 j t := by
  have := 𝔯.game_worlds (fun b => (pt j.castSucc (𝔯.out b.1).1, (𝔯.out b.1).1.2 t,
      (fun i : Fin 𝕊.r => if i < j then some (chal (𝔯.out b.1).1 b.2 i.castSucc) else none), 𝔯.before t b))
    (fun l => l.2.1) (fun b => (𝔯.out b.1).2.1 t) (fun _ => tail 𝔯 j) (V := 𝔯.P.valid t) fun b g => g.1.1 t
  refine (congrArg₂ _ this.2 this.1).trans (congrArg₂ _ ?_ ?_) <;>
    refine 𝔯.seen_congr (fun b b' _ _ => ?_) fun _ => rfl
  · simp only [past, Prod.mk.injEq, before_eq]
    refine ⟨fun ⟨⟨a, _, c, d⟩, e⟩ => ⟨⟨a, c⟩, fun i hi => ?_⟩, fun ⟨⟨a, c⟩, d⟩ =>
      ⟨⟨a, (pt_eq.1 a).2 t h, c, fun i hi => d i (by omega)⟩, d t (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | k
    · exact d i k
    · rwa [Fin.ext k]
  · simp only [past, Prod.mk.injEq]
    exact ⟨fun ⟨a, _, c, d⟩ => ⟨⟨a, c⟩, d⟩, fun ⟨⟨a, c⟩, d⟩ => ⟨a, (pt_eq.1 a).2 t h, c, d⟩⟩
theorem rise_sum (j : Fin 𝕊.r) : ∑ t : Fin (𝕊.r + 1) with 0 < t ∧ t ≤ j.castSucc, rise (𝔯.P.valid t) (𝔯.gameLate j t)
    = level 𝔯 j (j + 1) - level 𝔯 j 1 := by
  rw [sum_congr rfl fun t h => rise_eq 𝔯 j t (mem_filter.1 h).2.2, ← sum_Ico_sub _ (by omega : 1 ≤ (j : ℕ) + 1)]
  refine sum_bij (fun t _ => (t : ℕ)) (fun t h => ?_) (fun _ _ _ _ e => Fin.ext e) (fun n h => ?_) fun _ _ => rfl
  · have := (mem_filter.1 h).2
    rw [Fin.lt_def, Fin.le_def] at this
    exact mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
  · have := mem_Ico.1 h
    exact ⟨⟨n, by omega⟩, mem_filter.2 ⟨mem_univ _, this.1, Nat.le_of_lt_succ this.2⟩, rfl⟩
variable {𝔯}
theorem past_comm (h : 𝔯.Sane) (j c) : (𝔯.diag fun _ b => past j (𝔯.out b.1) b.2 = c) * tail 𝔯 j
    = tail 𝔯 j * 𝔯.diag fun _ b => past j (𝔯.out b.1) b.2 = c := by
  let cut (i : Fin 𝕊.r) (y : 𝕊.Pt) : 𝕊.Pt := (i.castSucc, y.2.1, fun i' => if i' ≤ i.castSucc then y.2.2 i' else none)
  have k := stale_comm h j (fun y g => y.1 = j.castSucc ∧ (y, fun i => if i < j then some (g (cut i y)) else none) = c)
    fun y g v => and_congr_right fun e => by
      rw [show (fun i => if i < j then some (Function.update g y v (cut i y)) else none)
        = fun i => if i < j then some (g (cut i y)) else none from funext fun i => by
          split_ifs with q
          · rw [Function.update_of_ne (show cut i y ≠ y from fun k =>
              (Fin.castSucc_lt_castSucc_iff.2 q).ne ((congrArg Prod.fst k).trans e))]
          · rfl]
  have e : ∀ b : 𝔯.Bs, ((pt j.castSucc (𝔯.out b.1).1).1 = j.castSucc ∧ (pt j.castSucc (𝔯.out b.1).1, fun i =>
      if i < j then some (b.2 (cut i (pt j.castSucc (𝔯.out b.1).1))) else none) = c) ↔ past j (𝔯.out b.1) b.2 = c := fun b => by
    refine (and_iff_right rfl).trans (Eq.congr_left (Prod.ext rfl (funext fun i => ?_)))
    by_cases q : i < j
    · simp only [past, q, if_true, chal]
      refine congrArg _ (congrArg _ (Prod.ext rfl (Prod.ext rfl (funext fun i' => ?_))))
      by_cases s : i' ≤ i.castSucc
      · simp [cut, pt, s, s.trans (Fin.castSucc_le_castSucc_iff.2 q.le)]
      · simp [cut, pt, s]
    · simp [past, q]
  rw [pj_congr e] at k
  have k' : (𝔯.diag fun _ b => past j (𝔯.out b.1) b.2 = c) * (blk fun _ => 𝔯.stale j)
      = (blk fun _ => 𝔯.stale j) * 𝔯.diag fun _ b => past j (𝔯.out b.1) b.2 = c := blk_comm fun _ => k.symm
  rw [tail, mul_sum, sum_mul]
  refine sum_congr rfl fun W _ => ?_
  have c1 := lost_comm 𝔯 (fun a g => past j a g = c) W
  rw [← mul_assoc, ← mul_assoc, comm_adj (𝔯.diag_proj _).sym c1, mul_assoc _ _ (blk _), k', ← mul_assoc, mul_assoc _ _ (𝔯.lost W),
    c1, ← mul_assoc]
theorem level_one (h : 𝔯.Sane) (j) : level 𝔯 j 1 = 𝔯.seen (fun b => lead (𝔯.out b.1)) fun _ => tail 𝔯 j := by
  rw [level, seen_same 𝔯 _ (fun b => (lead (𝔯.out b.1), past j (𝔯.out b.1) b.2)) _ fun b b' => ?_, seen, seen, Fintype.sum_prod_type]
  · refine sum_congr rfl fun l _ => ?_
    rw [← ev_parts (fun c => 𝔯.diag_proj _) (diag_one 𝔯 fun b => past j (𝔯.out b.1) b.2) (past_comm h j)]
    refine sum_congr rfl fun c _ => ?_
    rw [← Module.End.mul_apply, diag_mul]
    refine congrArg _ (LinearMap.congr_fun (diag_congr 𝔯 fun s b => ?_) _)
    rw [Prod.mk.injEq]; tauto
  · simp only [Prod.mk.injEq, before_eq, lead]
    refine ⟨fun ⟨a, d⟩ => ⟨⟨(pt_eq.1 (congrArg Prod.fst a)).1, (pt_eq.1 (congrArg Prod.fst a)).2 0 (Fin.zero_le _),
      d 0 one_pos⟩, a⟩, fun ⟨d, a⟩ => ⟨a, fun i hi => ?_⟩⟩
    rw [show i = 0 from Fin.ext (Nat.lt_one_iff.1 hi)]; exact d.2.2
theorem first_le (h : 𝔯.Sane) (r0 : 0 < 𝕊.r) : ∑ j, level 𝔯 j 1 ≤ 𝕊.r * 𝔯.viewStale viewOf := by
  have any : ∀ x, 𝕊.r * ev 𝔯.staleAny x = ∑ j, ev (blk fun _ => 𝔯.stale j) x := fun x => by
    simp only [staleAny, ev_blk, ev_smul, ev_sum, ← mul_sum]
    rw [mul_inv_cancel_left₀ (Nat.cast_pos.2 r0).ne', sum_comm]
  simp only [level_one h, seen, ev_tail, stale_val, mul_sum, any]
  rw [sum_comm]; refine sum_le_sum fun l _ => ?_
  rw [sum_comm]; refine sum_le_sum fun W _ => sum_le_sum fun j _ => ?_
  rw [lost_ap]; simp only [ext_lead]
  by_cases w : 𝔯.P.Wit l.1 l.2.2 W
  · rw [sum_eq_zero fun a _ => ?_, ev_zero', ev_blk]
    · exact sum_nonneg fun _ _ => (stale_pos h j).nonneg _
    · split_ifs with p q <;> first | rfl | (subst q; exact (p w).elim)
  · refine le_of_eq (congrArg _ (sum_congr rfl fun a _ => ?_))
    split_ifs with p q q <;> first | rfl | (subst q; exact (w p).elim)
theorem bad_le (h : 𝔯.Sane) (j : Fin 𝕊.r) : ∑ W, ‖(𝔯.diag fun _ b => bad 𝔯 j W (𝔯.out b.1) b.2) (𝔯.lost W (𝔯.start 1))‖ ^ 2
    ≤ 2 * level 𝔯 j (j + 1) + 2 * kappa 𝔯.τ0 𝔯.β0 ^ 2 * ε j * 𝔯.lostW := by
  simp only [level, seen, ev_tail]
  rw [sum_comm, lostW_eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun W _ => ?_
  set f : 𝔯.Bs → _ := fun b => (past j (𝔯.out b.1) b.2, 𝔯.before (j + 1) b) with hf
  have split : ∀ p, ‖𝔯.diag p (𝔯.lost W (𝔯.start 1))‖ ^ 2
      = ∑ l, ‖𝔯.diag p (𝔯.lost W ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)))‖ ^ 2 := fun p => by
    rw [← (𝔯.diag_proj p).ev_eq, ← ev_parts (fun c => 𝔯.diag_proj _) (diag_one 𝔯 f) fun _ => diag_comm 𝔯 _ _]
    refine sum_congr rfl fun l _ => ?_
    rw [(𝔯.diag_proj p).ev_eq, ← diag_mul, Module.End.mul_apply, ← Module.End.mul_apply (𝔯.lost W),
      (lost_fix 𝔯 W fun _ g _ => g).2, ← Module.End.mul_apply (𝔯.lost W), ← Module.End.mul_apply _ (𝔯.lost W)]
    exact congrArg (fun T : 𝔯.X →ₗ[ℂ] 𝔯.X => ‖𝔯.diag p (T _)‖ ^ 2) (lost_comm 𝔯 (fun a g => (past j a g,
      fun i : Fin (𝕊.r + 1) => if (i : ℕ) < j + 1 then some (a.2.1 i) else none) = l) W)
  have one := split fun _ _ => True
  simp only [diag_true, Module.End.one_apply] at one
  rw [split, one, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  let q (b : 𝔯.Bs) : Prop := (𝔯.good b ∧ ¬ 𝔯.P.Wit (𝔯.out b.1).1.1 ((𝔯.out b.1).2.1 0) W) ∧ f b = l
  have fix : 𝔯.diag (fun _ => q) (𝔯.lost W ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)))
      = 𝔯.lost W ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)) := by
    have c : (𝔯.diag fun _ b => f b = l) * 𝔯.lost W = 𝔯.lost W * 𝔯.diag fun _ b => f b = l :=
      lost_comm 𝔯 (fun a g => (past j a g,
        fun i : Fin (𝕊.r + 1) => if (i : ℕ) < j + 1 then some (a.2.1 i) else none) = l) W
    rw [← diag_mul _ (fun _ b => 𝔯.good b ∧ ¬ 𝔯.P.Wit (𝔯.out b.1).1.1 ((𝔯.out b.1).2.1 0) W), Module.End.mul_apply,
      ← Module.End.mul_apply _ (𝔯.lost W), c, Module.End.mul_apply, ← Module.End.mul_apply _ (𝔯.lost W),
      (lost_fix 𝔯 W fun _ g w => ⟨g, w⟩).1, ← Module.End.mul_apply (𝔯.diag _), diag_mul,
      diag_congr 𝔯 fun s b => and_iff_right_of_imp And.right]
  generalize 𝔯.lost W ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)) = u at fix ⊢
  by_cases ex : ∃ b, q b; swap
  · rw [diag_congr 𝔯 (q := fun _ _ => False) fun s b => ⟨fun k => ex ⟨b, k⟩, False.elim⟩, diag_false] at fix
    rw [show u = 0 from fix.symm]; simp
  obtain ⟨b₀, q₀⟩ := ex
  have same : ∀ b, q b → f b = f b₀ := fun b k => k.2.trans q₀.2.symm
  have hp : ∀ b, q b → pt j.castSucc (𝔯.out b.1).1 = pt j.castSucc (𝔯.out b₀.1).1 := fun b k => congrArg (·.1.1) (same b k)
  have z : 𝔯.diag (fun _ b => bad 𝔯 j W (𝔯.out b.1) b.2) u = 𝔯.diag (fun _ b => b.2 (pt j.castSucc (𝔯.out b₀.1).1) ∈
      𝔯.P.Bad j (𝔯.out b₀.1).1.1 (𝔯.out b₀.1).2.1 (Fin.init (chal (𝔯.out b₀.1).1 b₀.2)) W) u := by
    rw [← fix, ← Module.End.mul_apply, ← Module.End.mul_apply, diag_mul, diag_mul]
    refine LinearMap.congr_fun (diag_congr 𝔯 fun s b => and_congr_left fun k => ?_) _
    rw [bad, chal, hp b k, (pt_eq.1 (hp b k)).1, 𝔯.P.past j _ _ (𝔯.out b₀.1).2.1 _ (Fin.init (chal (𝔯.out b₀.1).1 b₀.2)) W
      (fun i hi => (before_eq 𝔯).1 (congrArg Prod.snd (same b k)) i (Nat.lt_succ_of_le hi)) fun i hi => ?_]
    exact Option.some.inj ((if_pos hi).symm.trans ((congrFun (congrArg (·.1.2) (same b k)) i).trans (if_pos hi)))
  rw [z, reg_norm, reg_norm u, ev_blk, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => stale_sparse h j _ ?_ _ (𝔯.P.sparse j _ _ _ W q₀.1.2)
  have := congrArg (· n) fix
  rw [← show pj q (u n) = u n from this, ← Module.End.mul_apply, accAt, pj_mul_of' fun b k => ⟨k.1.1, hp b k⟩]
end Late

variable {𝔯}
theorem step_vi (h : 𝔯.Sane) (r0 : 0 < 𝕊.r) : 𝔯.lostW ≤ 2 * (𝕊.r * 𝔯.viewStale viewOf)
    + 2 * ∑ j : Fin 𝕊.r, ∑ t : Fin (𝕊.r + 1) with 0 < t ∧ t ≤ j.castSucc, rise (𝔯.P.valid t) (𝔯.gameLate j t)
    + 2 * kappa 𝔯.τ0 𝔯.β0 ^ 2 * (∑ j, ε j) * 𝔯.lostW := by
  have a := sum_le_sum fun W (_ : W ∈ univ) => lost_union 𝔯 W (𝔯.start 1)
  rw [← lostW_eq, sum_comm] at a
  have b := a.trans (sum_le_sum fun j _ => bad_le h j)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at b
  simp only [rise_sum, sum_sub_distrib]
  linarith [first_le h r0]
theorem late_fair (h : 𝔯.Sane) (j t) : Fair (𝔯.gameLate j t) := by
  have p : Pos (blk fun _ : 𝔯.N => 𝔯.stale j) := ⟨blk_sym fun _ => (stale_pos h j).sym, fun x => by
    rw [ev_blk]; exact sum_nonneg fun _ _ => (stale_pos h j).nonneg _⟩
  refine 𝔯.game_fair _ _ _ (fun _ => Pos.sum _ fun W _ => p.conj (𝔯.lost W)) fun _ x => (ev_tail 𝔯 j x).trans_le ?_
  refine (sum_le_sum fun W _ => ?_).trans ((lost_le 𝔯 x).trans_eq (ev_one x).symm)
  rw [ev_blk, reg_norm]
  exact sum_le_sum fun n _ => (stale_le h j _).trans_eq (ev_one _)
variable (𝔯) in
/-- The adversary of viewGame after the outcome l of its first measurements. -/
def viewerAt (T₀ T₁ : Reg 𝕊.Prf 𝔯.X →ₗ[ℂ] Reg 𝕊.Prf 𝔯.X) (l : 𝕊.St × 𝕊.Dg × 𝕊.Msg) :
    Adv (Reg 𝕊.Prf 𝔯.X) (𝕊.Zm × 𝕊.Rg) 𝕊.Cm 𝕊.k :=
  viewer T₀ T₁ (fun j => blk fun a => 𝔯.forkEq a j) (𝔯.P.U l.2.2) fun j o => blk fun a =>
    (𝔯.Amp j a.1)† * (𝔯.diag fun s b => 𝔯.pair a j s b = o) * 𝔯.Amp j a.1
/-- The adversaries of the two view games are quantum processes, and their start states have weight at most 1. -/
theorem viewer_ok (h : 𝔯.Sane) : (∀ l, (𝔯.viewerAt 1 (1 - 𝔯.back† ∘ₗ 𝔯.back) l).Ok) ∧
    (∀ l, (𝔯.viewerAt 0 (𝔯.back† ∘ₗ 𝔯.staleAny ∘ₗ 𝔯.back) l).Ok) ∧ ∑ l : 𝕊.St × 𝕊.Dg × 𝕊.Msg,
      ‖col (fun a => if (a.1.1, a.1.2 0, a.2.1 0) = l then 𝔯.holds a else 0) (𝔯.start 1)‖ ^ 2 ≤ 1 := by
  have p : ∀ j, Proj (blk fun a => 𝔯.forkEq a j) := fun j => blk_proj fun a => 𝔯.fork_proj _ _ _
  have o := fun j => orth_frame (fun a : 𝕊.Prf => 𝔯.Amp_uni j a.1) fun a =>
    diag_orth 𝔯 (p := fun o s b => 𝔯.pair a j s b = o) fun _ _ _ _ x y => x.symm.trans y
  have a := effect_avg (stale_pos h) (stale_le h)
  have s := effect_blk (ι := 𝔯.N) a.1 a.2
  exact ⟨fun l => viewer_fair effect_one (effect_stop (back_le 𝔯)) _ _ _ p o,
    fun l => viewer_fair effect_zero (effect_after (back_le 𝔯) s.1 s.2) _ _ _ p o,
    (start_wt 𝔯).trans_le (((pj_proj _).le _).trans_eq 𝔯.𝒜.φ_norm)⟩
end Run
end LatticeFold
