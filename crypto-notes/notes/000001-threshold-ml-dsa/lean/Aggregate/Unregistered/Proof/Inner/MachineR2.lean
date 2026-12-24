import Aggregate.Inner.Proof.Machine.R2
import Aggregate.Unregistered.Proof.Inner.MachineBase
open Aggregate.Iop.Inner.MachineA

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Any

namespace MA

export Aggregate.Iop.Inner.MachineA (disj)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  (η : ℕ → E) (b : Tab K)

noncomputable def mcTab (i p : ℕ) : E :=
  flat M.lmc (fun π r => (M.gamma (32 * (M.mc + r) + p)).elim 1 (M.Cc η b π)) i

theorem LT_eq (π : Fin 2) (ρ : ℕ) :
    M.LT η b π ρ = ∏ i ∈ range 32, (M.gamma (32 * ρ + i)).elim 1 (M.Cc η b π) := by
  unfold Rm.LT Rm.ltVec
  rw [mono_sum]
  refine prod_congr rfl fun i _ => ?_
  rcases M.gamma (32 * ρ + i) with _ | c
  · exact mono_zero η
  · rfl

theorem lm_eq (x : ℕ → E) :
    ext2 (M.lmc + 1) 0 (top 5 (mcTab M η b)) (fun k => if k < M.lmc then x k else x M.lr) =
      extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r) := by
  have e := extHalves_flat M.lmc (fun k => if k < M.lmc then x k else x M.lr)
    fun π r => M.LT η b π (M.mc + r)
  simp only [lt_irrefl, if_false] at e
  have e' : extHalves M.lmc (fun k => if k < M.lmc then x k else x M.lr) (x M.lr)
      (fun π r => M.LT η b π (M.mc + r)) =
      extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r) :=
    sum_congr rfl fun r _ => by rw [eqv_congr (p' := x) (fun k hk => if_pos hk) r]
  rw [← e', e, ext2]
  refine sum_congr rfl fun i _ => ?_
  simp only [pow_zero, range_one, sum_singleton, top_five, eqv, range_zero, prod_empty, mul_one]
  congr 1
  simp only [mcTab, flat, LT_eq]
  split_ifs <;> rfl

noncomputable def cell1 (y : E) (c : ℕ) : E := (1 + y) * (M.Cc η b 0 c + 1) + y * (M.Cc η b 1 c + 1)

theorem value_eq {D : Data E} (hM : M.Ok) (hD : M.Wired D) (P : ℕ → E) :
    ext2 (M.lmc + 1) 5 (mcTab M η b) P + 1 = ∑ c ∈ range (2 ^ M.lc),
      colW (M.lmc + 5) (D.tab 1) (skip M.lmc P) c * cell1 M η b (P M.lmc) c := by
  have e := wire_sum (a := M.lmc) (k := 5) (c := M.lc) (fun l h => M.gamma (32 * (M.mc + l) + h))
    (fun _ _ y hy => hM.ranges.1 _ y hy) (tab := D.tab 1) (fun x y => (hD.2.2 x y).1) P
    fun π c => M.Cc η b π c + 1
  simp only [cell1]
  rw [e, ext2, sum_comm]
  have one := sum_eqv_one 5 (drop (M.lmc + 1) P)
  refine (congrArg (_ + ·) one.symm).trans ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have e1 := extHalves_flat M.lmc P fun π r => (M.gamma (32 * (M.mc + r) + h)).elim 1 (M.Cc η b π)
  have e2 := extHalves_one M.lmc P (P M.lmc)
    fun π r => (M.gamma (32 * (M.mc + r) + h)).elim 1 (M.Cc η b π)
  have e3 : (extHalves M.lmc P (P M.lmc) fun π l =>
      (M.gamma (32 * (M.mc + l) + h)).elim 0 fun c => M.Cc η b π c + 1) =
      (extHalves M.lmc P (P M.lmc) fun π r =>
        (M.gamma (32 * (M.mc + r) + h)).elim 1 (M.Cc η b π)) + 1 := by
    rw [e2]
    refine sum_congr rfl fun r _ => ?_
    beta_reduce
    rcases M.gamma (32 * (M.mc + r) + h) with _ | c <;> simp [self_add]
  rw [e3, e1, mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [mcTab]
  change _ * eqv 5 (drop (M.lmc + 1) P) h * _ = _
  ring

theorem LT_row (hM : M.Ok) (π : Fin 2) (ρ : ℕ) : M.LT η b π ρ + 1 =
    (if Rm.In M.mc M.lmc ρ then M.LT η b π ρ + 1 else 0) +
    (if Rm.In M.we (M.n + 2) ρ then M.Cc η b π (M.wec + (ρ - M.we)) + 1 else 0) +
    (if M.WkOut then (if Rm.In M.wk M.n ρ then M.Cc η b π (M.wkc + (ρ - M.wk)) + 1 else 0)
      else 0) +
    (if Rm.In M.wa (M.n + 3) ρ then M.Cc η b π (M.wac + (ρ - M.wa)) + 1 else 0) := by
  have a1 := disj (ρ := ρ) hM.apart.1
  have a2 := fun h => disj (ρ := ρ) (hM.apart.2.1 h).1
  have a3 := fun h => disj (ρ := ρ) (hM.apart.2.1 h).2
  have a4 := disj (ρ := ρ) hM.apart.2.2.1
  have a5 := disj (ρ := ρ) hM.apart.2.2.2.1
  have a6 := disj (ρ := ρ) hM.apart.2.2.2.2
  by_cases hm : Rm.In M.mc M.lmc ρ
  · have h1 : ¬ Rm.In M.we (M.n + 2) ρ := fun h => a1 ⟨h, hm⟩
    have h3 : ¬ Rm.In M.wa (M.n + 3) ρ := fun h => a6 ⟨h, hm⟩
    by_cases hk : M.WkOut
    · have h2 : ¬ Rm.In M.wk M.n ρ := fun h => a3 hk ⟨h, hm⟩
      simp [hm, h1, h2, h3]
    · simp [hm, h1, hk, h3]
  · have hc := hM.closed ρ hm
    have e : M.LT η b π ρ = (M.gamma (32 * ρ + 0)).elim 1 (M.Cc η b π) := by
      rw [LT_eq, Finset.prod_eq_single 0]
      · intro i hi hne; rw [hc i (mem_range.1 hi)]; simp [hne]
      · simp
    rw [e, hc 0 (by norm_num)]
    by_cases he : Rm.In M.we (M.n + 2) ρ
    · have h3 : ¬ Rm.In M.wa (M.n + 3) ρ := fun h => a4 ⟨h, he⟩
      by_cases hk : M.WkOut
      · have h2 : ¬ Rm.In M.wk M.n ρ := fun h => a2 hk ⟨he, h⟩
        simp [hm, he, h2, h3]
      · simp [hm, he, hk, h3]
    · by_cases h3 : Rm.In M.wa (M.n + 3) ρ
      · have h2 : ¬ Rm.In M.wk M.n ρ := fun h => a5 ⟨h3, h⟩
        simp [hm, he, h2, h3]
      · by_cases hk : M.WkOut
        · by_cases h2 : Rm.In M.wk M.n ρ <;> simp [hm, he, hk, h2, h3, self_add]
        · simp [hm, he, hk, h3, self_add]

def blk (x pc : ℕ → E) (f l c₀ : ℕ) : E :=
  eqv (M.lr - l) (drop l x) (f >>> l) * eqv (M.lc - l) (drop l pc) (c₀ >>> l) * eqPt l x pc

noncomputable def w1 (x pc : ℕ → E) : E :=
  blk M x pc M.we (M.n + 2) M.wec + (if M.WkOut then blk M x pc M.wk M.n M.wkc else 0) +
    blk M x pc M.wa (M.n + 3) M.wac

theorem aff_blk (x : ℕ → E) {l : ℕ} (hl : l ≤ M.lc) (f c₀ : ℕ) :
    AffOn (Set.Iio M.lc) fun pc => blk M x pc f l c₀ :=
  aff_congr ((aff_point hl x (c₀ >>> l)).const_mul (eqv (M.lr - l) (drop l x) (f >>> l)))
    fun p => by simp only [blk]; ring

theorem aff_w1 (hM : M.Ok) (x : ℕ → E) : AffOn (Set.Iio M.lc) (w1 M x) := by
  have h : M.n + 3 ≤ M.lc := hM.sizes.2.2.2.2.2.2.1
  have ha := aff_blk M x h M.wa M.wac
  have he := aff_blk M x (l := M.n + 2) (by omega) M.we M.wec
  by_cases hk : M.WkOut
  · exact aff_congr ((he.add (aff_blk M x (l := M.n) (by omega) M.wk M.wkc)).add ha)
      fun p => by simp only [w1, if_pos hk]
  · exact aff_congr (he.add ha) fun p => by simp only [w1, if_neg hk, add_zero]

theorem sum_blk (x : ℕ → E) {f l c₀ : ℕ} (hf : M.Block f l) (hd : 2 ^ l ∣ c₀)
    (hc : c₀ + 2 ^ l ≤ 2 ^ M.lc) (G : ℕ → E) :
    ∑ c ∈ range (2 ^ M.lc), blk M x (bitsOf c) f l c₀ * G c =
      ∑ ρ ∈ range (2 ^ M.lr), eqv M.lr x ρ * (if Rm.In f l ρ then G (c₀ + (ρ - f)) else 0) := by
  rw [ext_block hf.1 hf.2]
  simp only [Nat.add_sub_cancel_left]
  rw [← sum_point hd hc x G, mul_sum]
  exact sum_congr rfl fun c _ => by simp only [blk]; ring

theorem lt_split (hM : M.Ok) (x : ℕ → E) (y : E) :
    extHalves M.lr x y (M.LT η b) + 1 +
      eqv (M.lr - M.lmc) (drop M.lmc x) (M.mc >>> M.lmc) *
        ((extHalves M.lmc x y fun π r => M.LT η b π (M.mc + r)) + 1) =
      ∑ c ∈ range (2 ^ M.lc), w1 M x (bitsOf c) * cell1 M η b y c := by
  obtain ⟨bwe, bwk, bwa, -, bmc, -, -⟩ := hM.blocks
  have e1 := ext_block bmc.1 bmc.2 x
    fun ρ => (1 + y) * (M.LT η b 0 ρ + 1) + y * (M.LT η b 1 ρ + 1)
  have e2 := sum_blk M x bwe hM.cells.1 hM.cells.2.1 (cell1 M η b y)
  have e4 := sum_blk M x bwa hM.cells.2.2.2.1 hM.cells.2.2.2.2 (cell1 M η b y)
  rw [extHalves_one, extHalves_one, ← e1, ← sum_add_distrib]
  by_cases hk : M.WkOut
  · have e3 := sum_blk M x bwk (hM.cells.2.2.1 hk).1 (hM.cells.2.2.1 hk).2 (cell1 M η b y)
    simp only [w1, if_pos hk, add_mul]
    rw [sum_add_distrib (f := fun c => _ + _) (g := fun c => blk M x (bitsOf c) _ _ _ * _), sum_add_distrib
      (f := fun c => blk M x (bitsOf c) _ _ _ * _), e2, e3, e4, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ρ _ => ?_
    have r0 := LT_row M η b hM 0 ρ
    have r1 := LT_row M η b hM 1 ρ
    rw [if_pos hk] at r0 r1
    simp only [cell1]
    split_ifs at r0 r1 ⊢ <;> first
      | linear_combination (eqv M.lr x ρ * (1 + y)) * r0 + (eqv M.lr x ρ * y) * r1
      | linear_combination (eqv M.lr x ρ * (1 + y)) * r0 + (eqv M.lr x ρ * y) * r1 +
          (eqv M.lr x ρ * ((1 + y) * (M.LT η b 0 ρ + 1) + y * (M.LT η b 1 ρ + 1))) *
            (two_zero (E := E))
  · simp only [w1, if_neg hk, add_zero, add_mul]
    rw [sum_add_distrib (f := fun c => blk M x (bitsOf c) _ _ _ * _), e2, e4, ← sum_add_distrib]
    refine sum_congr rfl fun ρ _ => ?_
    have r0 := LT_row M η b hM 0 ρ
    have r1 := LT_row M η b hM 1 ρ
    rw [if_neg hk] at r0 r1
    simp only [cell1]
    split_ifs at r0 r1 ⊢ <;> first
      | linear_combination (eqv M.lr x ρ * (1 + y)) * r0 + (eqv M.lr x ρ * y) * r1
      | linear_combination (eqv M.lr x ρ * (1 + y)) * r0 + (eqv M.lr x ρ * y) * r1 +
          (eqv M.lr x ρ * ((1 + y) * (M.LT η b 0 ρ + 1) + y * (M.LT η b 1 ρ + 1))) *
            (two_zero (E := E))

noncomputable def wt2 (D : Data E) (x P : ℕ → E) (lam : E) (pc : ℕ → E) : E :=
  eq1 (x M.lr) (pc M.lc) * w1 M x pc +
    lam * (eq1 (P M.lmc) (pc M.lc) * wireExt (M.lmc + 5) M.lc (D.tab 1) (skip M.lmc P) pc)

theorem aff_wt2 (hM : M.Ok) (D : Data E) (x P : ℕ → E) (lam : E) :
    AffOn (Set.Iio (M.lc + 1)) (wt2 M D x P lam) :=
  (aff_half (aff_w1 M hM x) _).add ((aff_half (aff_wireExt _ _ _ _) _).const_mul lam)

theorem aff_cell : AffOn (Set.Iio (M.lc + 1))
    fun pc : ℕ → E => extHalves M.lc pc (pc M.lc) (M.Cc η b) + 1 :=
  (aff_extHalves M.lc _).add (AffOn.const _ 1)

theorem cube2 {D : Data E} (hM : M.Ok) (hD : M.Wired D) (x P : ℕ → E) (lam : E) :
    ∑ c ∈ range (2 ^ (M.lc + 1)), wt2 M D x P lam (bitsOf c) *
        (extHalves M.lc (bitsOf c) (bitsOf c M.lc) (M.Cc η b) + 1) =
      (extHalves M.lr x (x M.lr) (M.LT η b) + 1 +
        eqv (M.lr - M.lmc) (drop M.lmc x) (M.mc >>> M.lmc) *
          ((extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r)) + 1)) +
      lam * (ext2 (M.lmc + 1) 5 (mcTab M η b) P + 1) := by
  simp only [wt2, add_mul, mul_assoc lam]
  rw [sum_add_distrib, ← mul_sum, half_cube (reads_of_aff (aff_w1 M hM x)),
    half_cube (reads_of_aff (aff_wireExt _ _ _ _)), lt_split M η b hM, value_eq M η b hM hD]
  congr 2
  exact sum_congr rfl fun c hc => by rw [wireExt_bits (mem_range.1 hc)]; rfl

end MA

open Aggregate.Iop.Inner.Any.MA in
theorem r2_owes (hW : DenseWithStmt) (hL : DenseLiveStmt) (K E : Type) [Field K]
    [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] : R2Owes K E := by
  intro M D η b x lt hM hD
  have h3 : 3 ≤ M.lmc + 1 := by have := hM.sizes; omega
  have hh := fun pr pc v => wire_holds (D := D) (ty := 1) hD.1.1 hD.2.1.1 pr pc v
  refine ⟨fun κ hκ hne lm => ?_, fun δ h0 hδ hlt => ?_⟩
  · have k1 : (1 : ℚ) / Fintype.card E ≤ κ := small_le hκ (by norm_num)
    have hq : (0 : ℚ) ≤ 1 / Fintype.card E := (one_div_pos.2 (Front.card_pos (E := E))).le
    let R : E × (ℕ → E) → E → Prop := fun o lam =>
      lt + 1 + eqv (M.lr - M.lmc) (drop M.lmc x) (M.mc >>> M.lmc) * (lm + 1) + lam * (o.1 + 1) =
      (extHalves M.lr x (x M.lr) (M.LT η b) + 1 +
        eqv (M.lr - M.lmc) (drop M.lmc x) (M.mc >>> M.lmc) *
          ((extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r)) + 1)) +
      lam * (ext2 (M.lmc + 1) 5 (Any.MA.mcTab M η b) o.2 + 1)
    refine Doomed.bind (R := fun o => R o.1 o.2) (fun ol hol => ?_) ?_
    · refine Doomed.bind (fun r hr => ?_)
        (plain_rounds_sound (Any.MA.aff_wt2 M hM D x ol.1.2 ol.2) (Any.MA.aff_cell M η b)
          (small_le hκ (by norm_num)) (by rw [Any.MA.cube2 M η b hM hD]; exact hol))
      refine fun v => doomed_check.2 fun hc => doomed_ret.2 fun ht => hr ?_
      obtain ⟨t1, t2⟩ := ht
      have t2' := (hh _ _ _).1 t2
      simp only at t1 t2'
      rw [← hc, ← t1, Any.MA.wt2, t2']
      change (eq1 (x M.lr) (r.2 M.lc) * Any.MA.w1 M x r.2 + _) * _ = _
      linear_combination (-(eq1 (x M.lr) (r.2 M.lc) * Any.MA.w1 M x r.2 +
        ol.2 * eq1 (ol.1.2 M.lmc) (r.2 M.lc) * v.1)) * (two_zero (E := E))
    · by_cases hlm : lm = extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r)
      · refine denseWith_end _ _ _ (hq.trans k1) R (fun o => (chance_line (Or.inl ?_)).trans k1) _
        rw [hlm]; exact fun e => hne (add_right_cancel (add_right_cancel e))
      · refine hW E E (M.lmc + 1) 0 5 κ (1 / Fintype.card E) (Any.MA.mcTab M η b) R _ h3 (by norm_num)
          (small_le hκ (by norm_num)) hq ?_
          (fun o ho => chance_line (Or.inr fun e => ho (add_right_cancel e))) ?_
        · rw [← add_div]; exact small_le hκ (by norm_num)
        · rw [Any.MA.lm_eq]; exact hlm
  · have h1 := lt_one_of hδ
    refine nd_send (extHalves M.lmc x (x M.lr) fun π r => M.LT η b π (M.mc + r)) ?_
    refine nd_bind (fun ol hol => ?_)
      ((hL E E (M.lmc + 1) 0 5 δ (Any.MA.mcTab M η b) _ h3 h0 h1 (Any.MA.lm_eq M η b x).symm).2 (by norm_num))
    refine nd_bind (fun r hr => ?_)
      (plain_rounds_live (Any.MA.aff_wt2 M hM D x ol.1.2 ol.2) (Any.MA.aff_cell M η b) h0 h1
        (by rw [Any.MA.cube2 M η b hM hD, hlt, hol]))
    refine nd_send (wireExt (M.lmc + 5) M.lc (D.tab 1) (skip M.lmc ol.1.2) r.2,
      extHalves M.lc r.2 (r.2 M.lc) (M.Cc η b) + 1) (nd_check ?_ fun hd => hd ⟨?_, (hh _ _ _).2 rfl⟩)
    · rw [hr]; simp only [Any.MA.wt2, Any.MA.w1, Any.MA.blk]; ring
    · simp only [add_assoc, self_add, add_zero]

end Aggregate.Iop.Inner.Any
