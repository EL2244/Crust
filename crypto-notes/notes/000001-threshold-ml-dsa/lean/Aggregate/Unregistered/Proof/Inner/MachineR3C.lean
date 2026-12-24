import Aggregate.Unregistered.Proof.Inner.MachineR3B

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.R3

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  (b : Tab K)

theorem bitE_eq (w : K) (l : Fin 64) :
    (bitE M.β w l : E) = if (wordNat M.β w).testBit l then 1 else 0 := by
  unfold bitE
  simp only [wordNat_testBit]

noncomputable def tab (x y : ℕ) : E :=
  if M.alpha (16 * (x % 2 ^ M.lc) + x / 2 ^ M.lc) = some y then 1 else 0

noncomputable def alphaW (pa p : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ (M.lc + 4)), ∑ y ∈ range (2 ^ (M.l3 + 1)),
    eqv (M.lc + 4) (skip M.lc pa) x * eqv (M.l3 + 1) p y * tab M x y

noncomputable def dT (p : ℕ → E) (l : Fin 64) : E :=
  extHalves M.l3 (drop 1 p) (p (M.l3 + 1)) fun π j =>
    bitE M.β (M.c3 b π (j / 8 / 2 ^ M.le) (j / 8 % 2 ^ M.le) (j % 8)) l

noncomputable def Lx (ml : E) (p : ℕ → E) : E :=
  ∑ k ∈ range 23, ml ^ k * (point (dT M b p) k + p 0 * (point (dT M b p) k + point (dT M b p) (k + 32)))

noncomputable def QL (pa : ℕ → E) (ml : E) (p : ℕ → E) : E :=
  alphaW M pa p * eq1 (pa M.lc) (p (M.l3 + 1)) * Lx M b ml p

noncomputable def bitL (π : Fin 2) (a k : ℕ) : E := if (M.limbAt b π a).testBit k then 1 else 0

theorem aff_alpha (pa : ℕ → E) :
    AffOn (Set.Iio (M.l3 + 2)) fun p => alphaW M pa p * eq1 (pa M.lc) (p (M.l3 + 1)) := by
  refine aff_mul (s := Set.Iio (M.l3 + 1)) (t := {M.l3 + 1}) ?_ ?_ ?_ ?_ ?_
  · exact AffOn.sum _ fun x _ => AffOn.sum _ fun y _ =>
      ((AffOn.eqv (M.l3 + 1) y).const_mul _).mul_const _
  · exact (AffOn.const _ (1 + pa M.lc)).add (AffOn.coord _)
  · intro k hk h; simp at hk h; omega
  · intro k hk; simp at hk ⊢; omega
  · intro k hk; simp at hk ⊢; omega

theorem aff_dT (k : ℕ) :
    AffOn (Set.Ico 1 (1 + (M.l3 + 1))) fun p : ℕ → E => point (dT M b p) k := by
  by_cases hk : k < 64
  · simp only [point, dif_pos hk]
    have := (aff_ext' (M.l3 + 1) fun y => (bitE M.β (M.c3 b (half M.l3 y)
      (y % 2 ^ M.l3 / 8 / 2 ^ M.le) (y % 2 ^ M.l3 / 8 % 2 ^ M.le) (y % 2 ^ M.l3 % 8)) ⟨k, hk⟩ : E)).drop 1
    convert this using 2 with p
    unfold dT
    rw [show p (M.l3 + 1) = drop 1 p M.l3 by unfold drop; rw [add_comm], extHalves_flat]
  · simp only [point, dif_neg hk]
    exact AffOn.const _ _

theorem aff_Lx (ml : E) : AffOn (Set.Iio (M.l3 + 2)) (Lx M b ml) := by
  have hs : Set.Ico 1 (1 + (M.l3 + 1)) ⊆ Set.Iio (M.l3 + 2) := fun k hk => by
    simp at hk ⊢; omega
  refine AffOn.sum _ fun k _ => AffOn.const_mul (((aff_dT M b k).mono hs).add ?_) _
  refine aff_mul (AffOn.coord 0) ((aff_dT M b k).add (aff_dT M b (k + 32))) ?_ ?_ hs
  · intro k hk h; simp at hk h; omega
  · intro k hk; simp at hk ⊢; omega

theorem deg_QL (pa : ℕ → E) (ml : E) : MDeg 2 (QL M b pa ml) :=
  (mdeg_of_aff (aff_alpha M pa)).mul (mdeg_of_aff (aff_Lx M b ml))

theorem reads_QL (pa : ℕ → E) (ml : E) : Reads (M.l3 + 2) (QL M b pa ml) := fun p p' h => by
  unfold QL
  rw [(aff_alpha M pa).reads p p' h, (aff_Lx M b ml).reads p p' h]

theorem QL_bits (pa : ℕ → E) (ml : E) {a : ℕ} (ha : a < 2 ^ (M.l3 + 1)) (π : Fin 2) {P : ℕ → E}
    (hP : ∀ k < M.l3 + 1, P k = bitsOf a k) (hπ : P (M.l3 + 1) = if π = 0 then 0 else 1) :
    QL M b pa ml P = (∑ x ∈ range (2 ^ (M.lc + 4)), eqv (M.lc + 4) (skip M.lc pa) x * tab M x a) *
      (if π = 0 then 1 + pa M.lc else pa M.lc) * ∑ k ∈ range 23, ml ^ k * bitL M b π a k := by
  have hd : ∀ l, l < 64 → point (dT M b P) l = if (wordNat M.β (M.c3 b π (a / 16 / 2 ^ M.le)
      (a / 16 % 2 ^ M.le) (a / 2 % 8))).testBit l then 1 else 0 := by
    intro l hl
    simp only [point, dif_pos hl]
    unfold dT extHalves
    rw [sum_eqv_of_bits (x := a / 2) (by rw [pow_succ] at ha; omega) fun k hk => by
      unfold drop
      rw [hP _ (by omega), add_comm]
      simp only [bitsOf, Nat.testBit_add_one], hπ]
    simp only [bitE_eq, show a / 2 / 8 = a / 16 by omega]
    fin_cases π
    · simp
    · simp [CharTwo.add_self_eq_zero]
  unfold QL
  congr 1
  · congr 1
    · refine sum_congr rfl fun x _ => ?_
      simp only [mul_assoc]
      rw [← mul_sum, sum_eqv_of_bits ha hP]
    · rw [hπ]
      unfold eq1
      split
      · rw [add_zero]
      · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    congr 1
    rw [hd k (by omega), hd (k + 32) (by omega), hP 0 (by omega)]
    unfold bitL Rm.limbAt
    rw [limb_testBit _ _ _ hk]
    simp only [bitsOf, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [h]
    · simp only [h, decide_true, if_true, one_mul, mul_one]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem bk_slots (hM : M.Ok) (k : ℕ) (pa : ℕ → E) :
    ext (nr M + 4) (Bk M b k) pa = ∑ x ∈ range (2 ^ (M.lc + 4)), eqv (M.lc + 4) (skip M.lc pa) x *
      ∑ a ∈ range (2 ^ (M.l3 + 1)),
        tab M x a * ((1 + pa M.lc) * bitL M b 0 a k + pa M.lc * bitL M b 1 a k) := by
  let Bs : ℕ → Fin 2 → ℕ → E := fun j π c =>
    match M.alpha (16 * c + j) with
    | some a => bitL M b π a k
    | none => 0
  rw [ext_add]
  refine Eq.trans ?_ (ext_add M.lc 4 _ (skip M.lc pa)).symm
  refine sum_congr rfl fun j _ => ?_
  congr 1
  · refine eqv_congr (fun i _ => ?_) j
    unfold drop skip nr
    rw [if_neg (by omega)]
    congr 1
    omega
  · have h1 : ext (nr M) (fun l => (Bk M b k (2 ^ nr M * j + l) : E)) pa =
        extHalves M.lc pa (pa M.lc) (Bs j) := by
      rw [extHalves_flat]
      refine ext_congr (fun _ _ => rfl) fun y hy => ?_
      unfold Bk
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hy, add_zero]
      rfl
    rw [h1]
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    congr 1
    · exact eqv_congr (fun i hi => (if_pos hi).symm) c
    · simp only [tab, Bs]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hc, add_zero]
      rcases h : M.alpha (16 * c + j) with _ | a
      · simp
      · have := hM.ranges.2.1 _ _ h
        simp only [Option.some.injEq, ite_mul, one_mul, zero_mul]
        rw [sum_ite_eq, if_pos (mem_range.2 this)]

theorem limbs_total (hM : M.Ok) (pa : ℕ → E) (ml : E) (p : ℕ → E) :
    wSum wtOne (QL M b pa ml) (List.range (M.l3 + 2)).reverse p =
      ∑ k ∈ range 23, ml ^ k * ext (nr M + 4) (Bk M b k) pa := by
  rw [wSum_one (List.reverse_perm _) (reads_QL M b pa ml), sum_pow_succ]
  have h1 : ∀ a ∈ range (2 ^ (M.l3 + 1)),
      QL M b pa ml (bitsOf a) + QL M b pa ml (bitsOf (2 ^ (M.l3 + 1) + a)) =
      ∑ k ∈ range 23, ∑ x ∈ range (2 ^ (M.lc + 4)), ml ^ k * (eqv (M.lc + 4) (skip M.lc pa) x *
        (tab M x a * ((1 + pa M.lc) * bitL M b 0 a k + pa M.lc * bitL M b 1 a k))) := by
    intro a ha
    have ha := mem_range.1 ha
    rw [QL_bits M b pa ml ha 0 (fun _ _ => rfl) (by simp [bitsOf, testBit_low ha]),
      QL_bits M b pa ml ha 1 (fun k hk => by simp only [bitsOf, testBit_add_lt a hk])
        (by simp [bitsOf, testBit_high ha])]
    simp only [if_true, one_ne_zero, if_false]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [bk_slots M b hM, mul_sum, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]

theorem alpha_holds {D : Data E} (hD : M.Wired D) (pa lp : ℕ → E) (va : E) :
    (⟨3, skip M.lc pa, lp, va⟩ : Leaving E).Holds D ↔ alphaW M pa lp = va := by
  unfold Leaving.Holds alphaW tab
  simp only [hD.1.2.2.1, hD.2.1.2.2.1, fun x y => (hD.2.2 x y).2.2.1]

variable [Fintype E]

noncomputable def limbsT (pa bb : ℕ → E) (v : E) (xp : ℕ → E) : Prot (CellOut E) :=
  draw E fun ml =>
  (machRounds plainRound ((List.range (M.l3 + 2)).reverse) (∑ k ∈ range 23, ml ^ k * bb k)).bind
    fun l =>
  send (E × (Fin 64 → E)) fun vd =>
  check (vd.1 * eq1 (pa M.lc) (l.2 (M.l3 + 1)) * ∑ k ∈ range 23, ml ^ k *
    (point vd.2 k + l.2 0 * (point vd.2 k + point vd.2 (k + 32))) = l.1) <|
  ret ⟨v, vd.1, xp, pa, l.2, vd.2⟩

variable {M b} {η : ℕ → E} {D : Data E}

theorem limbs_sound (hM : M.Ok) (hD : M.Wired D) {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ)
    (pa bb : ℕ → E) (v : E) (xp : ℕ → E) {k₀ : ℕ} (hk : k₀ < 23)
    (h : bb k₀ ≠ ext (nr M + 4) (Bk M b k₀) pa) :
    Doomed (ENNReal.ofReal κ) (M.R3True D η b) (limbsT M pa bb v xp) := by
  refine doomed_draw_of _ ((chance_monomials 23 (fun i => i)
    (fun k => bb k + ext (nr M + 4) (Bk M b k) pa) 22 (fun i hi => by omega) (fun _ _ _ _ h => h) hk
    (by rwa [Ne, add_eq_zero'])).trans (small (by norm_num) hκ)) fun ml hml => ?_
  refine Doomed.bind (fun l hl => ?_) (over_sound plain_sound (deg_QL M b pa ml)
    (small (d := 2) (by norm_num) hκ) (List.nodup_reverse.2 List.nodup_range) _ ?_)
  · intro vd
    rw [doomed_check]
    rintro hc ⟨-, hd, ha⟩
    apply hl
    rw [alpha_holds M hD] at ha
    have hd' : vd.2 = dT M b l.2 := funext hd
    dsimp only at ha
    rw [← hc, ← ha, hd']
    rfl
  · rw [limbs_total M b hM]
    intro he
    apply hml
    simp only [Set.mem_ofPred_eq, mul_add, sum_add_distrib]
    exact add_eq_zero'.2 he

theorem limbs_bad {κ : ENNReal} (pa bb : ℕ → E) (v : E) (xp : ℕ → E)
    (h : v ≠ ext (nr M + 4) (U M η b) xp) : Doomed κ (M.R3True D η b) (limbsT M pa bb v xp) := by
  refine all_draw fun ml => all_bind _ fun l vd => ?_
  rw [doomed_check]
  rintro - ⟨hv, -⟩
  exact h ((vtrue_iff M η b _).1 hv)

theorem limbs_live (hM : M.Ok) (hD : M.Wired D) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (pa xp : ℕ → E) :
    ¬ Doomed (ENNReal.ofReal δ) (M.R3True D η b)
      (limbsT M pa (fun k => ext (nr M + 4) (Bk M b k) pa) (ext (nr M + 4) (U M η b) xp) xp) := by
  refine nd_all_draw h0 h1 fun ml => ?_
  refine nd_bind (fun l hl => ?_) (over_live' plain_live (deg_QL M b pa ml) h0 h1
    (List.nodup_reverse.2 List.nodup_range) _ (limbs_total M b hM pa ml _).symm)
  refine nd_send (alphaW M pa l.2, dT M b l.2) (nd_check hl.symm ?_)
  rw [doomed_ret, not_not]
  exact ⟨(vtrue_iff M η b _).2 rfl, fun _ => rfl, (alpha_holds M hD _ _ _).2 rfl⟩

end Aggregate.Iop.Inner.Any.R3
