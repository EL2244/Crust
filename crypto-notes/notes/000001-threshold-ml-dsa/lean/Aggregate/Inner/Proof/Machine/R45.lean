import Aggregate.Inner.Proof.Machine.R0
import Aggregate.Inner.Proof.Machine.R3A
import Aggregate.Inner.Proof.Machine.W

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.R45

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.MachineA

set_option linter.unusedSectionVars false

section Blocks
variable {E : Type} [Field E] [CharP E 2]

theorem extHalves_congr {m : ℕ} (p : ℕ → E) (y : E) {T T' : Fin 2 → ℕ → E}
    (h : ∀ π, ∀ x < 2 ^ m, T π x = T' π x) : extHalves m p y T = extHalves m p y T' :=
  sum_congr rfl fun x hx => by rw [h 0 x (mem_range.1 hx), h 1 x (mem_range.1 hx)]

def blkA (m : ℕ) (p : ℕ → E) (l f : ℕ) (y : E) (q : ℕ → E) : E :=
  eq1 y (q m) * (eqPt l p q * eqv (m - l) (drop l q) (f >>> l))

theorem aff_blkA {m l : ℕ} (hl : l ≤ m) (p : ℕ → E) (f : ℕ) (y : E) :
    AffOn (Set.Iio (m + 1)) (blkA m p l f y) := aff_half (aff_point hl p _) y

theorem cube_blkA {m f l : ℕ} (hd : 2 ^ l ∣ f) (h : f + 2 ^ l ≤ 2 ^ m) (p : ℕ → E) (y : E)
    (T : Fin 2 → ℕ → E) :
    ∑ c ∈ range (2 ^ (m + 1)), blkA m p l f y (bitsOf c) *
        (extHalves m (bitsOf c) (bitsOf c m) T + 1) =
      extHalves l p y (fun π r => T π (f + r)) + 1 := by
  refine (half_cube (reads_of_aff (aff_point (le_of_block h) p (f >>> l))) y T).trans ?_
  rw [extHalves_one]
  exact sum_point hd h p fun c => (1 + y) * (T 0 c + 1) + y * (T 1 c + 1)

end Blocks

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  (η : ℕ → E) (b : Tab K)

theorem lr_lt (hM : M.Ok) : M.lr + 1 ≤ M.lv1 := by
  have h1 : M.lm ≤ M.lr := le_of_block hM.blocks.2.2.2.2.1.2
  have h2 : 2 ^ (M.hb + 1) + 8 ≤ 2 ^ M.cut := Nat.le_pow_clog (by norm_num) _
  have h3 : M.hb + 1 < M.cut := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  unfold Rm.lv1
  unfold Rm.hb at h3
  omega

theorem V1_rt (π : Fin 2) {x : ℕ} (hx : x < 2 ^ M.lr) : M.V1 η b π x = M.Rt η b π x := by
  unfold Rm.V1 Rm.Rt
  congr 1
  funext t
  exact if_pos hx

theorem V1_rk (π : Fin 2) {x : ℕ} (hx : x < 2 ^ M.lr) :
    M.V1 η b π (2 ^ M.lr + x) = M.Rk η b π x := by
  unfold Rm.V1 Rm.Rk
  congr 1
  funext t
  unfold Rm.baseVec
  rw [if_neg (by omega), if_pos (by rw [pow_succ]; omega), Nat.add_sub_cancel_left]

noncomputable def vT (xp : ℕ → E) : E := ∑ j ∈ range 16, eqv 4 (drop (M.lc + 1) xp) j *
  extHalves M.lc xp (xp M.lc) fun π x => M.slotBase η b π x j

noncomputable def rtAt (f l : ℕ) (p : ℕ → E) (y : E) : E :=
  extHalves l p y fun π x => M.Rt η b π (f + x)

noncomputable def wt5 (D : Data E) (o : B2 E) (lo : LinkOut E) (xp pk : ℕ → E) (lam : E)
    (q : ℕ → E) : E :=
  eq1 (xp M.lc) (q M.lv1) * wireExt (M.lc + 4) M.lv1 (D.tab 2) (skip M.lc xp) q +
    lam * blkA M.lv1 o.pt M.lr 0 (o.pt M.lr) q +
    lam ^ 2 * blkA M.lv1 o.pt M.lr (2 ^ M.lr) (o.pt M.lr) q +
    lam ^ 3 * blkA M.lv1 lo.gPt (M.n + 2) M.we lo.half q +
    lam ^ 4 * blkA M.lv1 lo.gkPt M.n M.wk lo.half q +
    lam ^ 5 * blkA M.lv1 pk M.lck M.ck (pk M.lck) q

noncomputable def true5 (o : B2 E) (lo : LinkOut E) (xp pk : ℕ → E) (lam : E) : E :=
  vT M η b xp + lam * (extHalves M.lr o.pt (o.pt M.lr) (M.Rt η b) + 1) +
    lam ^ 2 * (extHalves M.lr o.pt (o.pt M.lr) (M.Rk η b) + 1) +
    lam ^ 3 * (rtAt M η b M.we (M.n + 2) lo.gPt lo.half + 1) +
    lam ^ 4 * (rtAt M η b M.wk M.n lo.gkPt lo.half + 1) +
    lam ^ 5 * (rtAt M η b M.ck M.lck pk (pk M.lck) + 1)

theorem aff_wt5 (hM : M.Ok) (D : Data E) (o : B2 E) (lo : LinkOut E) (xp pk : ℕ → E) (lam : E) :
    AffOn (Set.Iio (M.lv1 + 1)) (wt5 M D o lo xp pk lam) := by
  have h := lr_lt M hM
  have h1 := le_of_block hM.blocks.1.2
  have h2 := le_of_block hM.blocks.2.1.2
  have h3 := le_of_block hM.blocks.2.2.1.2
  exact (((((aff_half (aff_wireExt _ _ _ _) _).add ((aff_blkA (by omega) _ _ _).const_mul _)).add
    ((aff_blkA (by omega) _ _ _).const_mul _)).add ((aff_blkA (by omega) _ _ _).const_mul _)).add
    ((aff_blkA (by omega) _ _ _).const_mul _)).add ((aff_blkA (by omega) _ _ _).const_mul _)

theorem aff_v1 : AffOn (Set.Iio (M.lv1 + 1))
    fun q : ℕ → E => extHalves M.lv1 q (q M.lv1) (M.V1 η b) + 1 :=
  (aff_extHalves M.lv1 _).add (AffOn.const _ 1)

theorem cube_rt (hM : M.Ok) {f l : ℕ} (h : M.Block f l) (p : ℕ → E) (y : E) :
    ∑ c ∈ range (2 ^ (M.lv1 + 1)), blkA M.lv1 p l f y (bitsOf c) *
        (extHalves M.lv1 (bitsOf c) (bitsOf c M.lv1) (M.V1 η b) + 1) = rtAt M η b f l p y + 1 := by
  have h1 : 2 ^ M.lr ≤ 2 ^ M.lv1 := Nat.pow_le_pow_right (by norm_num) (by have := lr_lt M hM; omega)
  rw [cube_blkA h.1 (h.2.trans h1)]
  congr 1
  exact extHalves_congr p y fun π x hx => V1_rt M η b π (by have := h.2; omega)

theorem cube5 {D : Data E} (hM : M.Ok) (hD : M.Wired D) (o : B2 E) (lo : LinkOut E)
    (xp pk : ℕ → E) (lam : E) :
    ∑ c ∈ range (2 ^ (M.lv1 + 1)), wt5 M D o lo xp pk lam (bitsOf c) *
        (extHalves M.lv1 (bitsOf c) (bitsOf c M.lv1) (M.V1 η b) + 1) =
      true5 M η b o lo xp pk lam := by
  have h1 : 2 ^ (M.lr + 1) ≤ 2 ^ M.lv1 := Nat.pow_le_pow_right (by norm_num) (lr_lt M hM)
  rw [pow_succ] at h1
  have e0 : ∑ c ∈ range (2 ^ (M.lv1 + 1)), eq1 (xp M.lc) (bitsOf c M.lv1) *
      wireExt (M.lc + 4) M.lv1 (D.tab 2) (skip M.lc xp) (bitsOf c) *
        (extHalves M.lv1 (bitsOf c) (bitsOf c M.lv1) (M.V1 η b) + 1) = vT M η b xp := by
    rw [half_cube (reads_of_aff (aff_wireExt _ _ _ _))]
    have := wire_sum (a := M.lc) (k := 4) (c := M.lv1) (fun l h => M.beta (16 * l + h))
      (fun l h y e => (hM.ranges.2.2 _ _ e).1) (tab := D.tab 2) (fun x y => (hD.2.2 x y).2.1) xp
      fun π y => M.V1 η b π y + 1
    refine Eq.trans (sum_congr rfl fun c hc => by rw [wireExt_bits (mem_range.1 hc)]) (this.trans ?_)
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine extHalves_congr _ _ fun π x _ => ?_
    unfold Rm.slotBase
    rcases M.beta (16 * x + j) with _ | y <;> rfl
  have e1 := cube_blkA (m := M.lv1) (f := 0) (l := M.lr) (dvd_zero _) (by omega) o.pt (o.pt M.lr)
    (M.V1 η b)
  have e2 := cube_blkA (m := M.lv1) (f := 2 ^ M.lr) (l := M.lr) dvd_rfl (by omega) o.pt (o.pt M.lr)
    (M.V1 η b)
  rw [extHalves_congr (T' := M.Rt η b) _ _ fun π x hx => by
    rw [zero_add]; exact V1_rt M η b π hx] at e1
  rw [extHalves_congr (T' := M.Rk η b) _ _ fun π x hx => V1_rk M η b π hx] at e2
  unfold true5
  rw [← e0, ← e1, ← e2, ← cube_rt M η b hM hM.blocks.1, ← cube_rt M η b hM hM.blocks.2.1,
    ← cube_rt M η b hM hM.blocks.2.2.1]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by unfold wt5; ring

noncomputable def dAt (pt : ℕ → E) (y : E) (l : Fin 64) : E :=
  extHalves M.l3 pt y fun π j => bitE M.β (M.c3 b π (j / 8 / 2 ^ M.le) (j / 8 % 2 ^ M.le) (j % 8)) l

theorem limbs_holds [Algebra K E] (hM : M.Ok) (pt wbit : ℕ → E) (y val : E) :
    (M.onC3 (fun x => eqv 3 pt x.2.1 * eqv (M.le - M.hc) (drop (3 + M.hc) pt) x.2.2 *
      eqv 2 (drop (3 + M.le) pt) x.1) wbit y (drop 3 pt) val).Holds M.β M.grp b ↔
      ∑ l : Fin 64, wbit l * dAt M b pt y l = val := by
  have hhc := hM.sizes.2.2.1
  rw [onC3_owes M b _ _ _ _ _ hM]
  refine Eq.congr_left ?_
  let F : ℕ → ℕ → ℕ → E := fun g e w =>
    (1 + y) * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 0 g e w) l +
      y * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 1 g e w) l
  have h1 : ∑ l : Fin 64, wbit l * dAt M b pt y l =
      R3.ext (3 + M.le + 2) (fun j => F (j / 8 / 2 ^ M.le) (j / 8 % 2 ^ M.le) (j % 8)) pt := by
    unfold dAt extHalves R3.ext
    simp only [mul_sum, F]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun l _ => by unfold Rm.l3; ring
  rw [h1, R3.ext_add]
  refine sum_congr rfl fun g _ => ?_
  rw [R3.ext_add, mul_sum, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  unfold R3.ext
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw : w < 8 := mem_range.1 hw
  have i1 : (2 ^ (3 + M.le) * g + (2 ^ 3 * e + w)) / 8 = 2 ^ M.le * g + e := by
    rw [pow_add, mul_assoc]; omega
  have i2 : (2 ^ (3 + M.le) * g + (2 ^ 3 * e + w)) % 8 = w := by
    rw [pow_add, mul_assoc]; omega
  have i3 := eqv_add (Nat.mod_lt e (show 0 < 2 ^ M.hc by positivity)) (M.le - M.hc) (e / 2 ^ M.hc)
    (drop 3 pt)
  rw [Nat.div_add_mod, Nat.add_sub_cancel' hhc,
    eqv_congr (p := fun k => drop 3 pt (M.hc + k)) (p' := drop (3 + M.hc) pt)
      fun k _ => by unfold drop; rw [add_assoc]] at i3
  beta_reduce
  rw [i1, i2, i3, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt he, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt he]
  simp only [F]
  ring

variable [Fintype E]

theorem chance_batch {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) (hk : M.lck + 12 ≤ 127)
    (o : B2 E) (lo : LinkOut E) (c : CellOut E) (hd : M.DTrue b c) (h : ¬ M.R45In η b o lo c) :
    Compressed.chance {dr : Fin (6 + (M.lck + 1) + 1) → E |
      c.v + drop 6 (point dr) (M.lck + 1) * (o.rt + 1) +
        drop 6 (point dr) (M.lck + 1) ^ 2 * (o.rk + 1) +
        drop 6 (point dr) (M.lck + 1) ^ 3 * (lo.gVal + 1) +
        drop 6 (point dr) (M.lck + 1) ^ 4 * (lo.gkVal + 1) =
      true5 M η b o lo c.xp (drop 6 (point dr)) (drop 6 (point dr) (M.lck + 1))} ≤ κ := by
  let cf : E → ℕ → E := fun z i =>
    match i with
    | 0 => c.v + vT M η b c.xp
    | 1 => o.rt + extHalves M.lr o.pt (o.pt M.lr) (M.Rt η b)
    | 2 => o.rk + extHalves M.lr o.pt (o.pt M.lr) (M.Rk η b)
    | 3 => lo.gVal + rtAt M η b M.we (M.n + 2) lo.gPt lo.half
    | 4 => lo.gkVal + rtAt M η b M.wk M.n lo.gkPt lo.half
    | _ => z
  have key : ∀ (pk : ℕ → E) (x : E), c.v + x * (o.rt + 1) + x ^ 2 * (o.rk + 1) +
      x ^ 3 * (lo.gVal + 1) + x ^ 4 * (lo.gkVal + 1) = true5 M η b o lo c.xp pk x →
      ∑ i ∈ range 6, x ^ i * cf (rtAt M η b M.ck M.lck pk (pk M.lck) + 1) i = 0 := by
    intro pk x he
    unfold true5 at he
    simp only [sum_range_succ, sum_range_zero, cf]
    linear_combination he + (vT M η b c.xp + x * extHalves M.lr o.pt (o.pt M.lr) (M.Rt η b) +
      x ^ 2 * extHalves M.lr o.pt (o.pt M.lr) (M.Rk η b) +
      x ^ 3 * rtAt M η b M.we (M.n + 2) lo.gPt lo.half +
      x ^ 4 * rtAt M η b M.wk M.n lo.gkPt lo.half +
      x ^ 5 * (rtAt M η b M.ck M.lck pk (pk M.lck) + 1)) * (two_zero (E := E))
  by_cases h5 : ∀ i < 5, cf 0 i = 0
  · have hck : ¬ ∀ π ρ, Rm.In M.ck M.lck ρ → M.Rt η b π ρ = 1 := fun hc =>
      h ⟨CharTwo.add_eq_zero.1 (h5 0 (by norm_num)), hd, CharTwo.add_eq_zero.1 (h5 1 (by norm_num)),
        CharTwo.add_eq_zero.1 (h5 2 (by norm_num)),
        (CharTwo.add_eq_zero.1 (h5 3 (by norm_num))).symm,
        (CharTwo.add_eq_zero.1 (h5 4 (by norm_num))).symm, hc⟩
    push Not at hck
    obtain ⟨π, ρ, hρ, hne⟩ := hck
    have haff : AffOn (Set.Iio (6 + (M.lck + 1) + 1)) fun p : ℕ → E =>
        p (6 + (M.lck + 1)) * (rtAt M η b M.ck M.lck (drop 6 p) (drop 6 p M.lck) + 1) := by
      refine aff_mul (AffOn.coord _)
        (((aff_extHalves M.lck fun π x => M.Rt η b π (M.ck + x)).add (AffOn.const _ 1)).drop 6)
        ?_ ?_ ?_
      · intro k hk h; simp at hk h; omega
      · intro k hk; simp at hk ⊢; omega
      · intro k hk; simp at hk ⊢; omega
    refine (chance_mono fun dr hdr => ?_).trans ((chance_zero haff ⟨fun k =>
      if k = 6 + (M.lck + 1) then 1 else if k = 6 + M.lck then (if π = 0 then 0 else 1)
      else bitsOf (ρ - M.ck) (k - 6), ?_⟩).trans (R3.small (by omega) hκ))
    · have := key _ _ hdr
      have a0 := h5 0 (by norm_num)
      have a1 := h5 1 (by norm_num)
      have a2 := h5 2 (by norm_num)
      have a3 := h5 3 (by norm_num)
      have a4 := h5 4 (by norm_num)
      simp only [sum_range_succ, sum_range_zero, cf] at this a0 a1 a2 a3 a4
      rw [a0, a1, a2, a3, a4] at this
      simp only [mul_zero, add_zero, zero_add, mul_eq_zero, pow_eq_zero_iff, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true] at this
      exact mul_eq_zero.2 this
    · have hr : ρ - M.ck < 2 ^ M.lck := by have := hρ.1; have := hρ.2; omega
      have e : M.ck + (ρ - M.ck) = ρ := Nat.add_sub_cancel' hρ.1
      unfold rtAt
      rw [extHalves_at hr fun k hk => by
        have n1 : 6 + k ≠ 6 + (M.lck + 1) := by omega
        have n2 : 6 + k ≠ 6 + M.lck := by omega
        simp only [drop, n1, n2, if_false, Nat.add_sub_cancel_left]]
      have n3 : 6 + M.lck ≠ 6 + (M.lck + 1) := by omega
      simp only [drop, e, n3, if_true, if_false, one_mul]
      rw [Ne, CharTwo.add_eq_zero]
      fin_cases π
      · simpa using hne
      · simpa [CharTwo.add_self_eq_zero] using hne
  · push Not at h5
    obtain ⟨i, hi, hne⟩ := h5
    have k5 : ((5 : ℕ) : ℚ) / Fintype.card E ≤ κ := R3.small (by norm_num) hκ
    refine (chance_le_of_lines ⟨6 + (M.lck + 1), by omega⟩ _ (by positivity) fun d => ?_).trans k5
    refine (chance_mono fun x hx => ?_).trans (R3.chance_monomials 6 (fun i => i)
      (cf (rtAt M η b M.ck M.lck (drop 6 (point d)) (drop 6 (point d) M.lck) + 1)) 5
      (fun i hi => by omega) (fun _ _ _ _ h => h) (i₀ := i) (by omega) ?_)
    · have := key _ _ hx
      rw [point_update] at this
      have e1 : drop 6 (Function.update (point d) (6 + (M.lck + 1)) x) (M.lck + 1) = x := by
        simp [drop]
      have e2 : rtAt M η b M.ck M.lck (drop 6 (Function.update (point d) (6 + (M.lck + 1)) x))
          (drop 6 (Function.update (point d) (6 + (M.lck + 1)) x) M.lck) =
          rtAt M η b M.ck M.lck (drop 6 (point d)) (drop 6 (point d) M.lck) :=
        (aff_extHalves M.lck fun π x => M.Rt η b π (M.ck + x)).reads _ _ fun k hk => by
          unfold drop
          exact Function.update_of_ne (by simp at hk; omega) _ _
      rw [e1, e2] at this
      exact this
    · interval_cases i <;> exact hne

end Aggregate.Iop.Inner.R45

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Inner.R45 Aggregate.Iop.Inner.MachineA Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  [CharP E 2] {M : Rm K} {D : Data E} {η : ℕ → E} {b : Tab K} {o : B2 E} {lo : LinkOut E}
  {c : CellOut E}

omit [Algebra K E] in
theorem r45_batch (hM : M.Ok) (hD : M.Wired D) (hk : M.lck + 12 ≤ 127) {κ : ℚ}
    (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) (hd : M.DTrue b c) (hne : ¬ M.R45In η b o lo c) :
    Doomed (ENNReal.ofReal κ) (M.R45True D η b) (M.r45 o lo c) := by
  have hh := fun pr pc v => wire_holds (D := D) (ty := 2) hD.1.2.1 hD.2.1.2.1 pr pc v
  unfold Rm.r45
  refine doomed_draw_of _ (chance_batch M η b hκ hk o lo c hd hne) fun dr hdr => ?_
  refine Doomed.bind (fun r hr => ?_) (plain_rounds_sound
    (aff_wt5 M hM D o lo c.xp (drop 6 (point dr)) (drop 6 (point dr) (M.lck + 1)))
    (aff_v1 M η b) (MachineA.small_le hκ (by norm_num)) (by rw [cube5 M η b hM hD]; exact hdr))
  refine fun v => doomed_check.2 fun hc => doomed_ret.2 fun ht => hr ?_
  obtain ⟨-, t1, t2⟩ := ht
  have t2' := (hh _ _ _).1 t2
  dsimp only at t1 t2' hc
  rw [← hc, ← t1, wt5, t2', add_assoc v.2, CharTwo.add_self_eq_zero, add_zero]
  simp only [blkA]
  ring

theorem r45_bits (hM : M.Ok) (hk : M.lck + 12 ≤ 127) {κ : ℚ}
    (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) (hd : ¬ M.DTrue b c) :
    Doomed (ENNReal.ofReal κ) (M.R45True D η b) (M.r45 o lo c) := by
  obtain ⟨l, hl⟩ := not_forall.1 hd
  obtain ⟨G, hG⟩ : ∃ G : Fin 64 → E, G = dAt M b (drop 1 c.lp) (c.lp (M.l3 + 1)) := ⟨_, rfl⟩
  have hl' : c.d l ≠ G l := by rw [hG]; exact hl
  have haff : AffOn (Set.Iio (6 + (M.lck + 1) + 1)) (R3.ext 6 (point fun l => c.d l + G l)) :=
    (R3.aff_ext' 6 _).mono fun k hk => by simp at hk ⊢; omega
  have hne : R3.ext 6 (point fun l => c.d l + G l) (bitsOf l) ≠ 0 := by
    rw [R3.ext_bits (show (l : ℕ) < 2 ^ 6 from l.2) fun _ _ => rfl]
    simp only [point, l.2, dif_pos]
    exact fun e => hl' (CharTwo.add_eq_zero.1 e)
  have hsum : ∀ p : ℕ → E, ∑ l : Fin 64, eqv 6 p l * G l = ∑ l : Fin 64, eqv 6 p l * c.d l →
      R3.ext 6 (point fun l => c.d l + G l) p = 0 := by
    intro p t
    unfold R3.ext
    rw [show 2 ^ 6 = 64 by norm_num,
      ← Fin.sum_univ_eq_sum_range (fun x => eqv 6 p x * point (fun l => c.d l + G l) x)]
    simp only [point, Fin.is_lt, dif_pos, mul_add, sum_add_distrib]
    exact CharTwo.add_eq_zero.2 t.symm
  unfold Rm.r45
  refine doomed_draw_of _ ((chance_zero haff ⟨_, hne⟩).trans (R3.small (by omega) hκ))
    fun dr hdr => ?_
  refine R3.all_bind _ fun r v => ?_
  rw [doomed_check]
  intro _
  rw [doomed_ret]
  rintro ⟨t, -⟩
  dsimp only at t
  rw [limbs_holds M b hM, ← hG] at t
  exact hdr (hsum _ t)

theorem r45_live (hM : M.Ok) (hD : M.Wired D) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hin : M.R45In η b o lo c) : ¬ Doomed (ENNReal.ofReal δ) (M.R45True D η b) (M.r45 o lo c) := by
  have hh := fun pr pc v => wire_holds (D := D) (ty := 2) hD.1.2.1 hD.2.1.2.1 pr pc v
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hin
  unfold Rm.r45
  refine R3.nd_all_draw h0 h1 fun dr => ?_
  have hck : rtAt M η b M.ck M.lck (drop 6 (point dr)) (drop 6 (point dr) M.lck) + 1 = 0 := by
    unfold rtAt
    rw [extHalves_one]
    refine sum_eq_zero fun x hx => ?_
    have hx := mem_range.1 hx
    rw [i7 0 _ ⟨by omega, by omega⟩, i7 1 _ ⟨by omega, by omega⟩, CharTwo.add_self_eq_zero]
    ring
  refine nd_bind (fun r hr => ?_) (plain_rounds_live
    (aff_wt5 M hM D o lo c.xp (drop 6 (point dr)) (drop 6 (point dr) (M.lck + 1)))
    (aff_v1 M η b) h0 h1 (by
      rw [cube5 M η b hM hD, true5, hck, mul_zero, add_zero, i3, i4, ← i5, ← i6, i1]
      rfl))
  refine nd_send (wireExt (M.lc + 4) M.lv1 (D.tab 2) (skip M.lc c.xp) r.2,
    extHalves M.lv1 r.2 (r.2 M.lv1) (M.V1 η b) + 1) (nd_check ?_ ?_)
  · rw [hr]
    simp only [wt5, blkA]
    ring
  · rw [doomed_ret, not_not]
    refine ⟨?_, ?_, (hh _ _ _).2 rfl⟩
    · dsimp only
      rw [limbs_holds M b hM]
      exact sum_congr rfl fun l _ => congrArg _ (i2 l).symm
    · simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem r45_owes (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
    [CharP E 2] : R45Owes K E := by
  intro M D η b o lo c hM hD hk
  refine ⟨fun κ hκ hne => ?_, fun δ h0 hδ hin => r45_live hM hD h0 (R3.lt_one hδ) hin⟩
  by_cases hd : M.DTrue b c
  · exact r45_batch hM hD hk hκ hd hne
  · exact r45_bits hM hk hκ hd

end Aggregate.Iop.Inner
