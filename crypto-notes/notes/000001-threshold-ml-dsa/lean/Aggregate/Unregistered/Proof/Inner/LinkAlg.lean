import Aggregate.Inner.Proof.Link.Alg
import Aggregate.Unregistered.Statement.Inner.Link

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Front Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.XLink (cat frm sqrt horner cs pick_blkL bitsOf_eq aff_one_add extHalves_eq hf hf_congr rt rt_eq rt_pow rt_eqv tw)

variable {E : Type} [Field E] [Fintype E] [CharP E 2]

variable (om : ℕ → ℕ → E) (root : Fin 2 → ℕ → ℕ → E)

noncomputable def dTab (c : ℕ) (π : Fin 2) (u o : ℕ) : E :=
  ∑ x ∈ range 1024, om (o + 32 * c) x * (root π x u + 1)

noncomputable def facs (u p : ℕ) : E :=
  dTab om root (p / 32 % 128) (hf (p / 4096)) u (p % 32) ^ 2 ^ ex (p % 32) + 1

noncomputable def prods (u q : ℕ) : E :=
  ∏ o ∈ range 32, (dTab om root (q % 128) (hf (q / 128)) u o ^ 2 ^ ex o + 1)

theorem top_facs : top 5 (facs om root) = prods om root := by
  funext u q
  have h : top 5 (facs om root) u q = ∏ o ∈ range 32, facs om root u (32 * q + o) := by
    simp only [top, layers, List.replicate, List.cons_append, List.nil_append, List.foldr, up,
      Nat.reducePow, prod_range_succ, prod_range_zero]
    ring_nf
  rw [h]
  refine prod_congr rfl fun o ho => ?_
  have ho' := mem_range.1 ho
  rw [facs, show (32 * q + o) / 32 % 128 = q % 128 by omega, show (32 * q + o) % 32 = o by omega,
    hf_congr (show (32 * q + o) / 4096 % 2 = q / 128 % 2 by omega)]

theorem listProd_eq (k0 : ℕ) (π : Fin 2) (row q : ℕ)
    (h1 : q % 128 = row / 64 % 16 + 16 * k0 + 32 * (row / 64 / 16)) (h2 : hf (q / 128) = π) :
    listProd om root k0 π row = prods om root (row % 64) q := by
  unfold listProd prods dTab
  rw [h1, h2]

theorem step_one_pt (P : ℕ → E) : ext2 6 8 (prods om root) P =
    (1 + P 10) * extHalves 12 (fun k => P (if k < 10 then k else k + 1)) (P 13) (listProd om root 0) +
      P 10 * extHalves 12 (fun k => P (if k < 10 then k else k + 1)) (P 13) (listProd om root 1) := by
  have h1 : ∀ T : ℕ → E, AffOn {k | k < 13 ∧ k ≠ 10} fun P : ℕ → E =>
      ∑ x ∈ range (2 ^ 12), eqv 12 (fun k => P (if k < 10 then k else k + 1)) x * T x := fun T =>
    affOn_comp (aff_ext1 12 T) _ _ (fun k hk => by simp only [Set.mem_ofPred_eq]; split_ifs <;> omega)
      fun k _ k' _ e => by split_ifs at e <;> omega
  have h2 : ∀ T : Fin 2 → ℕ → E, AffOn {k | k < 14 ∧ k ≠ 10} fun P : ℕ → E =>
      extHalves 12 (fun k => P (if k < 10 then k else k + 1)) (P 13) T := fun T => by
    simp only [extHalves_eq]
    have s : ∀ k ∈ {k | k < 13 ∧ k ≠ 10}, k ∈ {k | k < 14 ∧ k ≠ 10} := fun k hk =>
      ⟨hk.1.trans (by norm_num), hk.2⟩
    exact (aff_mul (aff_one_add 13) (h1 _) (by simp) (by simp) s).add
      (aff_mul (AffOn.coord 13) (h1 _) (by simp) (by simp) s)
  have s : ∀ k ∈ {k | k < 14 ∧ k ≠ 10}, k ∈ Set.Iio 14 := fun k hk => hk.1
  refine aff_ext (n := 14) (aff_ext2 6 8 _)
    ((aff_mul (aff_one_add 10) (h2 _) (by simp) (by simp) s).add
      (aff_mul (AffOn.coord 10) (h2 _) (by simp) (by simp) s)) (fun y hy => ?_) P
  have e1 : pick 12 (fun k => if k < 10 then k else k + 1) y = 2 ^ 10 * (y / 2 ^ 11 % 2 ^ 2) +
      y / 2 ^ 0 % 2 ^ 10 := by
    rw [show 12 = 10 + 2 from rfl, pick_add, pick_blkL 11 (by decide), pick_blkL 0 (by decide)]
  rw [ext2_pick 6 8 (fun k => k) y fun _ _ => rfl, pick_blkL 0 fun k _ => by omega,
    pick_blkL 6 fun k _ => rfl]
  simp only [extHalves_eq]
  have c := fun F => sum_eqv_pick (E := E) 12 (fun k => if k < 10 then k else k + 1) y
    (P := fun k => bitsOf y (if k < 10 then k else k + 1)) (fun _ _ => rfl) F
  rw [c, c, c, c, e1, bitsOf_eq y 10, bitsOf_eq y 13]
  have key : ∀ (k0 : ℕ) (π : Fin 2), y / 2 ^ 10 % 2 = k0 → y / 2 ^ 13 % 2 = π →
      listProd om root k0 π (2 ^ 10 * (y / 2 ^ 11 % 2 ^ 2) + y / 2 ^ 0 % 2 ^ 10) =
        prods om root (y / 2 ^ 0 % 2 ^ 6) (y / 2 ^ 6 % 2 ^ 8) := fun k0 π a b => by
    rw [listProd_eq om root k0 π _ (y / 2 ^ 6 % 2 ^ 8) (by omega) (Fin.ext (by simp only [hf]; omega))]
    congr 1; omega
  have t : (1 : E) + 1 = 0 := one_add_one
  split_ifs with a b b
  · rw [key 1 1 a b]; simp [t]
  · rw [key 1 0 a (by simp; omega)]; simp [t]
  · rw [key 0 1 (by omega) b]; simp [t]
  · rw [key 0 0 (by omega) (by simp; omega)]; simp

theorem step_one (xi : ℕ → E) (w : E) :
    ext2 6 8 (top 5 (facs om root)) (cat 10 xi (cat 1 (fun _ => w) (frm 10 xi))) =
      extHalves 12 xi (xi 12) (listProd om root 0) + w *
        (extHalves 12 xi (xi 12) (listProd om root 0) + extHalves 12 xi (xi 12) (listProd om root 1)) := by
  have e : (fun k => cat 10 xi (cat 1 (fun _ => w) (frm 10 xi)) (if k < 10 then k else k + 1)) = xi := by
    funext k
    by_cases h : k < 10
    · simp [cat, h]
    · have h1 : ¬ k + 1 < 10 := by omega
      have h2 : ¬ k + 1 - 10 < 1 := by omega
      simp only [cat, frm, h, h1, h2, if_false]
      congr 1; omega
  rw [top_facs, step_one_pt, e]
  simp only [cat, frm]
  norm_num
  ring

noncomputable def dz (z o : ℕ) : E := dTab om root (z / 64 % 128) (hf (z / 8192)) (z % 64) o

noncomputable def fvTrue (pr : ℕ → E) (o : ℕ) : E :=
  ∑ z ∈ range (2 ^ 14), eqv 14 pr z * dz om root z o ^ 2 ^ ex o

theorem step_three (h0 : ∀ c < 128, ∀ o < 32, 25 ≤ o → ∀ x < 1024, om (o + 32 * c) x = 0)
    (P : ℕ → E) : ext2 6 13 (facs om root) P + 1 =
      ∑ o : Fin 25, eqv 5 (frm 6 P) o * fvTrue om root (cat 6 P (frm 11 P)) o := by
  have e : ∀ P : ℕ → E, cat 6 P (frm 11 P) = fun k => P (if k < 6 then k else 11 + (k - 6)) :=
    fun P => funext fun k => by simp only [cat, frm]; split_ifs <;> rfl
  have hz : ∑ o : Fin 25, eqv 5 (frm 6 P) o * fvTrue om root (cat 6 P (frm 11 P)) o =
      ∑ o ∈ range (2 ^ 5), eqv 5 (frm 6 P) o * fvTrue om root (cat 6 P (frm 11 P)) o := by
    rw [Fin.sum_univ_eq_sum_range fun o => eqv 5 (frm 6 P) o * fvTrue om root (cat 6 P (frm 11 P)) o]
    refine sum_subset (range_subset_range.2 (by norm_num)) fun o ho ho' => ?_
    have : ∀ z, dz om root z o = 0 := fun z => by
      unfold dz dTab
      refine sum_eq_zero fun x hx => ?_
      rw [h0 _ (Nat.mod_lt _ (by norm_num)) o (mem_range.1 ho) (by simpa using ho') x (mem_range.1 hx),
        zero_mul]
    rw [fvTrue, sum_eq_zero fun z _ => by rw [this, zero_pow (by positivity), mul_zero], mul_zero]
  rw [hz]
  refine aff_ext (n := 19) (f := fun P => ext2 6 13 (facs om root) P + 1)
    (g := fun P => ∑ o ∈ range (2 ^ 5), eqv 5 (frm 6 P) o * fvTrue om root (cat 6 P (frm 11 P)) o)
    ((aff_ext2 6 13 _).add (AffOn.const _ _)) (AffOn.sum _ fun o _ => ?_) (fun y hy => ?_) P
  · simp only [e]
    refine aff_mul (s := {k | 6 ≤ k ∧ k < 11}) (t := {k | k < 6 ∨ (11 ≤ k ∧ k < 19)})
      (affOn_comp (AffOn.eqv 5 o) (fun k => 6 + k) _ (fun k hk => ⟨by omega, by omega⟩)
        fun k _ k' _ e => by omega)
      (affOn_comp (aff_ext1 14 _) _ _
        (fun k hk => by simp only [Set.mem_ofPred_eq]; split_ifs <;> omega)
        fun k _ k' _ e => by split_ifs at e <;> omega)
      (fun k => by simp only [Set.mem_ofPred_eq]; omega)
      (fun k => by simp only [Set.mem_ofPred_eq, Set.mem_Iio]; omega)
      fun k => by simp only [Set.mem_ofPred_eq, Set.mem_Iio]; omega
  · have e1 : pick 14 (fun k => if k < 6 then k else 11 + (k - 6)) y =
        2 ^ 6 * (y / 2 ^ 11 % 2 ^ 8) + y / 2 ^ 0 % 2 ^ 6 := by
      rw [show 14 = 6 + 8 from rfl, pick_add, pick_blkL 11 fun k hk => by split_ifs <;> omega,
        pick_blkL 0 fun k hk => by split_ifs <;> omega]
    have f1 : y / 2 ^ 6 % 2 ^ 13 / 4096 = y / 2 ^ 18 := by clear e1; omega
    have f2 : (2 ^ 6 * (y / 2 ^ 11 % 2 ^ 8) + y / 2 ^ 0 % 2 ^ 6) / 8192 = y / 2 ^ 18 := by
      have g1 : y / 2 ^ 11 < 256 := by clear e1 f1; omega
      have g2 : y / 2 ^ 18 = y / 2 ^ 11 / 128 := by rw [Nat.div_div_eq_div_mul]; rfl
      have g3 : y / 2 ^ 0 % 2 ^ 6 < 64 := Nat.mod_lt _ (by norm_num)
      rw [g2]
      clear e1 f1 g2
      generalize y / 2 ^ 11 = A at *
      generalize y / 2 ^ 0 % 2 ^ 6 = B at *
      omega
    rw [ext2_pick 6 13 (fun k => k) y fun _ _ => rfl, pick_blkL 0 fun k _ => by omega,
      pick_blkL 6 fun k _ => rfl, sum_eqv_pick 5 (fun k => 6 + k) y (P := frm 6 (bitsOf y)) fun _ _ => rfl,
      pick_blkL 6 fun k _ => rfl, fvTrue, e, sum_eqv_pick 14 (fun k => if k < 6 then k else 11 + (k - 6)) y
        (P := fun k => bitsOf y (if k < 6 then k else 11 + (k - 6))) fun _ _ => rfl, e1, facs, dz,
      add_assoc, one_add_one, add_zero,
      show y / 2 ^ 6 % 2 ^ 13 % 32 = y / 2 ^ 6 % 2 ^ 5 by omega,
      show y / 2 ^ 6 % 2 ^ 13 / 32 % 128 = (2 ^ 6 * (y / 2 ^ 11 % 2 ^ 8) + y / 2 ^ 0 % 2 ^ 6) / 64 % 128 by omega,
      hf_congr (show y / 2 ^ 6 % 2 ^ 13 / 4096 % 2 =
        (2 ^ 6 * (y / 2 ^ 11 % 2 ^ 8) + y / 2 ^ 0 % 2 ^ 6) / 8192 % 2 by rw [f1, f2]),
      show (2 ^ 6 * (y / 2 ^ 11 % 2 ^ 8) + y / 2 ^ 0 % 2 ^ 6) % 64 = y / 2 ^ 0 % 2 ^ 6 by omega]

def rootsOf (i p : ℕ) : E := root ⟨p / 64 % 2, Nat.mod_lt _ two_pos⟩ (i / 64 + 16 * (p % 64)) (i % 64)

def s5 (k : ℕ) : ℕ :=
  if k < 6 then 5 - k else if k < 14 then k else if k < 19 then 32 - k else if k < 23 then 41 - k else k

theorem s5_inv : Sum.Inv 29 s5 s5 := by unfold Sum.Inv; decide

def t2 (k : ℕ) : ℕ := if k < 5 then 14 + k else if k < 12 then k + 1 else k + 7
def t3 (k : ℕ) : ℕ := if k < 6 then k else if k < 16 then k + 13 else 13

noncomputable def q5 (g h : E) (pr L : ℕ → E) : E :=
  wp g h pr L (frm 14 L) * ext2 12 10 om (fun k => L (t2 k)) *
    (ext2 10 7 (rootsOf root) (fun k => L (t3 k)) + 1)

theorem aff_wp (g h : E) (pr : ℕ → E) : AffOn (Set.Iio 19) fun L => wp g h pr L (frm 14 L) :=
  AffOn.sum _ fun o _ => aff_mul (s := {k | 14 ≤ k ∧ k < 19}) (t := Set.Iio 14)
    ((affOn_comp (AffOn.eqv 5 o) (fun k => 14 + k) {k | 14 ≤ k ∧ k < 19}
      (fun k hk => ⟨by omega, by omega⟩)
      fun k _ k' _ e => by omega).mul_const _)
    (AffOn.eqPt_right 14 fun k => sqrt^[ex o] (pr k))
    (fun k => by simp only [Set.mem_ofPred_eq, Set.mem_Iio]; omega)
    (fun k => by simp only [Set.mem_ofPred_eq, Set.mem_Iio]; omega)
    fun k => by simp only [Set.mem_Iio]; omega

theorem mdeg_q5 (g h : E) (pr : ℕ → E) : MDeg 2 fun d => q5 om root g h pr fun k => d (s5 k) :=
  mdeg_three (s := Set.Iio 19) (t := {k | (6 ≤ k ∧ k < 13) ∨ 14 ≤ k}) (u := {k | k < 6 ∨ k = 13 ∨ 19 ≤ k})
    (affOn_comp (aff_wp g h pr) s5 _ (by simp only [Set.mem_Iio]; decide) (by decide))
    (affOn_comp (aff_ext2 12 10 om) (fun k => s5 (t2 k)) _
      (by simp only [Set.mem_ofPred_eq]; decide) (by decide))
    ((affOn_comp (aff_ext2 10 7 (rootsOf root)) (fun k => s5 (t3 k)) _
      (by simp only [Set.mem_ofPred_eq]; decide) (by decide)).add (AffOn.const _ 1))
    fun k => by simp only [Set.mem_ofPred_eq, Set.mem_Iio]; omega

theorem reads_q5 (g h : E) (pr : ℕ → E) : Reads 29 (q5 om root g h pr) := fun p p' e => by
  have h2 : ∀ k < 12 + 10, t2 k < 29 := by decide
  have h3 : ∀ k < 10 + 7, t3 k < 29 := by decide
  unfold q5
  rw [(aff_wp g h pr).reads p p' fun b hb => e b (lt_trans hb (by norm_num)),
    (aff_ext2 12 10 om).reads _ (fun k => p' (t2 k)) fun b hb => e _ (h2 b hb),
    (aff_ext2 10 7 (rootsOf root)).reads _ (fun k => p' (t3 k)) fun b hb => e _ (h3 b hb)]

theorem q5_bits (g h : E) (pr : ℕ → E) {z o x : ℕ} (hz : z < 2 ^ 14) (ho : o < 2 ^ 5) (hx : x < 2 ^ 10) :
    q5 om root g h pr (bitsOf (2 ^ 14 * (2 ^ 5 * x + o) + z)) =
      (if o < 25 then cs g h o * eqv 14 (fun k => rt (ex o) (pr k)) z else 0) *
        (om (o + 32 * (z / 64 % 128)) x * (root (hf (z / 8192)) x (z % 64) + 1)) := by
  set y := 2 ^ 14 * (2 ^ 5 * x + o) + z with hy
  have c1 : y / 2 ^ 14 = 32 * x + o := by omega
  have c2 : y / 2 ^ 19 = x := by omega
  have c3 : y / 2 ^ 23 = x / 16 := by omega
  have b1 : y / 2 ^ 6 % 2 ^ 7 = z / 64 % 128 := by clear c1 c2 c3; omega
  have b5 : y / 2 ^ 0 % 2 ^ 6 = z % 64 := by clear c1 c2 c3 b1; omega
  have b6 : y / 2 ^ 13 % 2 ^ 1 = z / 8192 := by clear c1 c2 c3 b1 b5; omega
  have e1 : wp g h pr (bitsOf y) (frm 14 (bitsOf y)) =
      if o < 25 then cs g h o * eqv 14 (fun k => rt (ex o) (pr k)) z else 0 := by
    have a : ∀ o' ∈ range 25, eqv 5 (frm 14 (bitsOf y : ℕ → E)) o' * cs g h o' *
        ∏ k ∈ range 14, (1 + sqrt^[ex o'] (pr k) + bitsOf y k) =
        if o = o' then cs g h o' * eqv 14 (fun k => rt (ex o') (pr k)) z else 0 := fun o' ho' => by
      have := mem_range.1 ho'
      rw [eqv_congr (p' := bitsOf o) fun k hk => by
          rw [frm, hy, bitsOf_add hz, if_neg (by omega), Nat.add_sub_cancel_left, bitsOf_add ho,
            if_pos hk], eqv_bits ho (by omega), ← eqPt_bits, eqPt,
        prod_congr rfl fun k hk => by rw [rt_eq, hy, bitsOf_add hz, if_pos (mem_range.1 hk)]]
      split_ifs <;> simp
    rw [wp, sum_congr rfl a, sum_ite_eq]
    simp only [mem_range]
  have e2 : pick 12 t2 y = 2 ^ 5 * (y / 2 ^ 6 % 2 ^ 7) + y / 2 ^ 14 % 2 ^ 5 := by
    rw [show 12 = 5 + 7 from rfl, pick_add, pick_blkL 6 (by decide), pick_blkL 14 (by decide)]
  have e3 : pick 10 (fun k => t2 (12 + k)) y = y / 2 ^ 19 % 2 ^ 10 := pick_blkL 19 (by decide) y
  have e4 : pick 10 t3 y = 2 ^ 6 * (y / 2 ^ 19 % 2 ^ 4) + y / 2 ^ 0 % 2 ^ 6 := by
    rw [show 10 = 6 + 4 from rfl, pick_add, pick_blkL 19 (by decide), pick_blkL 0 (by decide)]
  have e5 : pick 7 (fun k => t3 (10 + k)) y = 2 ^ 6 * (y / 2 ^ 13 % 2 ^ 1) + y / 2 ^ 23 % 2 ^ 6 := by
    rw [show 7 = 6 + 1 from rfl, pick_add, pick_blkL 13 (by decide), pick_blkL 23 (by decide)]
  rw [q5, e1, ext2_pick 12 10 t2 y (P := fun k => bitsOf y (t2 k)) fun _ _ => rfl,
    ext2_pick 10 7 t3 y (P := fun k => bitsOf y (t3 k)) fun _ _ => rfl, e2, e3, e4, e5, mul_assoc,
    rootsOf, c1, c2, c3, b1, b5, b6]
  clear e1 e2 e3 e4 e5 c1 c2 c3 b1 b5 b6 hy
  clear_value y
  rw [show 2 ^ 5 * (z / 64 % 128) + (32 * x + o) % 2 ^ 5 = o + 32 * (z / 64 % 128) by omega,
    show x % 2 ^ 10 = x by omega]
  congr 4
  · exact Fin.ext (by simp only [hf]; omega)
  · omega
  · omega

theorem step_five (g h : E) (pr p : ℕ → E) : tw g h (fvTrue om root pr) =
    wSum wtOne (fun d => q5 om root g h pr fun k => d (s5 k)) (List.range 29) p := by
  rw [wSum_one (n := 29) (Q := fun d => q5 om root g h pr fun k => d (s5 k)) (List.Perm.refl _)
    fun d d' e =>
    reads_q5 om root g h pr _ _ fun b hb => e _ (s5_inv.1 b hb).1]
  rw [sum_congr rfl fun y _ => reads_q5 om root g h pr (fun k => bitsOf y (s5 k))
    (bitsOf (pick 29 s5 y)) fun b hb => (bitsOf_pick hb s5 y).symm,
    sum_pick s5_inv fun y => q5 om root g h pr (bitsOf y), show 29 = 14 + (5 + 10) from rfl,
    sum_pow_add, sum_pow_add 5 10]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun o ho => sum_congr rfl fun z hz =>
    q5_bits om root g h pr (mem_range.1 hz) (mem_range.1 ho) (mem_range.1 hx), sum_comm, tw]
  symm
  rw [← sum_subset (range_subset_range.2 (show 25 ≤ 2 ^ 5 by norm_num)) fun o _ ho =>
    sum_eq_zero fun x _ => sum_eq_zero fun z _ => by
      rw [if_neg fun q => ho (mem_range.2 q), zero_mul]]
  refine sum_congr rfl fun o ho => ?_
  rw [sum_comm, fvTrue, map_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [if_pos (mem_range.1 ho), map_mul, rt_pow, rt_eqv, ← mul_sum, mul_assoc]
  rfl

end Aggregate.Iop.Inner.Any.XLink
