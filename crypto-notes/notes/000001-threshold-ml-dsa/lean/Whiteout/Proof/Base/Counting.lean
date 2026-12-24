import Whiteout.Proof.Base.Negacyclic
/-! # Fibres of the truncation -/

open Finset
open scoped Classical
namespace Whiteout.Base.Good
section
variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
def cabsq (x : ZMod q) : ℕ := x.valMinAbs.natAbs

lemma cabsq_le_int (x : ZMod q) (n : ℤ) (h : (n : ZMod q) = x) : cabsq x ≤ n.natAbs :=
  ZMod.natAbs_min_of_le_div_two q x.valMinAbs n (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le x)

lemma cabsq_sub_le (a b : ZMod q) : cabsq (a - b) ≤ cabsq a + cabsq b :=
  (cabsq_le_int (a - b) (a.valMinAbs - b.valMinAbs) (by simp)).trans (Int.natAbs_sub_le _ _)

lemma card_small (B : ℕ) : #{z : ZMod q | cabsq z ≤ B} ≤ 2 * B + 1 := by
  have hsub : ({z : ZMod q | cabsq z ≤ B} : Finset (ZMod q)) ⊆
      (Finset.Icc (-(B : ℤ)) B).image fun x : ℤ => (x : ZMod q) := by
    intro z hz
    have hz' : z.valMinAbs.natAbs ≤ B := (mem_filter.1 hz).2
    exact mem_image.2 ⟨z.valMinAbs, mem_Icc.2 (by omega), ZMod.coe_valMinAbs z⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Int.card_Icc]; omega

lemma card_mostly_small (B e : ℕ) (he : e ≤ Fintype.card ι) :
    #{t : ι → ZMod q | #{i | B < cabsq (t i)} ≤ e} ≤
      (Fintype.card ι).choose e * (q ^ e * (2 * B + 1) ^ (Fintype.card ι - e)) := by
  have h := Negacyclic.card_mostly_in (ι := ι) ({z : ZMod q | cabsq z ≤ B} : Finset (ZMod q)) e he
  rw [ZMod.card] at h
  have hb := card_small (q := q) B
  refine le_trans (le_of_eq ?_) (h.trans (by gcongr))
  congr 1
  ext t
  simp

lemma fibre_trunc (nu : ℕ) (wh : ι → ℕ) :
    #{w : ι → ZMod q | (fun p => (w p).val / 2 ^ nu) = wh} ≤ 2 ^ (nu * Fintype.card ι) := by
  have hp : 0 < 2 ^ nu := by positivity
  calc _ ≤ #(Fintype.piFinset fun _ : ι => range (2 ^ nu)) := by
        refine card_le_card_of_injOn (fun w p => (w p).val % 2 ^ nu) ?_ ?_
        · intro w _
          exact mem_coe.2 (Fintype.mem_piFinset.2 fun p => mem_range.2 (Nat.mod_lt _ hp))
        · intro w hw w' hw' h
          have h1 := (mem_filter.1 (mem_coe.1 hw)).2
          have h2 := (mem_filter.1 (mem_coe.1 hw')).2
          funext p
          apply ZMod.val_injective
          have a := congrFun (h1.trans h2.symm) p
          have b := congrFun h p
          simp only at a b
          rw [← Nat.div_add_mod (w p).val (2 ^ nu), ← Nat.div_add_mod (w' p).val (2 ^ nu), a, b]
    _ = _ := by rw [Fintype.card_piFinset]; simp [pow_mul]

lemma lift_trunc {nu : ℕ} (hnu : nu ≤ 12) (x : ZMod q) :
    cabsq (((x.val / 2 ^ nu * 2 ^ nu + 2 ^ nu / 2 : ℕ) : ZMod q) - x) ≤ 2 ^ 11 := by
  have hp : 0 < 2 ^ nu := by positivity
  have hle : 2 ^ nu ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hnu
  have hd := Nat.div_add_mod x.val (2 ^ nu)
  have hm := Nat.mod_lt x.val hp
  refine (cabsq_le_int _ (((x.val / 2 ^ nu * 2 ^ nu + 2 ^ nu / 2 : ℕ) : ℤ) - (x.val : ℕ)) ?_).trans ?_
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [mul_comm (x.val / 2 ^ nu)]
    generalize 2 ^ nu * (x.val / 2 ^ nu) = u at *
    generalize x.val % 2 ^ nu = r at *
    generalize 2 ^ nu = m at *
    omega

lemma card_adm_one (L d e : ℕ) (he : e ≤ Fintype.card ι) (T : (ι → ZMod q) → ι → ZMod q)
    (hT : ∀ om p, cabsq (T om p - om p) ≤ d) (g : (ι → ZMod q) ≃+ (ι → ZMod q))
    (hg : ∃ σ : Equiv.Perm ι, ∀ x p, cabsq (g x p) = cabsq (x (σ p))) (a : ι → ZMod q) :
    #{om | #{p | L < cabsq (g (T om) p + a p)} ≤ e} ≤
      (Fintype.card ι).choose e * (q ^ e * (2 * (L + d) + 1) ^ (Fintype.card ι - e)) := by
  obtain ⟨σ, hσ⟩ := hg
  refine le_trans (card_le_card_of_injOn (fun om => g om + a) ?_ ?_) (card_mostly_small (L + d) e he)
  · intro om hom
    have h := (mem_filter.1 (mem_coe.1 hom)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, le_trans (card_le_card fun p hp => ?_) h⟩)
    have hp' : L + d < cabsq ((g om + a) p) := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have e1 : (g om + a) p = (g (T om) p + a p) - g (T om - om) p := by
      rw [map_sub]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 := cabsq_sub_le (g (T om) p + a p) (g (T om - om) p)
    have h3 : cabsq (g (T om - om) p) ≤ d := by rw [hσ]; exact hT om (σ p)
    rw [e1] at hp'
    omega
  · intro x _ y _ h
    exact g.injective (add_right_cancel h)

lemma card_exists_le {X K : Type} [Fintype X] [Fintype K] (E : K → X → Prop)
    [∀ k, DecidablePred (E k)] [DecidablePred fun x => ∃ k, E k x] (N : ℕ)
    (h : ∀ k, #{x | E k x} ≤ N) : #{x | ∃ k, E k x} ≤ Fintype.card K * N := by
  have : ({x | ∃ k, E k x} : Finset X) = univ.biUnion fun k => ({x | E k x} : Finset X) := by
    ext x; simp
  rw [this]
  exact card_biUnion_le_card_mul _ _ _ fun k _ => h k

lemma card_mono {X : Type} [Fintype X] {p r : X → Prop} [DecidablePred p] [DecidablePred r]
    (h : ∀ x, p x → r x) : #{x | p x} ≤ #{x | r x} :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩

lemma card_fun_gen : Fintype.card (ι → ZMod q) = q ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

end
abbrev Row := Fin 6 × Fin 256
abbrev G := Row → Negacyclic.Fq
abbrev W1 := Row → Fin 16
lemma card_Row : Fintype.card Row = 1536 := by simp
lemma le8 : 8 ≤ Fintype.card Row := by rw [card_Row]; omega
def cabs (x : Negacyclic.Fq) : ℕ := x.valMinAbs.natAbs
def emb (w1 : W1) : G := fun p => 523776 * ((w1 p : ℕ) : Negacyclic.Fq)

def Adm (L : ℕ) (W : G) (w1 : W1) : Prop :=
  #{p | L < cabs (W p - 523776 * ((w1 p : ℕ) : Negacyclic.Fq))} ≤ 8
def Trunc (nu : ℕ) (w : G) : Row → ℕ := fun p => (w p).val / 2 ^ nu
def Lift (nu : ℕ) (v : Row → ℕ) : G := fun p => ((v p * 2 ^ nu + 2 ^ nu / 2 : ℕ) : Negacyclic.Fq)

theorem card_fibre (nu : ℕ) (wh : Row → ℕ) : #{w : G | Trunc nu w = wh} ≤ 2 ^ (nu * 1536) := by
  have h := fibre_trunc (q := Negacyclic.Q) (ι := Row) nu wh
  rw [card_Row] at h
  convert h using 2
  ext w; simp only [mem_filter, mem_univ, true_and]; rfl

theorem lift_trunc_close {nu : ℕ} (hnu : nu ≤ 12) (x : G) (p : Row) :
    cabs (Lift nu (Trunc nu x) p - x p) ≤ 2 ^ 11 := lift_trunc hnu (x p)
def N2 : ℕ := 2 ^ 18 * (Nat.choose 1536 8 * (Negacyclic.Q ^ 8 * (2 * (261888 + 256 + 2048) + 1) ^ 1528))

theorem card_adm (T : G → G) (hT : ∀ om p, cabs (T om p - om p) ≤ 2 ^ 11) (g : G ≃+ G)
    (hg : ∃ σ : Equiv.Perm Row, ∀ x p, cabs (g x p) = cabs (x (σ p))) (v : G) {K : Type} [Fintype K]
    (hK : Fintype.card K ≤ 2 ^ 18) (sh : K → G) (w1 : W1) :
    #{om : G | ∃ κ, Adm (261888 + 256) (v + g (T om) + sh κ) w1} ≤ N2 := by
  refine (card_exists_le (fun κ om => Adm (261888 + 256) (v + g (T om) + sh κ) w1)
    (Nat.choose 1536 8 * (Negacyclic.Q ^ 8 * (2 * (261888 + 256 + 2048) + 1) ^ 1528)) fun κ => ?_).trans
    (Nat.mul_le_mul_right _ hK)
  have h := card_adm_one (q := Negacyclic.Q) (ι := Row) (261888 + 256) 2048 8 le8 T hT g hg
    (v + sh κ - emb w1)
  rw [card_Row, show 1536 - 8 = 1528 from rfl] at h
  refine le_trans (card_mono fun om h1 => ?_) h
  unfold Adm at h1
  have h1' : #{p | 261888 + 256 < cabs ((v + g (T om) + sh κ) p - 523776 * ((w1 p : ℕ) : Negacyclic.Fq))} ≤ 8 := h1
  refine le_trans (card_mono (r := fun p => 261888 + 256 <
    cabs ((v + g (T om) + sh κ) p - 523776 * ((w1 p : ℕ) : Negacyclic.Fq))) fun p hp' => ?_) h1'
  have e1 : (v + g (T om) + sh κ) p - 523776 * ((w1 p : ℕ) : Negacyclic.Fq) = g (T om) p + (v + sh κ - emb w1) p := by
    simp only [Pi.add_apply, Pi.sub_apply, emb]; ring
  rw [e1]; exact hp'
theorem num_wh : 3 * 2 ^ (12 * 1536) * 2 ^ 16000 ≤ Negacyclic.Q ^ 1536 := by decide +kernel

theorem num_w1 : 3 * N2 * 2 ^ 5000 ≤ Negacyclic.Q ^ 1536 := by
  rw [N2, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem card_G : Fintype.card G = Negacyclic.Q ^ 1536 :=
  (card_fun_gen (q := Negacyclic.Q) (ι := Row)).trans (congrArg (Negacyclic.Q ^ ·) card_Row)

end Whiteout.Base.Good
