import Faest.QProof.IcmCipher
import Faest.QProof.IcmO2H
import Faest.Proof.IdealSpr
/-! A4: a second preimage under a key outside the path, for a fixed target. -/
namespace Faest.QI.Spr
open Prog hiding pure bind
open Ideal Ideal.Spr Ctx SimBad
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

theorem desc_local {E E' : C.Ciph} {j : C.Key} (e : ∀ i, i ≠ j → E'.enc i = E.enc i) (iv α k) (β : Nat)
    (h : j ∉ (desc E iv α k β).2) : desc E' iv α k β = desc E iv α k β := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    by_cases hb : β ≤ α
    · rw [desc, ite_eq_left hb, desc, ite_eq_left hb]
    · rw [desc, ite_eq_right hb] at h
      simp only [List.mem_cons, not_or] at h
      rw [desc, ite_eq_right hb]
      conv => rhs; rw [desc, ite_eq_right hb]
      simp only [ih ((β - 1) / 2) (by omega) h.2, e _ (Ne.symm h.1)]

theorem setKey_enc {κ n} (E E' : Cipher κ n) (k) : (setKey E k E' k).enc k = E'.enc k := by simp [setKey]
theorem setKey_other {κ n} (E E' : Cipher κ n) {k i} (h : i ≠ k) : (setKey E k E' k).enc i = E.enc i := by simp [setKey, h]

theorem setKey_program {κ n} (E : Cipher κ n) (k) (l : List (BitVec n × BitVec n)) (E' : Cipher κ n) :
    setKey E k (program E' k l) k = program (setKey E k E' k) k l := by
  induction l generalizing E' with
  | nil => rfl
  | cons a l ih =>
    have e : setKey E k (swapOut E' k (E'.enc k a.1) a.2) k =
        swapOut (setKey E k E' k) k ((setKey E k E' k).enc k a.1) a.2 := by
      simp only [setKey, swapOut, ite_true]
      congr 1 <;> funext j z <;> by_cases h : j = k <;> simp [h]
    exact (ih _).trans (congrArg (program · k l) e)

/-- The window of the target, with the values under the key of its node. -/
def win (x : Tgt C) (E : C.Ciph) : List (Block × Block) :=
  (pts C x.iv x.n.2).map fun z => (z, E.enc (desc E x.iv x.α x.k x.n.1).1 z)

def Away (x : Tgt C) (E : C.Ciph) (j : C.Key) : Prop :=
  j ∉ (desc E x.iv x.α x.k x.n.1).2 ∧ j ≠ (desc E x.iv x.α x.k x.n.1).1

theorem win_local {x : Tgt C} {E E' : C.Ciph} {j} (e : ∀ i, i ≠ j → E'.enc i = E.enc i) (h : Away x E j) :
    Away x E' j ∧ win x E' = win x E := by
  have := desc_local e x.iv x.α x.k x.n.1 h.1
  unfold Away win
  rw [this, e _ (Ne.symm h.2)]
  exact ⟨h, rfl⟩

theorem off_program (hP : ParamsOK C.P) {x : Tgt C} (hx : Good C x.n) (j : C.Key) {g : C.Ciph → Rat} (hg : ∀ E, 0 ≤ g E)
    (hf : 0 ≤ ff (2 ^ 128) (nb C)) :
    icm (fun E => ind (Off x E j) * g E) * ff (2 ^ 128) (nb C) ≤ icm fun E => g (program E j (win x E)) := by
  rw [← icm_setKey j j, ← icm_setKey j j fun E => g (program E j (win x E)), Rat.mul_comm]
  refine Rat.le_trans (Std.le_of_eq (expect_mul_left _ _ _).symm) (icm_mono fun E hE => ?_)
  by_cases h : Away x E j
  · have loc (E' : C.Ciph) := win_local (E' := setKey E j E' j) (fun i => setKey_other E E') h
    have hn := pts_nodup hP x.iv hx.1
    have p := icm_program j (l := win x E) (by simpa [win, Function.comp_def] using hn) (by
      simp only [win, List.map_map, Function.comp_def]
      rw [List.Nodup, List.pairwise_map]
      exact hn.imp fun ne e => ne (hE.inj e)) fun E' => g (setKey E j E' j)
    rw [show (win x E).length = nb C by simp [win, pts_length]] at p
    simp only [setKey_program] at p
    simp only [(loc _).2]
    rw [← p, Rat.mul_comm]
    refine Rat.mul_le_mul_of_nonneg_right (icm_mono fun E' _ => Rat.mul_le_mul_of_nonneg_right (ind_mono fun o => ?_) (hg _)) hf
    have o2 := o.2.2
    rw [desc_local (fun i => setKey_other E E') _ _ _ _ h.1, setKey_enc, setKey_other E E' (Ne.symm h.2)] at o2
    intro xy hxy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
    exact List.map_inj_left.1 o2 z hz
  · have : icm (fun E' => ind (Off x (setKey E j E' j) j) * g (setKey E j E' j)) = icm fun _ : C.Ciph => (0 : Rat) :=
      icm_congr fun E' _ => by
        rw [ind_false fun o => h (win_local (fun i hi => (setKey_other E E' hi).symm) ⟨o.1, o.2.1⟩).1, Rat.zero_mul]
    rw [this, icm, expect_const, Rat.mul_zero]
    exact expect_nonneg _ fun _ => hg _

theorem avg_key (j : C.Key) : avg (fun i : C.Key => ind (j = i)) = 1 / 2 ^ C.P.lam := by
  rw [avg_congr fun i => ind_congr (eq_comm (a := j) (b := i)), avg_ind_eq, card_bitVec]; simp

theorem off_le_q {σ : Type} (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hff : 1 ≤ cc C * ff (2 ^ 128) (nb C)) {x : Tgt C}
    (hx : Good C x.n) (h : Handler C.SprSig Sig.empty σ) {B : C.QAdv C.SprSig d (Out C)} {p c : Nat} (hB : B.Calls p c)
    (s : σ) (w : σ → Prop) {η : Rat} (hη : 0 < η) :
    icm (fun E => runC H h (ans E) (ans E) B s (qinit d) fun o s χ => ind (w s) * ind (Off x E o.2.2) * qnorm χ) ≤
      cc C * ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p)) := by
  let K (j : C.Key) (o : Out C) (s : σ) (χ : QState d) : Rat := ind (w s ∧ o.2.2 = j) * qnorm χ
  have hK j o s : QF (K j o s) := QF.mul (ind_nonneg _) (ind_le_one _)
  let g (j : C.Key) (E : C.Ciph) := runC H h (ans E) (ans E) B s (qinit d) (K j)
  have hg j E : 0 ≤ g j E := runC_nonneg (fun o s => (hK j o s).nonneg) _ _ _
  have hc := cc_nonneg hm
  have hN : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have hi : (2 : Rat) ^ C.P.lam * (1 / 2 ^ C.P.lam) = 1 := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hN)
  have hε := Rat.le_of_lt (one_div_pos hN)
  have hq := qn_qinit (d := d)
  have hq0 := H3.qn_nonneg (qinit d)
  have hf : 0 ≤ ff (2 ^ 128) (nb C) := by
    apply Rat.not_lt.1; intro l
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt l) hc
    grind
  have e1 (E : C.Ciph) : runC H h (ans E) (ans E) B s (qinit d) (fun o s χ => ind (w s) * ind (Off x E o.2.2) * qnorm χ) =
      2 ^ C.P.lam * avg fun j => ind (Off x E j) * g j E := by
    simp only [g, ← runC_mul_left]
    rw [← expect_bits, ← runC_expect, ← runC_mul_left]
    congr 1; funext o s χ
    rw [expect_bits, avg_congr (g := fun j => (ind (w s) * ind (Off x E o.2.2) * qnorm χ) * ind (o.2.2 = j)) fun j => by
      by_cases e : o.2.2 = j
      · subst e; simp only [K, ind_and]; grind
      · simp only [K, ind_and, ind_false e]; grind, avg_mul_left, avg_key]
    grind
  have e2 (E : C.Ciph) : avg (fun j => g j (program E j (win x E))) ≤
      ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p)) * (1 / 2 ^ C.P.lam) := by
    have r : Rare (bits C.P.lam) (fun j => (ans (program E j (win x E)) : Orc σ _ _)) (ans E) (1 / 2 ^ C.P.lam) := fun _ q => by
      rw [expect_bits, ← avg_key q.key]
      refine avg_mono fun j => ind_mono fun ne => Classical.byContradiction fun e => ne ?_
      have := program_other E (win x E) e
      simp only [Cipher.answer, this.1, this.2]
    have t := mixed (H := H) (h := h) r hK hB s (qinit d) η hη
    have u : (bits C.P.lam).expect (fun j => runC H h (ans E) (ans E) B s (qinit d) (K j)) ≤ 1 / 2 ^ C.P.lam * qnorm (qinit d) := by
      rw [← runC_expect]
      refine runC_le_mul hε (fun o s χ => ?_) _ _ _
      rw [expect_bits, ← avg_key o.2.2, ← avg_mul_right]
      exact avg_mono fun j => Rat.mul_le_mul_of_nonneg_right (ind_mono And.right) (H3.qn_nonneg _)
    rw [expect_bits] at t
    refine Rat.le_trans t ?_
    have a : 1 / 2 ^ C.P.lam * qnorm (qinit d) ≤ 1 / 2 ^ C.P.lam := by
      have := Rat.mul_le_mul_of_nonneg_left hq hε; grind
    have b1 := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := c))
    have b2 := Rat.mul_le_mul_of_nonneg_left a (sq_pos (2 * (p : Rat)))
    have b3 := Rat.mul_le_mul_of_nonneg_left (Levels.add (Rat.le_trans u a) b1) (show 0 ≤ 1 + η by grind)
    have b4 := Rat.mul_le_mul_of_nonneg_left b2 (show 0 ≤ 1 + 1 / η by have := one_div_pos hη; grind)
    grind
  have e3 (j) : icm (fun E => ind (Off x E j) * g j E) ≤ cc C * icm fun E => g j (program E j (win x E)) := by
    have a := Rat.mul_le_mul_of_nonneg_left (off_program hP hx j (hg j) hf) hc
    have b := Rat.mul_le_mul_of_nonneg_left hff
      (expect_nonneg (idealCipher _ _) fun E => Rat.mul_nonneg (ind_nonneg (Off x E j)) (hg j E))
    unfold icm at *; grind
  simp only [e1]
  have e4 := avg_mono e3
  unfold icm at *
  rw [avg_mul_left, ← expect_avg_comm, ← expect_avg_comm] at e4
  rw [expect_mul_left]
  have e5 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans e4 (Rat.mul_le_mul_of_nonneg_left (expect_le _ e2) hc)) (Rat.le_of_lt hN)
  refine Rat.le_trans e5 (Std.le_of_eq ?_)
  generalize (1 : Rat) / 2 ^ C.P.lam = z at hi
  grind

end Faest.QI.Spr
