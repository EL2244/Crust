import Aggregate.Circuit.Proof.BallBase.Bits
import Aggregate.Circuit.Proof.BallBase.Floyd1
import Aggregate.Circuit.Proof.BallBase.Sem

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout) (z : ℕ → W)

theorem xorFold_bit_none (F : WordExpr → ℕ → WordExpr) (f : ℕ → Bool) (p : ℕ)
    (hF : ∀ a t, ((F a t).eval z).getLsbD p = ((a.eval z).getLsbD p ^^ f t)) :
    ∀ (l : List ℕ) (init : WordExpr), (∀ t' ∈ l, f t' = false) →
      ((l.foldl F init).eval z).getLsbD p = (init.eval z).getLsbD p
  | [], _, _ => rfl
  | a :: l, init, h => by
      rw [List.foldl_cons, xorFold_bit_none F f p hF l _ fun t' ht' => h t' (List.mem_cons_of_mem _ ht'), hF,
        h a List.mem_cons_self, Bool.xor_false]

theorem xorFold_bit_of (F : WordExpr → ℕ → WordExpr) (f : ℕ → Bool) (p : ℕ) (t : ℕ)
    (hF : ∀ a t, ((F a t).eval z).getLsbD p = ((a.eval z).getLsbD p ^^ f t)) :
    ∀ (l : List ℕ) (init : WordExpr), l.Nodup → t ∈ l → (∀ t' ∈ l, t' ≠ t → f t' = false) →
      ((l.foldl F init).eval z).getLsbD p = ((init.eval z).getLsbD p ^^ f t)
  | [], _, _, h, _ => by simp at h
  | a :: l, init, hn, hm, hz => by
      rw [List.foldl_cons]
      rcases List.nodup_cons.1 hn with ⟨ha, hl⟩
      by_cases hat : a = t
      · subst hat
        rw [xorFold_bit_none z F f p hF l _ fun t' ht' => hz t' (List.mem_cons_of_mem _ ht') (fun e => ha (e ▸ ht')),
          hF]
      · have hm' : t ∈ l := by rcases List.mem_cons.1 hm with h | h; exacts [absurd h.symm hat, h]
        rw [xorFold_bit_of F f p t hF l _ hl hm' fun t' ht' hne => hz t' (List.mem_cons_of_mem _ ht') hne, hF,
          hz a List.mem_cons_self hat, Bool.xor_false]

theorem orFold_bit (g : ℕ → W) (p : ℕ) : ∀ (l : List ℕ) (init : W),
    (l.foldl (fun a t => a ||| g t) init).getLsbD p = (init.getLsbD p || l.any fun t => (g t).getLsbD p)
  | [], init => by simp
  | a :: l, init => by
      rw [List.foldl_cons, orFold_bit g p l, BitVec.getLsbD_or, List.any_cons, Bool.or_assoc]

theorem rot_nat_bit (e : WordExpr) {o : ℕ} (ho : o < 64) {p : ℕ} (hp : p < 64) :
    ((e.rot (o : ℤ)).eval z).getLsbD p = (e.eval z).getLsbD ((p + 64 - o) % 64) := by
  rw [gb_rot _ _ _ _ hp]
  congr 1
  have : ((o : ℤ) % 64).toNat = o := by omega
  rw [this]; omega

theorem rot_one_bit (e : WordExpr) {p : ℕ} (hp : p < 64) :
    ((e.rot 1).eval z).getLsbD p = (e.eval z).getLsbD ((p + 63) % 64) := by
  rw [gb_rot _ _ _ _ hp]; congr 1

theorem rot_neg_bit (e : WordExpr) {o : ℕ} (ho : o < 64) {p : ℕ} (hp : p < 64) :
    ((e.rot (-(o : ℤ))).eval z).getLsbD p = (e.eval z).getLsbD ((p + o) % 64) := by
  rw [gb_rot _ _ _ _ hp]
  congr 1
  by_cases h0 : o = 0
  · subst h0; simp
  · have : ((-(o : ℤ)) % 64).toNat = 64 - o := by omega
    rw [this]; omega

theorem shl_bit (x : W) (n p : ℕ) (hp : p < 64) : (x <<< n).getLsbD p = (decide (n ≤ p) && x.getLsbD (p - n)) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : n ≤ p
  · have : ¬ p < n := by omega
    simp [h, hp, this]
  · have : p < n := by omega
    simp [h, this]

theorem lowShl_bit (t o p : ℕ) (hp : p < 64) : (low t <<< o).getLsbD p = decide (o ≤ p ∧ p - o < t) := by
  rw [shl_bit _ _ _ hp, low_getLsbD _ _ (by omega)]; simp [Bool.decide_and]

theorem one_shl_bit (t p : ℕ) (hp : p < 64) : (1#64 <<< t).getLsbD p = decide (p = t) := by
  rw [shl_bit _ _ _ hp]
  by_cases h : t ≤ p
  · simp [h, BitVec.getLsbD_one]; omega
  · simp [h]; omega

theorem ones_bit {p : ℕ} (hp : p < 64) : ones.getLsbD p = true := by
  rw [ones, BitVec.getLsbD_allOnes]; simp [hp]

theorem mem_bSteps {bin t : ℕ} : t ∈ bSteps bin ↔ 1 ≤ t ∧ t ≤ 48 ∧ (place t).1 = bin := by
  simp only [bSteps, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; omega

theorem bSteps_nodup (bin : ℕ) : (bSteps bin).Nodup := (List.nodup_range' ..).filter _

theorem run_le {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) : (place t).2 + t ≤ 64 := place_run ⟨t, by omega⟩ h1

theorem runs_disj {t t' : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (h1' : 1 ≤ t') (h2' : t' ≤ 48) (hne : t ≠ t')
    (hb : (place t).1 = (place t').1) : (place t).2 + t ≤ (place t').2 ∨ (place t').2 + t' ≤ (place t).2 :=
  place_disj ⟨t, by omega⟩ ⟨t', by omega⟩ h1 h1' (fun e => hne (congrArg Fin.val e)) hb

theorem bMask_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) :
    (bMask (place t).1).getLsbD ((place t).2 + e) = true := by
  have hr := run_le h1 h2
  rw [bMask, orFold_bit, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨t, mem_bSteps.2 ⟨h1, h2, rfl⟩, by rw [lowShl_bit _ _ _ (by omega)]; simp; omega⟩

theorem bInner_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e + 1 < t) :
    (bInner (place t).1).getLsbD ((place t).2 + e) = true := by
  have hr := run_le h1 h2
  rw [bInner, orFold_bit, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨t, mem_bSteps.2 ⟨h1, h2, rfl⟩, by rw [lowShl_bit _ _ _ (by omega)]; simp; omega⟩

def P (b e : ℕ) : Bool := (z (L.sibOut + b)).getLsbD e

def jbb (t b : ℕ) : Bool := (z (L.jbW ((7 + t) / 8))).getLsbD (8 * ((7 + t) % 8) + b)

def E (lev t e : ℕ) : Bool := (z (eqWd L lev (place t).1)).getLsbD ((place t).2 + e)

theorem jbit_bit (t b : ℕ) (m : W) (p : ℕ) : ((jbit L t b m).eval z).getLsbD p = (jbb L z t b && m.getLsbD p) := by
  rw [jbit, gb_sp]; rfl

theorem bSame_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) (b : ℕ) :
    ((bSame L (place t).1 b).eval z).getLsbD ((place t).2 + e) = !(P L z b e ^^ jbb L z t b) := by
  have hr := run_le h1 h2
  have hp : (place t).2 + e < 64 := by omega
  set f : ℕ → Bool := fun t' => ((((wd (L.sibOut + b)).mask (low t')).rot ((place t').2 : ℤ)).eval z).getLsbD
    ((place t).2 + e) ^^ ((jbit L t' b (low t' <<< (place t').2)).eval z).getLsbD ((place t).2 + e) with hf
  rw [bSame, xorFold_bit_of z _ f _ t (fun a t' => by rw [gb_xor, gb_xor, Bool.xor_assoc]) _ _ (bSteps_nodup _)
    (mem_bSteps.2 ⟨h1, h2, rfl⟩)]
  · rw [gb_kc, hf, ones_bit hp, Bool.true_xor]
    simp only
    rw [rot_nat_bit _ _ (by omega) hp, gb_mask, gb_wd, jbit_bit, lowShl_bit _ _ _ hp,
      low_getLsbD _ _ (Nat.mod_lt _ (by norm_num))]
    have : ((place t).2 + e + 64 - (place t).2) % 64 = e := by omega
    rw [this]; simp [he, P, show (place t).2 + e < 64 from hp]
  · intro t' ht' hne
    obtain ⟨h1', h2', hb⟩ := mem_bSteps.1 ht'
    have hr' := run_le h1' h2'
    have hd := runs_disj h1 h2 h1' h2' (Ne.symm hne) hb.symm
    rw [hf]; simp only
    rw [rot_nat_bit _ _ (by omega) hp, gb_mask, gb_wd, jbit_bit, lowShl_bit _ _ _ hp,
      low_getLsbD _ _ (Nat.mod_lt _ (by norm_num))]
    have a1 : ¬ (((place t).2 + e + 64 - (place t').2) % 64 < t') := by omega
    have a2 : ¬ ((place t').2 ≤ (place t).2 + e ∧ (place t).2 + e - (place t').2 < t') := by omega
    simp [a1, a2]

def SPb (t : ℕ) : Bool := (z L.sp).getLsbD t

def gExpr (t : ℕ) : WordExpr :=
  ((wd (eqWd L 7 (place t).1)).mask (low t <<< (place t).2)).rot (-((place t).2 : ℤ))

theorem gExpr_bit {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) {j : ℕ} (hj : j < 64) :
    ((gExpr L t).eval z).getLsbD j = (decide (j < t) && E L z 7 t j) := by
  have hr := run_le h1 h2
  rw [gExpr, rot_neg_bit _ _ (by omega) hj, gb_mask, gb_wd, lowShl_bit _ _ _ (Nat.mod_lt _ (by norm_num))]
  have key : ((place t).2 ≤ (j + (place t).2) % 64 ∧ (j + (place t).2) % 64 - (place t).2 < t) ↔ j < t := by omega
  simp only [key]
  by_cases hjt : j < t
  · have : (j + (place t).2) % 64 = (place t).2 + j := by omega
    simp [hjt, this, E]
  · simp [hjt]

theorem sigma_bit {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) {i : ℕ} (hi : i < 64) :
    ((sigma L t).eval z).getLsbD i =
      ((decide (1 ≤ i ∧ i - 1 < t) && E L z 7 t (i - 1)) ^^ (decide (i < t) && E L z 7 t i) ^^
        (decide (i = t) && SPb L z t)) := by
  have hg : sigma L t = (gExpr L t).rot 1 ^^^ gExpr L t ^^^ sp L.sp t (1#64 <<< t) := by
    simp only [sigma, gExpr]; rw [if_neg (by omega)]
  rw [hg, gb_xor, gb_xor, rot_one_bit _ _ hi, gExpr_bit L z h1 h2 (Nat.mod_lt _ (by norm_num)),
    gExpr_bit L z h1 h2 hi, gb_sp, one_shl_bit _ _ hi]
  by_cases hi0 : i = 0
  · subst hi0
    have : ¬ ((0 + 63) % 64 < t) := by omega
    simp [this, SPb, Bool.and_comm]
  · have e1 : (i + 63) % 64 = i - 1 := by omega
    have e2 : (1 ≤ i ∧ i - 1 < t) ↔ i - 1 < t := by omega
    rw [e1]; simp only [e2, SPb, Bool.and_comm (decide (i = t))]

theorem sigma0_bit {i : ℕ} (hi : i < 64) : ((sigma L 0).eval z).getLsbD i = (decide (i = 0) && SPb L z 0) := by
  simp only [sigma, if_true]; rw [gb_sp, one_shl_bit _ _ hi, SPb, Bool.and_comm]

theorem sigma_high {t i : ℕ} (ht : t ≤ 48) (hti : t < i) (hi : i < 64) : ((sigma L t).eval z).getLsbD i = false := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0; rw [sigma0_bit L z hi]; simp; omega
  · rw [sigma_bit L z hpos ht hi]
    have a : ¬ (1 ≤ i ∧ i - 1 < t) := by omega
    have b : ¬ i < t := by omega
    have c : i ≠ t := by omega
    simp [a, b, c]

theorem bDiff_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) (lev : ℕ) :
    ((bDiff L (place t).1 lev).eval z).getLsbD ((place t).2 + e) =
      (E L z lev t e ^^ (decide (1 ≤ e) && E L z lev t (e - 1))) := by
  have hr := run_le h1 h2
  have hp : (place t).2 + e < 64 := by omega
  rw [bDiff, gb_xor, gb_wd, rot_one_bit _ _ hp, gb_mask, gb_wd]
  by_cases he0 : e = 0
  · subst he0
    have := inner_before ⟨t, by omega⟩ h1
    simp [this, E]
  · have e1 : ((place t).2 + e + 63) % 64 = (place t).2 + (e - 1) := by omega
    rw [e1, bInner_bit h1 h2 (by omega)]
    simp [E, show 1 ≤ e by omega]

theorem bOld_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) :
    ((bOld L (place t).1).eval z).getLsbD ((place t).2 + e) = ((sigma L (t - 1)).eval z).getLsbD e := by
  have hr := run_le h1 h2
  have hp : (place t).2 + e < 64 := by omega
  set f : ℕ → Bool := fun t' => (((sigma L (t' - 1)).rot ((place t').2 : ℤ)).eval z).getLsbD ((place t).2 + e) with hf
  rw [bOld, xorFold_bit_of z _ f _ t (fun a t' => by rw [gb_xor]) _ _ (bSteps_nodup _)
    (mem_bSteps.2 ⟨h1, h2, rfl⟩)]
  · rw [gb_kc, hf]; simp only
    rw [rot_nat_bit _ _ (by omega) hp]
    have : ((place t).2 + e + 64 - (place t).2) % 64 = e := by omega
    rw [this]; simp
  · intro t' ht' hne
    obtain ⟨h1', h2', hb⟩ := mem_bSteps.1 ht'
    have hr' := run_le h1' h2'
    have hd := runs_disj h1 h2 h1' h2' (Ne.symm hne) hb.symm
    rw [hf]; simp only
    rw [rot_nat_bit _ _ (by omega) hp]
    exact sigma_high L z (by omega) (by omega) (Nat.mod_lt _ (by norm_num))

theorem bS_bit {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) :
    ((bS L (place t).1).eval z).getLsbD ((place t).2 + e) = signBit L z t := by
  have hr := run_le h1 h2
  have hp : (place t).2 + e < 64 := by omega
  set f : ℕ → Bool := fun t' => ((sp (L.xofW 0) t' (low t' <<< (place t').2)).eval z).getLsbD ((place t).2 + e)
    with hf
  rw [bS, xorFold_bit_of z _ f _ t (fun a t' => by rw [gb_xor]) _ _ (bSteps_nodup _)
    (mem_bSteps.2 ⟨h1, h2, rfl⟩)]
  · rw [gb_kc, hf]; simp only
    rw [gb_sp, lowShl_bit _ _ _ hp]
    simp [signBit, he]
  · intro t' ht' hne
    obtain ⟨h1', h2', hb⟩ := mem_bSteps.1 ht'
    have hr' := run_le h1' h2'
    have hd := runs_disj h1 h2 h1' h2' (Ne.symm hne) hb.symm
    rw [hf]; simp only
    rw [gb_sp, lowShl_bit _ _ _ hp]
    have : ¬ ((place t').2 ≤ (place t).2 + e ∧ (place t).2 + e - (place t').2 < t') := by omega
    simp [this]

end Aggregate.Circuit.Rounds.Circ
