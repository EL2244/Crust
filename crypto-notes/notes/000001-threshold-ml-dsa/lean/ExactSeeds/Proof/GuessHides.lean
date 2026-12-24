import ExactSeeds.Proof.GuessCount
import ExactSeeds.Proof.GuessRate
import ExactSeeds.Proof.GuessFiner
/-! # A signature that was not released stays hidden behind the high bits and the gate -/
noncomputable section
namespace ExactSeeds.Proof.Guess
open Classical ExactSeeds.Online
open Common.Regularity (fine scale_modq abs_scale_key dvd_of_cast)
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain cAt ctAt keyedOut muOf low_of_passes)
open scoped BigOperators ENNReal

/-- The least opened value at which a place is in doubt. -/
def doubtFrom (w1 : ZMod 16) (e' : ℤ) : ℤ := if 197 < e' then e' else G + e' + if w1 = 0 then 1 else 0
/-- An opened value in range is in doubt only among `R` consecutive values. -/
theorem doubt_range {R e' V : ℤ} {w1 : ZMod 16} (hR : 0 ≤ R) (hV : 197 ≤ V ∧ V ≤ G - 197 + R)
    (h : Xor (Hints w1 e' (lowEnd R V)) (Hints w1 e' (highEnd V))) : doubtFrom w1 e' ≤ V ∧ V < doubtFrom w1 e' + R := by
  simp only [Xor, Hints, lowEnd, highEnd, doubtFrom, G] at *
  have d : 0 ≤ (if w1 = 0 then 1 else 0 : ℤ) := by split_ifs <;> omega
  generalize (if w1 = 0 then 1 else 0 : ℤ) = δ at *
  split_ifs <;> omega

variable (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes)
/-- The high bits of `A y`. -/
def topOn (y : Vec 5 ℤ) : Tops := tops (A.app (modq y))
/-- The shifted low part `κ + c s₂` on the nonce `y`. -/
def lowOn (y : Vec 5 ℤ) : Vec 6 ℤ := fun k => kappa (A.app (modq y) k) + scale (cAt H mu (topOn A y)) s.2 k

variable {H A s mu} in
theorem nonce_of_sig {y : Vec 5 ℤ} {σ : Sig} (h : sigOn H A s mu y = some σ) :
    modq y = σ.z - scale (sampleInBall (H σ.ct)) (modq s.1) := by
  simp only [sigOn, keyedOut] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact (add_sub_cancel_right _ _).symm

variable {H A s mu} in
/-- The plan that is read off the signature on `y` holds the high bits and the shifted low part of `y`. -/
theorem planOf_eq (lt : LowTest) (k2 : size s.2 ≤ 4) {y : Vec 5 ℤ} {σ : Sig} (h : sigOn H A s mu y = some σ) :
    planOf H A (image A s) σ = ⟨topOn A y, cAt H mu (topOn A y), none, none, lowOn H A s mu y, some σ⟩ ∧
      ∀ k, 197 ≤ lowOn H A s mu y k ∧ lowOn H A s mu y k ≤ G - 197 := by
  simp only [sigOn, keyedOut] at h
  split_ifs at h with hp
  obtain rfl := Option.some.inj h
  have hl := low_of_passes hp
  generalize hw : A.app (modq y) = w at *
  have er (k) : (w - scale (cAt H mu (highBits w)) (modq s.2)) k = w k - (scale (cAt H mu (highBits w)) s.2 k : ℤ) := by
    rw [scale_modq]; rfl
  have t1 (k) := (lt (w k) _ (abs_scale_key (H (ctAt H mu (highBits w))) k2 k))
  have t2 (k) := (t1 k).2 fun c => (t1 k).1.1 c (by have := hl k; rwa [lowBits_form, er] at this)
  have t3 (k) := lt (w k - (scale (cAt H mu (highBits w)) s.2 k : ℤ)) 0 (by norm_num)
  simp only [Int.cast_zero, sub_zero, add_zero] at t3
  have t4 (k) := (t3 k).2 fun c => (t3 k).1.1 c (by have := hl k; rwa [lowBits_form, er] at this)
  have et : topOn A y = highBits w := by rw [topOn, hw]; exact funext fun k => (t2 k).1
  have el (k) : lowOn H A s mu y k = kappa (w k) + scale (cAt H mu (highBits w)) s.2 k := by rw [lowOn, hw, et]
  have e : A.app (modq y + scale (cAt H mu (highBits w)) (modq s.1)) - scale (cAt H mu (highBits w)) (image A s) =
      w - scale (cAt H mu (highBits w)) (modq s.2) := by
    rw [Common.app_add, Common.app_scale, show image A s = A.app (modq s.1) + modq s.2 from rfl, Common.scale_add, hw]; abel
  refine ⟨?_, fun k => el k ▸ (t2 k).2.2.2⟩
  show Plan.mk (tops (A.app (modq y + scale (cAt H mu (highBits w)) (modq s.1)) - scale (cAt H mu (highBits w)) (image A s)))
    (cAt H mu (highBits w)) none none (fun k => kappa ((A.app (modq y + scale (cAt H mu (highBits w)) (modq s.1)) -
      scale (cAt H mu (highBits w)) (image A s)) k)) _ = _
  have e1 : tops (w - scale (cAt H mu (highBits w)) (modq s.2)) = highBits w :=
    funext fun k => by rw [tops, er, (t4 k).1]; exact (t2 k).2.1.symm.trans (t2 k).1
  have e2 : (fun k => kappa ((w - scale (cAt H mu (highBits w)) (modq s.2)) k)) = lowOn H A s mu y :=
    funext fun k => by rw [er, el, (t4 k).2.2.1]; exact (t2 k).2.2.1.symm
  rw [e, et, e1, e2]

/-- The value that opens under the hidden summand `m` and the named summands `n`. -/
def openOn (n : Vec 6 ℤ) (y : Vec 5 ℤ) (m : Gate) : Vec 6 ℤ := fun k => lowOn H A s mu y k + (m k).val + n k
/-- `c t₀` at the high bits `a`. -/
def hintAt (a : Tops) : Vec 6 ℤ := scale (cAt H mu a) (low (image A s))
/-- The pass signs, at the high bits `a`, and the band opens on more than 200 places. -/
def Big (a : Tops) (n : Vec 6 ℤ) (y : Vec 5 ℤ) (m : Gate) : Prop :=
  sigOn H A s mu y ≠ none ∧ topOn A y = a ∧ Many S.B a (hintAt H A s mu a) (openOn H A s mu n y m)
def big (a : Tops) (n : Vec 6 ℤ) : ℝ≥0∞ := mean (nonce 5) fun y => mean (unif Gate) fun m => ind (Big H S A s mu a n y m)
/-- The nonce with given indices. -/
def nonceOf (v : Vec 5 (Fin (1048575 + 1))) : Vec 5 ℤ := fun i => -524287 + (v i).val
theorem mean_nonce (φ : Vec 5 ℤ → ℝ≥0∞) : mean (nonce 5) φ = mean (unif _) fun v => φ (nonceOf v) := mean_map' _ _ _
theorem nonceOf_inj {v v' : Vec 5 (Fin (1048575 + 1))} (h : modq (nonceOf v) = modq (nonceOf v')) : v = v' :=
  funext fun i => Fin.ext (by
    obtain ⟨k, hk⟩ := dvd_of_cast (congrFun h i)
    have := (v i).2; have := (v' i).2
    simp only [nonceOf] at hk
    omega)
attribute [local irreducible] sigOn topOn lowOn hintAt Many bandOf views share

/-- With few places in doubt, a guess is right with a chance of at most the share of the views. -/
theorem few_le (lt : LowTest) (k2 : size s.2 ≤ 4) (a : Tops) (n : Vec 6 ℤ) (g : Vec 6 ℤ × Option Band → Sig → ℝ≥0∞)
    (hg : ∀ v, ∑' σ, g v σ ≤ 1) :
    mean (nonce 5) (fun y => mean (unif Gate) fun m =>
      (if topOn A y = a ∧ ¬ Many S.B a (hintAt H A s mu a) (openOn H A s mu n y m) then sigOn H A s mu y else none).elim 0
        (g (openOn H A s mu n y m, bandOf S.B a (hintAt H A s mu a) (openOn H A s mu n y m) m))) ≤ share := by
  have h := guess_le (α := Draw)
    (fun d => (openOn H A s mu n (nonceOf d.1) d.2, bandOf S.B a (hintAt H A s mu a) (openOn H A s mu n (nonceOf d.1) d.2) d.2))
    (fun d => if topOn A (nonceOf d.1) = a ∧ ¬ Many S.B a (hintAt H A s mu a) (openOn H A s mu n (nonceOf d.1) d.2) then
      sigOn H A s mu (nonceOf d.1) else none) (views S.B a (hintAt H A s mu a) n) (fun d d' σ h h' e => ?_)
    (fun d σ h => ?_) g hg
  · rw [mean_unif_prod] at h
    rw [mean_nonce]
    exact h.trans (views_le_share _ _ _ _)
  · obtain ⟨v, m⟩ := d
    obtain ⟨v', m'⟩ := d'
    obtain rfl : v = v' := nonceOf_inj
      ((nonce_of_sig (Option.ite_none_right_eq_some.1 h).2).trans (nonce_of_sig (Option.ite_none_right_eq_some.1 h').2).symm)
    refine congrArg _ (funext fun k => Fin.ext ?_)
    have := congrFun (congrArg Prod.fst e) k
    simp only [openOn] at this
    omega
  · obtain ⟨c, hσ⟩ := Option.ite_none_right_eq_some.1 h
    refine mem_views _ _ _ (fun k => ?_) c.2 _
    have := (planOf_eq lt k2 hσ).2 k
    have := (d.2 k).2
    simp only [openOn, G] at *
    omega

/-- The bound for one value of the high bits and one choice of named summands. -/
theorem one_top (lt : LowTest) (k2 : size s.2 ≤ 4) (a : Tops) (n : Vec 6 ℤ) (g : Vec 6 ℤ × Option Band → Sig → ℝ≥0∞)
    (hg : ∀ v, ∑' σ, g v σ ≤ 1) :
    mean (nonce 5) (fun y => (sigOn H A s mu y).elim 0 fun σ =>
      (fun p : Plan => ind (p.w1 = a) * p.sig.elim 0 fun σ =>
        mean (law (opening S (image A s) p.w1 p.c p.u true n)) fun v => g v σ) (planOf H A (image A s) σ)) ≤
      share + big H S A s mu a n := by
  refine le_trans ?_ (add_le_add (few_le H S A s mu lt k2 a n g hg) le_rfl)
  rw [big, ← mean_add]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_add]
  cases hσ : sigOn H A s mu y with
  | none => exact zero_le
  | some σ =>
    rw [Option.elim_some, (planOf_eq lt k2 hσ).1]
    dsimp only [Option.elim_some]
    by_cases c : topOn A y = a
    · subst c
      rw [ind_pos rfl, one_mul, law_opening, mean_map]
      refine mean_mono _ fun m _ => ?_
      by_cases b : Many S.B (topOn A y) (hintAt H A s mu (topOn A y)) (openOn H A s mu n y m)
      · refine le_trans ?_ le_add_self
        rw [ind_pos (show Big H S A s mu _ n y m from ⟨by simp [hσ], rfl, b⟩)]
        exact (ENNReal.le_tsum σ).trans (hg _)
      · rw [if_pos ⟨rfl, b⟩]
        unfold hintAt
        exact le_self_add
    · rw [ind_neg c, zero_mul]; exact zero_le

/-- The chance that a pass signs and the band opens on more than 200 places, for named summands that read the high bits. -/
def bigAll (n : Tops → Vec 6 ℤ) : ℝ≥0∞ :=
  mean (nonce 5) fun y => mean (unif Gate) fun m => ind (Big H S A s mu (topOn A y) (n (topOn A y)) y m)
theorem sum_big (n : Tops → Vec 6 ℤ) : ∑ a, big H S A s mu a (n a) = bigAll H S A s mu n := by
  simp only [big, ← mean_sum]
  refine congrArg _ (funext fun y => congrArg _ (funext fun m => ?_))
  exact sum_eq_single (topOn A y) (fun a _ ha => ind_neg fun h => ha h.2.1.symm) fun h => absurd (mem_univ _) h
theorem bigAll_le_signs (n : Tops → Vec 6 ℤ) : bigAll H S A s mu n ≤ mean (nonce 5) fun y => ind (sigOn H A s mu y ≠ none) :=
  mean_mono _ fun _ _ => mean_le _ fun _ _ => ind_mono fun h => h.1
theorem bigAll_le_wide (n : Tops → Vec 6 ℤ) : bigAll H S A s mu n ≤ .ofReal (wide S.B A) := by
  let lo (a : Tops) (k) : ℤ := doubtFrom (a k) (hintAt H A s mu a k) - scale (cAt H mu a) s.2 k - n a k
  refine le_trans ?_ (mean_many_le A (D := fun a k => Ico (lo a k) (lo a k + S.B)) fun a k => by simp)
  rw [mean_finerLaw, mean_realDraw]
  refine mean_mono _ fun y _ => mean_mono _ fun m _ => ind_mono fun h => ?_
  have hm := h.2.2
  unfold Many at hm
  refine hm.2.trans_le (card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩)
  have r := doubt_range (Int.natCast_nonneg S.B) (not_not.1 fun c => hm.1.1 (.inl ⟨k, c⟩)) (mem_filter.1 hk).2
  have hk : kappa (A.app (modq y) k) + (m k).val ∈ Ico (lo (tops (A.app (modq y))) k) (lo (tops (A.app (modq y))) k + S.B) := by
    unfold openOn lowOn topOn at r
    simp only [lo, mem_Ico]
    omega
  simp only [finer]
  rw [if_pos (.inr hk)]
  exact Option.some_ne_none _
end ExactSeeds.Proof.Guess
