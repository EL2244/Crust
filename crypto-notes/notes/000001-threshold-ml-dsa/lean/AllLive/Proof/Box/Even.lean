import AllLive.Proof.Box.Sound
import AllLive.Proof.Facts.Smooth
/-! # Images are uniform -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
open scoped ENNReal
variable {r : Row} {C : Finset r.Party} {qs : ℕ} {S : Finset r.Party}

theorem one_le_es : 1 ≤ es := by unfold es MomentMatching.e1r εs; norm_num
theorem bit_coins : bit (r := r) Level.coins = bit (r := r) Level.even := by funext A x c w; simp [bit]
theorem images_ratio (hr : V₀ < r.V) {A : Mat} (hA : Good A) (w : Images r) :
    images (r := r) .coins A w ≤ ENNReal.ofReal es ^ r.K * images .even A w := by
  simp only [images, each_apply, if_neg (show Level.coins ≠ .even by decide), if_true]
  calc ∏ k, (nonceLaw r).map (image A) (w k) ≤ ∏ k : Fin r.K, ENNReal.ofReal es * unif (Vec 6 Fq) (w k) :=
        Finset.prod_le_prod' fun k _ => (flatImages r A hr hA).1 (w k)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
variable (C qs) in
/-- The binds that honest parties have left. -/
def left (s : Inner.State r) : ℕ := ∑ j ∈ Cᶜ, (qs - binds s.contents j)
theorem Move.left_le {s s' : Inner.State r} (x : Move C qs s s') : left C qs s' ≤ left C qs s :=
  Finset.sum_le_sum fun j _ => Nat.sub_le_sub_left (x.binds_le j) _
theorem left_bind {s s' : Inner.State r} {m c c' i w} (hc : s.contents[m]? = some c) (h : May C qs s c i)
    (hw : c'.w = update c.w i (some w)) (e : s'.contents = s.contents.set m c') : left C qs s' + 1 = left C qs s := by
  have mem : i ∈ Cᶜ := Finset.mem_compl.2 h.2.1
  have room := h.room
  simp only [left, e, binds_bind hc h.2.2.1 hw]
  rw [← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem, if_pos rfl,
    Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), add_zero]]
  omega
theorem fixed_sample {α β : Type} (g : Bytes → Out) (p : PMF α) (f : α → P β) :
    fixed g (sample p >>= f) = p.bind fun a => fixed g (f a) := rfl
theorem _root_.AllLive.Proof.evens : Evens := by
  intro r C S qs B ok _ _ _ σ snd
  have e1 : 1 ≤ ENNReal.ofReal es := ENNReal.one_le_ofReal.2 one_le_es
  let E := ENNReal.ofReal es ^ r.K
  have E1 : 1 ≤ E := one_le_pow₀ e1
  have := Rime.Core.dom_by (ν := fun _ : Bytes => unif Out) (h := staging C qs .coins) (h' := staging C qs .even)
    (f := do let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r)))
    (l := fun o s => Inner.ending (base (some s.1.1)) o s.2) (l' := fun o s => Inner.ending (base (some s.1.1)) o s.2)
    Rime.tools (fun s => E ^ left C qs s.2) (E ^ (r.N * qs)) (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (fun s => Inv C qs S s.1 s.2) (fun _ => False) (fun g y hy => ?_) (fun g x s hs y hy => ?_) (fun g a s _ => ?_)
    (fun g x s F hs _ => ?_) B
  · refine this.trans (le_of_eq ?_)
    rw [← pow_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_es)]
    congr 2; ring
  · obtain ⟨k, hk, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨t, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]
    refine ⟨inv_start snd hk t, pow_le_pow_right₀ E1 ((Finset.sum_le_card_nsmul _ _ qs fun j _ => Nat.sub_le _ _).trans ?_)⟩
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  · exact ⟨((staging_inv hs x).fixed g y hy).1, id⟩
  · rw [if_neg id]; exact le_mul_of_one_le_left zero_le (one_le_pow₀ E1)
  · obtain ⟨d, s⟩ := s
    simp only [if_false]
    have same (e : staging C qs .coins x (d, s) = staging C qs .even x (d, s)) :
        avg (fixed g (staging C qs .coins x (d, s))) (fun y => E ^ left C qs y.2.2 * F y) ≤
          E ^ left C qs s * avg (fixed g (staging C qs .even x (d, s))) F := by
      rw [← e, ← Rime.Core.avg_mul]
      exact avg_le_avg fun y hy => mul_le_mul_left (pow_le_pow_right₀ E1 ((staging_inv hs x).fixed g y hy).2.2.left_le) _
    cases x with
    | f y => exact same rfl
    | start mu => exact same rfl
    | flag m i x => exact same (by simp only [staging, bit_coins])
    | respond m i x => exact same (by simp [staging])
    | bind m i off =>
      rcases hc : s.contents[m]? with _ | c
      · exact same (by rw [staging_bind_none hc, staging_bind_none hc])
      by_cases h : May C qs s c i
      swap
      · exact same (by rw [staging_bind hc, staging_bind hc, if_neg h, if_neg h])
      have e : afterImages C .coins m i off d s c = afterImages C .even m i off d s c := by
        funext w; simp only [afterImages, planAt, bitsAt, bit_coins]
      rw [staging_bind hc, staging_bind hc, if_pos h, if_pos h, e, fixed_sample, fixed_sample, Rime.Core.avg_bind', Rime.Core.avg_bind']
      refine (Rime.Core.avg_le_of_le (images_ratio ok.width.1 (hs.good (by simpa using h.1)).1) _).trans ?_
      rw [← Rime.Core.avg_mul, ← Rime.Core.avg_mul]
      refine avg_le_avg fun w _ => ?_
      rw [← Rime.Core.avg_mul, ← Rime.Core.avg_mul]
      refine avg_le_avg fun y hy => le_of_eq ?_
      obtain ⟨-, -, c', hw, e⟩ := (afterImages_moves hc h off w).fixed g y hy
      rw [← left_bind hc h hw e, pow_succ']; exact (mul_assoc ..).symm
end AllLive.Proof.Steps
