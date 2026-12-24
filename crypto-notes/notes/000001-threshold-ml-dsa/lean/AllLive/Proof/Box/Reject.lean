import AllLive.Proof.Box.RejectCharge
import AllLive.Proof.Facts.Cost
/-! # Accept bits are coins, and releases are free of the hidden pieces -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
open Rime.Core (xp Mom Lands)
open scoped ENNReal
variable {r : Row} {C S : Finset r.Party} {qs : ℕ} {a : ℝ} {β : Type}

theorem moment_sum (ha : 1 < a) {n : ℕ} {P P' : Fin n → PMF β} {x : Fin n → ℝ} (h : ∀ i, moment a (P i) (P' i) 1 ≤ xp (x i)) :
    moment a (each n P) (each n P') 1 ≤ xp (∑ i, x i) := by
  refine (Moment.moment_each ha n P P').trans ((Finset.prod_le_prod' fun i _ => h i).trans_eq ?_)
  rw [xp, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
theorem moment_same (ha : 1 < a) (P : PMF β) {x : ℝ} (hx : 0 ≤ x) : moment a P P 1 ≤ xp x :=
  (Rime.Core.moment_one ha P).trans (Rime.Core.xp_zero ▸ Rime.Core.xp_mono hx)
theorem bit_nonneg {g} (F : Figures r g a) : 0 ≤ F.bit := by
  have : 0 < 1 / r.p - 1 := sub_pos.2 (one_lt_one_div F.rate.1 F.rate.2)
  unfold Figures.bit MomentMatching.fF; positivity
variable (F : Figures r #Cᶜ a) (ok : r.Ok) (ha : 2 ≤ a) {d : Data r} {s : Inner.State r} (hs : Inv C qs S d s) (live : s.lost = false)
include ok ha hs live
theorem bit_moment (j) {ch} (h : Picked ch) (w) :
    moment a (bit (r := r) .real s.A (d.2 j) ch w) (bit (r := r) .coins s.A (d.2 j) ch w) 1 ≤ xp F.bit := by
  simp only [bit, if_true, reduceCtorEq, if_false]
  exact (bitCost r _ a F s.A (d.2 j) ch w ok ha (hs.good live).1 ((hs.good live).2 j) h).1
theorem plan_moment (c : Content r) (k) {p : Option Pick} (hp : ∀ y ∈ p, Picked y.c) :
    moment a (planAt C .real d s.A c k p) (planAt C .coins d s.A c k p) 1 ≤ xp (#Cᶜ * F.bit) := by
  have a1 : 1 < a := by linarith
  cases p with
  | none => exact moment_same a1 _ (mul_nonneg (Nat.cast_nonneg _) (bit_nonneg F))
  | some p =>
    refine (Moment.moment_map a1 _ _ _ _).trans ((moment_sum a1 (x := fun j => if j ∈ C then 0 else F.bit) fun j => ?_).trans_eq ?_)
    · split_ifs
      · exact moment_same a1 _ le_rfl
      · exact bit_moment F ok ha hs live j (hp p rfl) _
    · simp [Finset.sum_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]
theorem flags_moment (c : Content r) (hp : c.plan = none) (i x) :
    moment a (flagsLaw .real d s.A c i x) (flagsLaw .coins d s.A c i x) 1 ≤ xp (r.K * F.bit) := by
  have a1 : 1 < a := by linarith
  simp only [flagsLaw, hp]
  refine Rime.Core.moment_each_xp a1 fun k => ?_
  cases e : Inner.steered x k with
  | none => exact moment_same a1 _ (bit_nonneg F)
  | some ch =>
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact bit_moment F ok ha hs live i ⟨⟨o, rfl⟩, by simpa using h2⟩ _
omit live in
theorem sums_moment (two : 2 ≤ #Cᶜ) (dis : Disjoint S C) (c : Content r) (hc : Fine C s.lost c) {want : Finset (Fin r.K)} (hw : #want ≤ 2) :
    moment a (each r.K (sumAt C .real d s c want)) (each r.K (sumAt C .coins d s c want)) 1 ≤ xp (2 * F.release * sumsOf C c) := by
  have a1 : 1 < a := by linarith
  have r0 : 0 ≤ F.release := ENNReal.toReal_nonneg
  refine (moment_sum a1 (x := fun k => if k ∈ want then F.release * sumsOf C c else 0) fun k => ?_).trans (Rime.Core.xp_mono ?_)
  · have nn : 0 ≤ if k ∈ want then F.release * sumsOf C c else 0 := by split_ifs <;> positivity
    unfold sumAt
    cases e : c.plan.bind fun p => (p k).pick with
    | none => exact moment_same a1 _ nn
    | some y =>
      obtain ⟨p, hp, hy⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨live, -, pk, -⟩ := hc.plan p hp
      by_cases h : k ∈ want ∧ c.Released C k
      · have one : sumsOf C c = 1 := if_pos ⟨by rw [hp]; rfl, fun j hj => by obtain ⟨w, hw, -⟩ := h.2 j hj; rw [hw]; rfl⟩
        simp only [if_pos h, if_pos h.1, one, if_true, reduceCtorEq, if_false, Nat.cast_one, mul_one]
        refine (Moment.moment_map a1 _ _ _ _).trans ?_
        rw [hs.star, hs.rest]
        exact sumCost r C S a F s.A y.c d.2 _ ok ha two (hs.good live).1 (fun j _ => (hs.good live).2 j) (pk k y hy) dis
      · simp only [if_neg h]; exact moment_same a1 _ nn
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    gcongr; exact_mod_cast hw
omit F ok ha hs live
theorem two_honest (ok : r.Ok) (few : #C < r.T) : 2 ≤ #Cᶜ := by
  have := ok.size; rw [Finset.card_compl, Fintype.card_fin]; omega
theorem _root_.AllLive.Proof.rejects : Rejects := by
  intro r C S qs B ok few dis _ σ a F snd ha
  have a1 : 1 < a := by linarith
  have two := two_honest ok few
  have ne : Cᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have b0 : 0 ≤ r.K * F.bit := mul_nonneg (Nat.cast_nonneg _) (bit_nonneg F)
  have r0 : 0 ≤ 2 * F.release := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  let Ch (s : Both r) := charge C (r.K * F.bit) (2 * F.release) s.2
  have := Rime.Core.renyi_on (ν := fun _ : Bytes => unif Out) (h := staging C qs .real) (h' := staging C qs .coins)
    (f := do let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r)))
    Rime.tools a1 (fun o s => Inner.ending (base (some s.1.1)) o s.2) Ch (fun s => Inv C qs S s.1 s.2) 0
    (2 * qs * F.release + #Cᶜ * (qs * r.K) * F.bit) (Mom.same a1 (Lands.all _ fun _ => Rime.Core.xp_zero.ge))
    (Paths.lands (fun k hk g _ => ⟨inv_start snd hk g, le_rfl⟩) _) (fun x s hs => ((staging_inv hs x).lands _).mono fun _ h => h.1)
    (fun x s hs => ?_) (fun t ht => ?_) B
  · rwa [zero_add] at this
  swap
  · obtain ⟨i, hi⟩ := ne
    exact (charge_le b0 r0 ht (Finset.mem_compl.1 hi)).trans_eq (by ring)
  obtain ⟨d, s⟩ := s
  have zero {t : Both r} (e : Ch t = Ch (d, s)) : xp (Ch (d, s) - Ch t) ≤ 1 := by rw [e, sub_self, Rime.Core.xp_zero]
  have stay {γ : Type} (v : γ) : Mom (fun _ : Bytes => unif Out) a (pure (v, d, s)) (pure (v, d, s))
      (fun y : γ × Both r => xp (Ch (d, s) - Ch y.2)) 1 := Mom.same a1 (Lands.pure (zero rfl))
  cases x with
  | f y => rw [staging_f, staging_f]; exact Mom.same a1 (Lands.map (Lands.all _ fun _ => zero rfl))
  | start mu => exact Mom.same a1 (Lands.pure (zero (charge_start mu)))
  | bind m i off =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_bind_none hc, staging_bind_none hc]; exact stay _
    have fine := hs.fine c (List.mem_of_getElem? hc)
    rw [staging_bind hc, staging_bind hc]
    split_ifs with h
    swap
    · exact stay _
    have live : s.lost = false := by simpa using h.1
    rw [show images .real s.A = images (r := r) .coins s.A by simp [images]]
    refine Mom.bind a1 (u := fun _ => 1) (Mom.same a1 (Lands.all _ fun _ => le_rfl)) fun w => ?_
    unfold afterImages
    split_ifs with f
    · refine Mom.bind a1 (u := fun _ => 1) (Mom.same a1 (Lands.all _ fun _ => le_rfl)) fun o => ?_
      refine Mom.bind a1 (u := fun _ => xp (-(r.K * F.bit * #Cᶜ))) (Mom.sample a1 (Rime.Core.moment_xp
        (Rime.Core.moment_each_xp a1 fun k => plan_moment F ok ha hs live _ k fun y hy => picked_pickOn hy) (le_of_eq (by ring))))
        fun p => Mom.same a1 (Lands.pure (le_of_eq (congrArg xp ?_)))
      exact (charge_set hc _ rfl).trans (cost_complete fine h f p)
    · refine Mom.same a1 (Lands.pure (zero ?_))
      have := charge_set (C := C) (b := r.K * F.bit) (ρ := 2 * F.release) hc (joined c i w) (s' := put s m (joined c i w)) rfl
      rw [cost_joined, sub_self] at this; exact (sub_eq_zero.1 this).symm
  | flag m i x =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_flag_none hc, staging_flag_none hc]; exact stay _
    have fine := hs.fine c (List.mem_of_getElem? hc)
    rw [staging_flag hc, staging_flag hc]
    split_ifs with h
    swap
    · exact stay _
    refine Mom.map a1 (Mom.sample a1 ?_)
    have e (f) : Ch (d, s) - Ch (d, put s m (flagged c i f)) = _ := charge_set hc (flagged c i f) rfl
    simp only [e]
    cases hp : c.plan with
    | none =>
      simp only [cost_flag_none hp (fine.w i h.1).1 h.2]
      exact Rime.Core.moment_xp (flags_moment F ok ha hs (fine.w i h.1).2 c hp i x) (le_of_eq (by ring))
    | some p =>
      simp only [cost_flag_some (show c.plan.isSome by rw [hp]; rfl), sub_self, flagsLaw, hp]
      exact Rime.Core.moment_xp (moment_same a1 _ le_rfl) (le_of_eq (by ring))
  | respond m i want =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_respond_none hc, staging_respond_none hc]; exact stay _
    have fine := hs.fine c (List.mem_of_getElem? hc)
    rw [staging_respond hc, staging_respond hc]
    split_ifs with h
    swap
    · exact stay _
    refine Mom.map a1 (Mom.sample a1 ?_)
    have e : Ch (d, s) - Ch (d, put s m (wanted c i want)) = _ := (charge_set hc (wanted c i want) rfl).trans (cost_wanted fine h)
    simp only [e]
    obtain ⟨f, -, hw⟩ := h.2
    exact Rime.Core.moment_xp (sums_moment F ok ha hs two dis _ (fine.change (qs := qs) (.respond i want h)) hw.2.1) (le_of_eq (by ring))
end AllLive.Proof.Steps
