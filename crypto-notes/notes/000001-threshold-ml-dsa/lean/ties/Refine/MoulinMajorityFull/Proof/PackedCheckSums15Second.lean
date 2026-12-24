import Refine.MoulinMajorityFull.Proof.CheckSteps
import Refine.MoulinMajorityFull.Proof.PackedCheckSums2
import Refine.MoulinMajorityFull.Proof.PackedCheckWeighed
open Moulin Moulin.Engine MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open MoulinMajority.Check (weightAt)

set_option maxHeartbeats 1000000 in
theorem second_sums_spec' {P : Plan} (hP : Check.Sized P) {G : Setup} {t : MoulinMajority.Task G} {lists : packed.check.Lists}
    {q : Run} {ρ σ : Check.Kp} {pt : ℕ} {μ : Check.Kp} {w : Moulin.Fp} {keeps : Bool} {W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp}
    (hL : ListsIs lists t (P.k1 * P.k2) q ρ σ pt μ w keeps W) (hck : polysPerUnit t ≤ P.k2)
    (hlen : q.x.length + 1 + polysPerUnit t ≤ P.k1 * P.k2) (hxy : q.x.length = q.y.length)
    {own : Slice field.Fp} {M : ℕ → Moulin.Fp} (hown : keeps = true → Check.Tab Check.IsP own.val (32 + 16 * P.k1 + 16 * P.k2) M)
    {pair : Slice field.Fp} {PL : ℕ → Moulin.Fp} (hpair : Check.Tab Check.IsP pair.val 16 PL)
    {sums : Slice field.Fp} {s : ℕ → Moulin.Fp} (hs : Check.Tab Check.IsP sums.val (16 * P.k1 - 16) s)
    {τ : Sums} (hτ : ∀ m < 2 * P.k1 - 2, nth τ m = quad4 s m)
    {r : field.Kp} {ρ₁ : Check.Kp} (hr : Check.Is4 r ρ₁) (k1 : Usize) (hk : k1.val = P.k1) :
    packed.check.second_sums lists own pair sums r k1 ⦃ o =>
      let c₃ := (P.second.folded (firstClaim t q ρ σ pt) 0 0 ρ₁).cons (quad4 PL 0) (quad4 PL 1)
      let c₃' := (P.second.folded (secondClaim q ρ W) (fun m => quad4 (fun j => M (32 + j)) m) τ ρ₁).cons
        (quad4 M (2 * P.k1 + 2)) (quad4 M (2 * P.k1 + 3))
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1.x).val (P.k2 + 1) c₃.x ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1.y).val (P.k2 + 1) c₃.y ∧
      (keeps = true → Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1.xk).val (P.k2 + 1) c₃'.x ∧
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1.yk).val (P.k2 + 1) c₃'.y ∧
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1.z).val 1 (fun _ => c₃'.z)) ∧
      (keeps = false → (show alloc.vec.Vec field.Kp from o.1.xk).val = [] ∧
        (show alloc.vec.Vec field.Kp from o.1.yk).val = [] ∧ (show alloc.vec.Vec field.Kp from o.1.z).val = []) ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o.2).val (8 * (2 * P.k2))
        (flatten fun e => μ * Check.fourthAt P c₃ e +
          if keeps ∧ e < 2 * P.k2 then w • (Check.fourthAt P c₃' e - quad4 (fun j => M (16 * P.k1 + 32 + j)) e) else 0) ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hP.bounds
  have hbig := Audit.usize_big
  unfold packed.check.second_sums
  step with Check.roots_as_points_spec (P := P) k1 hk as ⟨pa, hp1, hp2⟩
  step with starts_spec k1 (by omega) as ⟨at3, eat⟩
  obtain ⟨pts, all⟩ := pa
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with Check.weights_at_spec hr (points := alloc.vec.Vec.deref pts) (Check.Tab.deref hp1) as ⟨wv, hwv⟩
  step with pair_at_spec hpair 0#usize (by simp) as ⟨a0, ha0⟩
  have hwl := hwv.len
  have ha0' : Check.Tab Check.Is4 a0.val 2 fun i => if i = 0 then quad4 PL 0 else quad4 PL 1 :=
    ha0.congr fun i hi => by interval_cases i <;> rfl
  step with tailed_fold_spec b0 b1 b4 (Check.Tab.deref hwv) (Check.Tab.deref hL.x) (Check.Tab.deref hL.y) ha0'
    (Check.Tab.deref hL.tail) (a := lists.first.at) (by rw [hL.place]; omega) b2 as ⟨fx, fy, hfx, hfy⟩
  set c₃ := (P.second.folded (firstClaim t q ρ σ pt) 0 0 ρ₁).cons (quad4 PL 0) (quad4 PL 1) with hc₃
  have hfx' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from fx).val (P.k2 + 1) c₃.x := hfx.congr fun n hn => by
    rcases n with _ | n
    · rfl
    · have hn' : n < P.k2 := by omega
      simp only [hc₃, InnerProduct.cons, Fold.folded, if_pos (show n < P.second.size from hn'),
        Fold.ext, Check.through, firstClaim, smul_eq_mul]
      rfl
  have hfy' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from fy).val (P.k2 + 1) c₃.y := hfy.congr fun n hn => by
    rcases n with _ | n
    · rfl
    · have hn' : n < P.k2 := by omega
      simp only [hc₃, InnerProduct.cons, Fold.folded, if_pos (show n < P.second.size from hn'),
        Fold.ext, Check.through, firstClaim, smul_eq_mul, mul_add, sum_add_distrib]
      rw [hL.place, ← tailAdd_eq P.k1 P.k2 _ _ _ _ hn' (by omega)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm]; rfl
  step with Check.second_products_spec hP (Check.Tab.deref hfx') (Check.Tab.deref hfy') as ⟨pr, hpr⟩
  have hprl : (show alloc.vec.Vec field.Kp from pr).val.length = 2 * P.k2 := hpr.len
  simp only [secret.Secret.new, alloc.vec.Vec.is_empty, bind_tc_ok]
  cases hkp : keeps
  · obtain ⟨hxk0, hyk0, hz0⟩ := hL.plain hkp
    rw [if_pos (by simp [show (show alloc.vec.Vec field.Kp from lists.z).val = [] from hz0])]
    step with tab_vec_usize lists.mu 0#usize hL.mu (by decide) as ⟨f, hf⟩
    simp only [lift, bind_tc_ok]
    obtain ⟨sent, esent, hsent⟩ := spec_imp_exists (both_sent_spec hf (Check.Tab.deref hpr) fp_zero.1
      (Check.empty_tab (fun _ => (0 : Check.Kp))) (Check.empty_tab (fun _ => (0 : Moulin.Fp))) le_rfl (by omega))
    simp only [esent, bind_tc_ok]
    refine (spec_ok _).2 ⟨hfx', hfy', fun h => absurd h (by simp), rfl, rfl, hz0, ?_⟩
    exact hsent.congr fun p _ => by simp; rfl
  · replace hown := hown hkp
    obtain ⟨hxk, hyk, hz1⟩ := hL.kept hkp
    have hzl : (show alloc.vec.Vec field.Kp from lists.z).val.length = 1 := hz1.len
    rw [if_neg (by intro h; simp at h; rw [h] at hzl; simp at hzl)]
    have hat0 : (at3.val[0]'(by simp [at3.property])).val = 32 := by have := congrArg (·[0]?) eat; simpa using this
    have hat1 : (at3.val[1]'(by simp [at3.property])).val = 16 * P.k1 + 16 := by
      have := congrArg (·[1]?) eat; simpa [hk] using this
    have hat2 : (at3.val[2]'(by simp [at3.property])).val = 16 * P.k1 + 32 := by
      have := congrArg (·[2]?) eat; simpa [hk] using this
    have hol : own.val.length = 32 + 16 * P.k1 + 16 * P.k2 := hown.len
    step as ⟨i, ei⟩
    have hi : i.val = 32 := by rw [ei]; exact hat0
    step as ⟨s7, es7⟩
    have hs7 : Check.Tab Check.IsP s7.val (16 * P.k1 + 16 * P.k2) fun j => M (32 + j) := by
      rw [es7, hi]
      refine ⟨by simp [hol]; omega, fun j hj => ?_⟩
      simp only [List.getElem_drop]
      exact hown.get (32 + j) (by simp at hj; omega)
    step with unmasked_spec hs hs7 (by omega) as ⟨hh, hhh⟩
    have hhh' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from hh).val (2 * P.k1 - 2) fun m =>
        nth τ m + quad4 (fun j => M (32 + j)) m := by
      rw [show 2 * P.k1 - 2 = (16 * P.k1 - 16) / 8 by omega]
      refine hhh.congr fun m hm => ?_
      rw [hτ m (by omega)]
    have hhl := hhh'.len
    step with Check.weights_at_spec hr (points := alloc.vec.Vec.deref all) (Check.Tab.deref hp2) as ⟨mv, hmv⟩
    have hmvl := hmv.len
    step with Check.vec_get mv 0#usize hmv as ⟨f, hf⟩
    step with Check.vec_get lists.z 0#usize hz1 as ⟨f1, hf1⟩
    step as ⟨i1, ei1⟩
    step as ⟨l, el, _⟩
    have hl := hhh'.of_slice el (P.k1 - 1) (by omega) (by omega)
    step with Check.less_spec hf1 hl as ⟨f2, hf2⟩
    step as ⟨f3, hf3⟩
    step as ⟨w1, ew, _⟩
    have hw1 := hmv.of_drop ew (2 * P.k1 - 2) (by scalar_tac)
    step with Check.inner_spec hw1 (Check.Tab.deref hhh') le_rfl as ⟨f4, hf4⟩
    step as ⟨f5, hf5⟩
    step as ⟨z', back, ez, eb⟩
    subst ez eb
    step with Check.vec_mut as ⟨_, bk, hbk⟩
    step as ⟨i2, ei2⟩
    have hi2 : i2.val = 16 * P.k1 + 16 := by rw [ei2]; exact hat1
    step as ⟨i3, ei3⟩
    have hi3 : i3.val = 2 * P.k1 + 2 := by rw [ei3, hi2]; omega
    step with pair_at_spec hown i3 (by omega) as ⟨a1, ha1⟩
    have ha1' : Check.Tab Check.Is4 a1.val 2 fun i => if i = 0 then quad4 M (2 * P.k1 + 2) else quad4 M (2 * P.k1 + 3) :=
      ha1.congr fun i hi => by interval_cases i <;> simp [hi3]
    step with Check.fold_spec b0 b1 b4 (Check.Tab.deref hwv) (Check.Tab.deref hxk) (Check.Tab.deref hyk) ha1'
      as ⟨fxk, fyk, hfxk, hfyk⟩
    set c₃' := (P.second.folded (secondClaim q ρ W) (fun m => quad4 (fun j => M (32 + j)) m) τ ρ₁).cons
      (quad4 M (2 * P.k1 + 2)) (quad4 M (2 * P.k1 + 3)) with hc₃'
    have hfxk' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from fxk).val (P.k2 + 1) c₃'.x := hfxk.congr fun n hn => by
      rcases n with _ | n
      · rfl
      · have hn' : n < P.k2 := by omega
        simp only [hc₃', InnerProduct.cons, Fold.folded, if_pos (show n < P.second.size from hn'),
          Fold.ext, Check.through, secondClaim, smul_eq_mul]
        rfl
    have hfyk' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from fyk).val (P.k2 + 1) c₃'.y := hfyk.congr fun n hn => by
      rcases n with _ | n
      · rfl
      · have hn' : n < P.k2 := by omega
        simp only [hc₃', InnerProduct.cons, Fold.folded, if_pos (show n < P.second.size from hn')]
        exact (Check.second_y P (c := secondClaim q ρ W) (y := W.2.1) (fun _ _ => rfl) ρ₁ hn').symm
    step with Check.second_products_spec hP (Check.Tab.deref hfxk') (Check.Tab.deref hfyk') as ⟨kept, hkept⟩
    step with tab_vec_usize lists.mu 0#usize hL.mu (by decide) as ⟨f6, hf6⟩
    step with tab_vec_usize lists.weight 0#usize hL.weight (by decide) as ⟨f7, hf7⟩
    step as ⟨i4, ei4⟩
    have hi4 : i4.val = 16 * P.k1 + 32 := by rw [ei4]; exact hat2
    step as ⟨s19, es19⟩
    have hs19 : Check.Tab Check.IsP s19.val (16 * P.k2) fun j => M (16 * P.k1 + 32 + j) := by
      rw [es19, hi4]
      refine ⟨by simp [hol]; omega, fun j hj => ?_⟩
      simp only [List.getElem_drop]
      exact hown.get (16 * P.k1 + 32 + j) (by simp at hj; omega)
    step with both_sent_spec hf6 (Check.Tab.deref hpr) hf7.1 (Check.Tab.deref hkept) hs19 (by omega) (by omega)
      as ⟨sent, hsent⟩
    refine ⟨hfx', hfy', hfxk', hfyk', ?_, fun h => absurd h (by simp), hsent.congr fun p _ => ?_⟩
    · show Check.Tab Check.Is4 (bk f5).val _ _
      rw [hbk]
      refine hz1.set (g := fun _ => c₃'.z) ?_ fun j hj h0 => absurd (by omega) h0
      rw [hc₃']
      show Check.Is4 f5 (P.second.folded (secondClaim q ρ W) _ τ ρ₁).z
      rw [Check.second_z]
      simpa [Nat.add_comm 1, secondClaim] using hf5
    · rw [hf7.2]
      rfl
end Refine.MoulinMajorityFull.Packed
