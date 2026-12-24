import MoulinCores.Proof.Wire.Locks.UntilDraws
import MoulinCores.Proof.Wire.Locks.Drawn

/-! # A message of Release after its secrets are read, on both boards -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Board R} {T : Tbl R} {S : St R} {K : Cells R} {ε : ℝ}
  {j : p.Party} {a : Name} {v : View} {J : Job R} {k β : Four R}

theorem Rel.unqueried (r : Rel C C' (B, T) (S, K)) (nb : ¬ Bad C' (S, K)) (hJ : S.B.jobs (.release a v) = some J)
    (hk : K (.keys (a, v)) = some k) (hw : lone C' J ∉ S.B.who (.release a v)) {z : Hash R} (hz : Holds z (a, v) (lone C' J, k)) :
    T (.hash z) = none := by
  have same {J'} (e : S.B.jobs (rel (labOf z)) = some J') : J' = J := by rw [hz.lab] at e; exact Option.some.inj (e.symm.trans hJ)
  refine (r.hash z fun ⟨J', b, c⟩ => hw ?_).trans (by_contra fun c => ?_)
  · rwa [same b.1, hz.lab] at c
  · rcases r.logged z _ hz.owner c with d | ⟨J', d, e⟩
    · exact nb ⟨r.shown, z, d, J, hz.lab ▸ hJ, k, hz.lab ▸ hk, hz.lab ▸ hz⟩
    · exact e (same d ▸ rfl)
/-- The keeper apart reads a new wrap and a new lock. -/
theorem cover_fresh (F : Fine (R := R) C C' ε) (s : R.Secrets) (m : Last R) (f1 : T (.hash (wrapAt a v (lone C' J) k)) = none)
    (f2 : T (.hash (.lock a v (lone C' J) k)) = none) :
    lawWith tab (cover C' J.setting (merge (apart (R := R) C' J.setting.crew) s k β) (lone C' J) (.release a v) m) T =
      (unif (Hid R)).map fun d => (put m (hid m + d), update (update T (.hash (wrapAt a v (lone C' J) k)) (some d.1))
        (.hash (.lock a v (lone C' J) k)) (some d.2)) := by
  have f2' (w) : update T (.hash (wrapAt a v (lone C' J) k)) w (.hash (.lock a v (lone C' J) k)) = none :=
    (update_of_ne (wrap_ne_lock _ _ _ _ _ _ _ _).symm ..).trans f2
  rw [cover_lone, keys_merge F, unif_prod, PMF.map_bind]
  erw [lawWith_seq, tab_look, ro_none _ f1, PMF.bind_map]
  refine congrArg _ (funext fun w => ?_)
  erw [Function.comp_apply, lawWith_seq, tab_look, ro_none _ (f2' _), PMF.bind_map, PMF.map_comp]
  rfl

theorem unlock_set (M : Notes R) (σ : R.Secrets) (χ : R.Weights)
    (kk : R.keys C' J.setting.crew σ J.setting.marks (apart (R := R) C' J.setting.crew) = k) :
    let rest : Last R := theirs C C' J (σ, χ) a v + ∑ i ∈ (crowd C J).erase (lone C' J), M.sent (.release a v) i
    let W := update M.set (wrapAt a v (lone C' J) k) (some ((M.sent (.release a v) (lone C' J)).1 .pass -
      ((J.total C C' (σ, χ) (.release a v)).1 .pass - rest.1 .pass)))
    (M.unlock C C' J.setting (σ, χ) a v (J.verdict C v)).set = (J.verdict C v).elim W fun x =>
      update W (.lock a v (lone C' J) k) (some ((M.sent (.release a v) (lone C' J)).2 - (x - rest.2))) := by
  have tot : (fun n => R.keys C' J.setting.crew σ J.setting.marks n .pass + if (J.verdict C v).isSome then 0 else (σ .pass n).2) =
      (J.total C C' (σ, χ) (.release a v)).1 .pass := funext fun n => by
    rw [total_fst, wire_pass (C := C)]; split_ifs <;> simp
  subst kk
  rw [← tot]; rfl
/-- After a complete Release on true values the wrap and the lock are set to the values that the first table holds. -/
theorem Rel.unlock (F : Fine (R := R) C C' ε) (r : Rel C C' (B, T) (S, K)) (hJ : S.B.jobs (.release a v) = some J)
    (hk : K (.keys (a, v)) = some k) (hw : lone C' J ∈ S.B.who (.release a v)) (s : R.Secrets) (χ : R.Weights)
    (hs : let s := merge (apart (R := R) C' J.setting.crew) s k β
      ∑ i ∈ crowd C J, B.sent (.release a v) i = J.total C C' (s, χ) (.release a v) - theirs C C' J (s, χ) a v) :
    let N := S.B.toNotes.unlock C C' J.setting (merge (apart (R := R) C' J.setting.crew) s k β, χ) a v (J.verdict C v)
    Rel C C' (B, T) ({ S with B := { S.B with toNotes := N } }, K) := by
  intro N
  obtain ⟨-, k', -, -, h2, -, -, -, h6⟩ := r.begun (a, v) J hJ
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans h2)
  obtain ⟨w1, w2, -⟩ := h6 hw
  have hN := unlock_set (C := C) (a := a) (v := v) S.B.toNotes _ χ (keys_merge F J.setting.crew s k β J.setting.marks)
  dsimp only at hs hN
  change N.set = _ at hN
  have hw1 : N.who = S.B.who := rfl
  have hw2 : N.sent = S.B.sent := rfl
  clear_value N
  generalize merge (apart (R := R) C' J.setting.crew) s k β = σ at hs hN
  have others : ∑ i ∈ (crowd C J).erase (lone C' J), S.B.sent (.release a v) i = ∑ i ∈ (crowd C J).erase (lone C' J), B.sent (.release a v) i :=
    sum_congr rfl fun i hi => (r.other (a, v) i fun J' e => by
      obtain rfl : J = J' := Option.some.inj (hJ.symm.trans e); exact ne_of_mem_erase hi).symm
  have inner : B.sent (.release a v) (lone C' J) = J.total C C' (σ, χ) (.release a v) -
      (theirs C C' J (σ, χ) a v + ∑ i ∈ (crowd C J).erase (lone C' J), S.B.sent (.release a v) i) := by
    rw [others, ← sub_sub, ← hs, ← add_sum_erase _ _ (lone_mem F J), add_sub_cancel_right]
  have wrap (z y) (e : update S.B.set (wrapAt a v (lone C' J) k) (some ((S.B.sent (.release a v) (lone C' J)).1 .pass -
      ((J.total C C' (σ, χ) (.release a v)).1 .pass - (theirs C C' J (σ, χ) a v +
        ∑ i ∈ (crowd C J).erase (lone C' J), S.B.sent (.release a v) i).1 .pass))) z = some y) : T (.hash z) = some y := by
    by_cases c : z = wrapAt a v (lone C' J) k
    · subst c
      rw [update_self] at e
      refine w1.trans (Eq.trans ?_ e)
      rw [show (B, T).1.sent (rel (a, v)) (lone C' J) = _ from inner]; rfl
    · exact r.set z y ((update_of_ne c ..).symm.trans e)
  refine r.setting hw1 hw2 rfl rfl fun z y e => ?_
  replace e := (congrFun hN z).symm.trans e
  rcases hv : J.verdict C v with _ | x
  · rw [hv] at e; exact wrap z y e
  · rw [hv] at e
    have hx : x = (J.total C C' (σ, χ) (.release a v)).2 := by
      simp only [Job.verdict] at hv; split_ifs at hv; exact (Option.some.inj hv).symm
    by_cases c : z = .lock a v (lone C' J) k
    · subst c
      rw [Option.elim_some, update_self] at e
      refine w2.trans (Eq.trans ?_ e)
      rw [show (B, T).1.sent (rel (a, v)) (lone C' J) = _ from inner, hx]; rfl
    · exact wrap z y ((update_of_ne c ..).symm.trans e)
/-- The message that completes a Release. -/
theorem Rel.closing (F : Fine (R := R) C C' ε) {m m' : Last R} {U : Tbl R}
    (r : Rel C C' (noted B j (.release a v) J m, T) ({ S with B := noted S.B j (.release a v) J m', T := U }, K))
    (hk : K (.keys (a, v)) = some k) (hj : j ∈ crowd C J) (hc : (crowd C J).erase j ⊆ S.B.who (.release a v)) (s : R.Secrets) (χ : R.Weights)
    (hm : let s := merge (apart (R := R) C' J.setting.crew) s k β
      m = J.total C C' (s, χ) (.release a v) - theirs C C' J (s, χ) a v - ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i) :
    Rel C C' (noted B j (.release a v) J m, T)
      (closing C C' S j a v J (merge (apart (R := R) C' J.setting.crew) s k β, χ) m' U, K) := by
  unfold Locks.closing
  dsimp only
  split_ifs
  · refine r.unlock F (J := J) (by simp [noted]) hk ?_ s χ ?_
    · have := who_noted S.B (a, v) (a, v) J j m'
      rw [if_pos rfl] at this
      exact this.symm ▸ subset_insert_iff.2 hc (lone_mem F J)
    · intro σ
      have e (i) := sent_noted B (a, v) (a, v) J j i m
      rw [← add_sum_erase _ _ hj, (e j).trans (if_pos ⟨rfl, rfl⟩),
        sum_congr rfl fun i hi => (e i).trans (if_neg fun c => ne_of_mem_erase hi c.2)]
      exact eq_sub_iff_add_eq.1 hm
  · exact r

theorem after_open (hc : ¬ (crowd C J).erase j ⊆ S.B.who (.release a v)) (sχ U u) :
    lawWith (ro (Cell.law R)) (afterDraw C C' S j a v J sχ U u) K =
      (covP C' J sχ.1 j a v u U).map fun o => ((o.1, { S with B := noted S.B j (.release a v) J u, T := o.2 }), K) := by
  simp only [afterDraw, if_neg hc, lawWith_sample_seq, lawWith_pure]; rfl
theorem after_full (hk : K (.keys (a, v)) = some k) (hb : K (.blinds (a, v)) = some β) (hc : (crowd C J).erase j ⊆ S.B.who (.release a v))
    (sχ U u) {h : Hid R} (hh : let s := merge (apart (R := R) C' J.setting.crew) sχ.1 k β
      if j = lone C' J then h = hid u else ∃ ι, K (.inner (a, v)) = some ι ∧
        h = hid (ours C C' J s sχ a v - ∑ i ∈ ((crowd C J).erase j).erase (lone C' J), S.B.sent (.release a v) i) - ι) :
    lawWith (ro (Cell.law R)) (afterDraw C C' S j a v J sχ U u) K =
      let s := merge (apart (R := R) C' J.setting.crew) sχ.1 k β
      let m := put (ours C C' J s sχ a v - ∑ i ∈ (crowd C J).erase j, S.B.sent (.release a v) i) h
      (covP C' J sχ.1 j a v m U).map fun o => ((o.1, closing C C' S j a v J (s, sχ.2) m o.2), K) := by
  simp only [afterDraw, if_pos hc, secretsAt, bind_assoc, pure_bind]
  rw [lawWith_seq, run_cell, ro_some _ hk, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ hb, PMF.pure_bind]
  by_cases c : j = lone C' J
  · rw [if_pos c] at hh
    rw [if_neg (fun d => d.2 c), hh]; rfl
  · rw [if_neg c] at hh
    obtain ⟨ι, e, rfl⟩ := hh
    rw [if_pos ⟨trivial, c⟩, lawWith_seq, lawWith_map, run_cell, ro_some _ e, PMF.pure_map, PMF.pure_bind]; rfl

end MoulinCores.Wire.Locks
