import Refine.RangeKeys.Proof.DecideDeal
/-! # Round 7 of key generation -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label Within modQ field)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem inside_spec (part whole : Slice U8) :
    keygen.inside part whole ⦃ b => b = true ↔ ∀ i ∈ nats part.val, i ∈ nats whole.val ⦄ := by
  unfold keygen.inside keygen.inside_loop
  refine spec_mono (all_loop _ (fun j => (nats part.val)[j]! ∈ nats whole.val) _ _ _ (by simp) ?_ ?_) fun r h => h.trans ?_
  · intro j it it' good _ hj e
    have hj' : j.val < part.val.length := by simpa using hj
    unfold keygen.inside_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨o, h1, h2⟩
    rw [nats_at _ hj', ← hi]
    rcases o with _ | k
    · exact (spec_ok _).2 ⟨_, rfl, by simp [h1.1 rfl]⟩
    · exact (spec_ok _).2 ⟨_, rfl, (and_iff_left (by by_contra c; cases h1.2 c)).symm⟩
  · intro it it' good e
    unfold keygen.inside_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · have : part.len.val = (nats part.val).length := by simp
    rw [this]
    exact .trans ⟨fun c k => c.2 k (by simp), fun c => ⟨rfl, fun k _ => c k⟩⟩ (all_get (p := (· ∈ nats whole.val)))

theorem distinct_spec (p : Slice U8) : keygen.distinct p ⦃ b => b = true ↔ (nats p.val).Nodup ⦄ := by
  unfold keygen.distinct keygen.distinct_loop
  refine index_loop _ (fun j (y : Std.Array Bool 256#usize × Bool) => (∀ k < 256, y.1.val[k]! = true ↔ k ∈ (nats p.val).take j) ∧
    (y.2 = true ↔ ((nats p.val).take j).Nodup)) _ _ _ _ (by simp) ⟨fun k hk => by
      rw [Refine.Nilas.repeat_at _ _ _ hk]; simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨seen, good⟩ hj e ⟨s1, s2⟩
    have hj' : j.val < p.val.length := by simpa using hj
    unfold keygen.distinct_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at s1 s2
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = i.val := by rw [hi1]; simp
    have l1 : i.val < 256 := by scalar_tac
    step as ⟨b, hb⟩
    have hb' : b = true ↔ i.val ∈ (nats p.val).take j.val := by
      rw [← s1 _ l1, hb, getElem!_pos seen.val i.val (by simpa using l1)]; simp only [e1]
    apply spec_bind (clear_flag b good)
    intro good1 hg1
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = i.val := by rw [hi3, hi2, ← hi]; simp
    step as ⟨a, ha⟩
    have et : (nats p.val).take (j.val + 1) = (nats p.val).take j.val ++ [i.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hj'), hi]; simp [nats]
    refine ⟨_, rfl, fun k hk => ?_, ?_⟩
    · rw [et, ha, Array.set_val_eq, get_set! _ _ _ _ (by simp; omega), e3, List.mem_append, ← s1 k hk]
      split <;> rename_i c <;> simp [c]
    · rw [et, hg1, s2, hb', List.nodup_append_comm]; simp [and_comm]
  · rintro it it' ⟨seen, good⟩ e ⟨-, s2⟩
    unfold keygen.distinct_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at s2⟩

theorem plan_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (counted x : Slice U8) :
    keygen.Plan.decode grp sh counted x ⦃ r => Gives id planOf (fun π => (planOf π).Ok g (nats counted.val) ∧ Within q 6 π.sum.val ∧
      π.marks.val.length = 32 * (shapeOf sh).usable g π.passing.val.length ∧ x.val.length ≤ 2 ^ 20) r
        (readPlan g (shapeOf sh) (nats counted.val) (bytes x.val)) ⦄ := by
  have big := usize_big
  have hf := h.f
  obtain ⟨-, -, -, -, a5, -⟩ := group_sizes h.ok
  have hQ : nilas.vector.Q_BITS = 23#u32 := by unfold nilas.vector.Q_BITS; rfl
  have hK : nilas.suite.K = 6#usize := by unfold nilas.suite.K; rfl
  have hu (p : ℕ) : (shapeOf sh).usable g p ≤ 8192 := (min_le_left _ _).trans (hs.2.1.trans h.ok.2.2.2.2.2.2.2)
  unfold keygen.Plan.decode readPlan
  rw [hQ, hK, bytes_length]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨a, ha⟩
  rw [show 4416 + (g.f + 1) = a.val by omega]
  step as ⟨i3, hi3⟩
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l1 : a.val < x.val.length := by scalar_tac
  step as ⟨i4, hi4⟩
  step as ⟨p, hp⟩
  rw [show ((bytes x.val)[a.val]!).val = p.val by rw [bytes_get, hp, getElem!_pos x.val _ l1]; rfl]
  have lp : p.val < 256 := by scalar_tac
  step as ⟨i6, hi6⟩
  have e6 : i6.val = p.val := by rw [hi6]; simp
  step as ⟨e, he⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  have e9 : i9.val = p.val := by rw [hi9, hi8, ← hp]; simp
  step with usable_spec h sh hs i9 (by omega) as ⟨u, hu'⟩
  rw [e9] at hu'
  have := hu p.val
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  rw [← hu']
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l2 : x.val.length = a.val + 1 + p.val + 32 * u.val := by scalar_tac
  step with Refine.Nilas.get_vector_spec x 0#usize 23#u32 (by simp) (by simp) (by simp; omega) as ⟨sum, s1, s2⟩
  step as ⟨s, hs'⟩
  step with Refine.Nilas.below_q_spec as ⟨b, hb⟩
  have hb' : Within q 6 sum.val ↔ ∀ i < 1536, field 23 (bytes x.val) i < q :=
    forall₂_congr fun i hi => by rw [s2 i hi]; rfl
  rw [hs', to_slice_val] at hb
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr fun c => ‹¬ b = true› (hb.2 (hb'.2 c))))
  have hw := hb.1 ‹_›
  rw [if_neg (not_or.2 ⟨not_not.2 l2, not_not.2 (hb'.1 hw)⟩)]
  step as ⟨i13, hi13⟩
  step as ⟨t1, ht1, lt1⟩
  step as ⟨K, hK'⟩
  step as ⟨i14, hi14⟩
  step as ⟨t2, ht2, lt2⟩
  step as ⟨P, hP⟩
  have eK : numbers (cut (bytes x.val) 4416 (g.f + 1)) = nats K.val := by
    rw [← bytes_cut, numbers_bytes, hK', ht1, slice_eq_cut, hi13, show a.val - 4416 = g.f + 1 by omega]
  have eP : numbers (cut (bytes x.val) (a.val + 1) p.val) = nats P.val := by
    rw [← bytes_cut, numbers_bytes, hP, ht2, slice_eq_cut, hi14, show e.val - (a.val + 1) = p.val by omega]
  rw [eK, eP]
  step with rising_spec h as ⟨b1, hb1⟩
  rw [deref_val, numbers_bytes] at hb1
  have : (if b1 = true then keygen.distinct P.deref else ok false) ⦃ y => y = true ↔ g.Rising (nats K.val) ∧ (nats P.val).Nodup ⦄ := by
    split
    · exact spec_mono (distinct_spec _) fun _ c => by simp [c, hb1.1 ‹_›]
    · exact (spec_ok _).2 ⟨fun c => (Bool.false_ne_true c).elim, fun c => absurd (hb1.2 c.1) ‹_›⟩
  apply spec_bind this
  intro ap hap
  split
  swap
  · exact (spec_ok _).2 (if_neg fun c => ‹¬ ap = true› (hap.2 ⟨c.1, c.2.1⟩))
  step with inside_spec as ⟨b2, hb2⟩
  rw [deref_val, deref_val] at hb2
  split
  swap
  · exact (spec_ok _).2 (if_neg fun c => ‹¬ b2 = true› (hb2.2 c.2.2.1))
  step with inside_spec as ⟨b3, hb3⟩
  rw [deref_val] at hb3
  split
  swap
  · exact (spec_ok _).2 (if_neg fun c => ‹¬ b3 = true› (hb3.2 c.2.2.2))
  step as ⟨t3, ht3, lt3⟩
  step as ⟨m, hm⟩
  have all := And.intro (hap.1 ‹_›).1 (And.intro (hap.1 ‹_›).2 (And.intro (hb2.1 ‹_›) (hb3.1 ‹_›)))
  have lP : P.val.length = p.val := by rw [hP, show t2.val.length = _ from lt2]; omega
  have lK : (nats K.val).length = g.f + 1 := by rw [nats_length, hK', show t1.val.length = _ from lt1]; omega
  have lm : m.val.length = 32 * u.val := by rw [hm, show t3.val.length = _ from lt3, show x.length = _ from l2]; omega
  refine ⟨(if_pos all).trans (congrArg _ ?_), ⟨lK, all⟩, hw, ?_, by omega⟩
  · have : modQ 6 sum.val = bodyOf (bytes x.val) := funext fun i => by simp [modQ, bodyOf, s2 i.val i.isLt]
    simp [planOf, this, hm, ht3, bytes_drop, show e.val = a.val + 1 + p.val by omega]
  · show m.val.length = 32 * (shapeOf sh).usable g P.val.length
    rw [lP, ← hu', lm]

theorem echo_plan_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.DealEchoed)
    (hx : Own g x.session.group (EchoedGood g x)) : keygen.Spared.echo x grp req ⦃ r =>
      Moves id plannedOf (PlannedGood g) r ((echoedOf x).echo O g (bytes req.val)) ⦄ := by
  unfold keygen.Spared.echo DealEchoed.echo
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (echoedOf x).session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  rw [show (echoedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with plan_spec U.group x.session.shape hg.1.1.1 x.counted.deref req as ⟨r1, h1⟩
  rw [deref_val] at h1
  rcases r1 with π | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show readPlan g (echoedOf x).session.shape (echoedOf x).counted _ = _ from h1]; rfl)
  obtain ⟨h1, p1, p2, p3, p4⟩ := h1
  rw [show readPlan g (echoedOf x).session.shape (echoedOf x).counted _ = _ from h1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with label_plan_spec U.runs x.deal req U.wide (by omega) as ⟨d, hd⟩
  step with links_echo_spec U _ hg.1.1.2.2 as ⟨reply, hrep⟩
  exact ⟨by simp only [plannedOf, hrep, hd]; rfl, hg, p1, p2, p3⟩

end Refine.RangeKeys
