import Gyre.Async.Proof.Model.OpeningClaims
import Gyre.Async.Proof.Model.OpeningSent

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

theorem idxOf_filter_range {p : ℕ → Bool} : ∀ {n r : ℕ}, r < n → p r = true →
    ((List.range n).filter p).idxOf r = (List.range r).countP p
  | 0, r, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, r, h, hp => by
    rw [List.range_succ, List.filter_append, List.idxOf_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [if_pos (List.mem_filter.2 ⟨List.mem_range.2 h, hp⟩)]
      exact idxOf_filter_range h hp
    · rw [if_neg fun hm => lt_irrefl _ (List.mem_range.1 (List.mem_filter.1 hm).1), List.countP_eq_length_filter]
      simp [hp]

section Circuit

variable {s : Sid P A} {η : Shape} {V V' : Step → List A} {vals vals' : List (Step × List A)} {ms : List ℕ}

theorem mem_live {r : ℕ} : r ∈ c.liveAttempts s η V ↔ c.liveAttempt s η V r = true := by
  simp [Ctx.liveAttempts, Ctx.liveAttempt, Ctx.preSteps]

theorem live_lt {r : ℕ} (h : c.liveAttempt s η V r = true) : r < c.circ.nattempts s η := by
  simp only [Ctx.liveAttempt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem attemptSetOf_eq {r : ℕ} (h : r ∈ c.liveAttempts s η V) : c.attemptSetOf (c.liveAttempts s η V) r = c.attemptSetNumber s η V r := by
  have hr := mem_live.1 h
  simp only [Ctx.liveAttempt, Bool.and_eq_true, decide_eq_true_eq] at hr
  unfold Ctx.attemptSetOf Ctx.attemptSetNumber Ctx.liveAttempts
  congr 1
  refine (idxOf_filter_range (p := fun r => c.circ.live s η (valsOn V (c.preSteps s η)) r) hr.1 hr.2).trans ?_
  refine List.countP_congr fun r' hr' => ?_
  have : r' < c.circ.nattempts s η := lt_trans (List.mem_range.1 hr') hr.1
  simp [Ctx.liveAttempt, Ctx.preSteps, this]

theorem mem_attemptSet {k r : ℕ} :
    r ∈ c.attemptSetAttempts (c.liveAttempts s η V) k ↔ c.liveAttempt s η V r = true ∧ c.attemptSetNumber s η V r = k := by
  rw [mem_attemptSetAttempts]
  exact ⟨fun h => ⟨mem_live.1 h.1, attemptSetOf_eq h.1 ▸ h.2⟩, fun h => ⟨mem_live.2 h.1, (attemptSetOf_eq (mem_live.2 h.1)).trans h.2⟩⟩

theorem accepted_eq {r : ℕ} : c.accepted Faults.none s η V r = c.acceptedAttempt s η V r := by
  simp only [Ctx.accepted, Ctx.voided, Ctx.acceptedAttempt, Ctx.voidAttempt, flag_off, Bool.false_or]

theorem first_iff {r : ℕ} : c.firstAccepted s η V r = true ↔ c.acceptedAttempt s η V r = true ∧ ∀ r' < r,
    c.liveAttempt s η V r' = true → c.attemptSetNumber s η V r' = c.attemptSetNumber s η V r → c.acceptedAttempt s η V r' = false := by
  simp only [Ctx.firstAccepted, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, and_imp]

theorem picked_eq {r : ℕ} (hr : c.liveAttempt s η V r = true) :
    c.picked Faults.none s η (c.liveAttempts s η V) V r = c.firstAccepted s η V r := by
  rw [Bool.eq_iff_iff, first_iff]
  simp only [Ctx.picked, flag_off, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', mem_attemptSet, accepted_eq, attemptSetOf_eq (mem_live.2 hr)]
  refine and_congr_right fun _ => ⟨fun h r' hlt hl hw => (h r' ⟨hl, hw⟩).resolve_left (by omega), fun h r' hr' => ?_⟩
  by_cases hle : r ≤ r'
  · exact Or.inl hle
  · exact Or.inr (h r' (by omega) hr'.1 hr'.2)

theorem signed_iff {m k : ℕ} : c.attemptSetSigned s η V m k = true ↔ ∃ r, c.liveAttempt s η V r = true ∧
    c.attemptSetNumber s η V r = k ∧ c.firstAccepted s η V r = true ∧ (c.attemptResult s η m V r).isSome = true := by
  simp only [Ctx.attemptSetSigned, Ctx.attemptResult, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  exact ⟨fun ⟨r, _, ⟨⟨a, b⟩, d⟩, e⟩ => ⟨r, a, b, d, e⟩, fun ⟨r, a, b, d, e⟩ => ⟨r, live_lt a, ⟨⟨a, b⟩, d⟩, e⟩⟩

theorem signed_eq (m k : ℕ) :
    c.attemptSetSigns Faults.none s η (c.liveAttempts s η V) V m k = c.attemptSetSigned s η V m k := by
  rw [Bool.eq_iff_iff, signed_iff]
  simp only [Ctx.attemptSetSigns, List.any_eq_true, Bool.and_eq_true, mem_attemptSet]
  exact ⟨fun ⟨r, ⟨a, b⟩, d, e⟩ => ⟨r, a, b, picked_eq a ▸ d, e⟩, fun ⟨r, a, b, d, e⟩ => ⟨r, ⟨a, b⟩, (picked_eq a).trans d, e⟩⟩

theorem serves_of {k j : ℕ} (h : c.serves Faults.none s η (msgAt ms) (c.liveAttempts s η V) V k = some j) :
    c.Serves s η V ms k j := by
  refine ⟨fun a => (c.serves Faults.none s η (msgAt ms) (c.liveAttempts s η V) V a).getD 0, by simp only [h]; rfl, ?_⟩
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro ha
    obtain ⟨j', h1, -⟩ := serves_mono h ha
    obtain ⟨i, m, hi, hm, rfl⟩ := serves_succ h1
    have e := ih (by omega)
    simp only [hi, Option.getD_some] at e
    simp only [h1, Option.getD_some, List.range_succ, List.countP_append, List.countP_singleton, hi, hm,
      Option.any_some, signed_eq]
    split_ifs <;> omega

theorem tested_of {r : ℕ} (h : ∀ u ∈ c.testReads s η (valsAt vals) r, u ∈ vals.map (·.1)) : c.Tested s η vals r := by
  unfold Ctx.testReads at h
  refine ⟨fun u hu => h u (List.mem_append_left _ hu), fun hv u hu => h u (List.mem_append_right _ ?_)⟩
  have hv' : c.voided s η (valsAt vals) r = false := hv
  simp [hv', hu]

theorem settled_of {k : ℕ} (h : ∀ r, c.liveAttempt s η (valsAt vals) r = true → c.attemptSetNumber s η (valsAt vals) r = k →
    ∀ u ∈ c.settleReads Faults.none s η (c.liveAttempts s η (valsAt vals)) (valsAt vals) r, u ∈ vals.map (·.1)) :
    c.Settled s η vals k := by
  refine ⟨fun r hl hw => tested_of fun u hu => h r hl hw u (List.mem_append_left _ hu), ?_⟩
  by_cases e : ∃ r, c.liveAttempt s η (valsAt vals) r = true ∧ c.attemptSetNumber s η (valsAt vals) r = k ∧
      c.acceptedAttempt s η (valsAt vals) r = true
  · obtain ⟨hl, hw, ha⟩ := Nat.find_spec e
    have hf : c.firstAccepted s η (valsAt vals) (Nat.find e) = true := first_iff.2 ⟨ha, fun r' hlt hl' hw' =>
      Bool.eq_false_iff.2 fun ha' => Nat.find_min e hlt ⟨hl', hw'.trans hw, ha'⟩⟩
    exact Or.inr ⟨_, hl, hw, hf, h _ hl hw _ (List.mem_append_right _ (by simp [picked_eq hl, hf]))⟩
  · exact Or.inl fun r hl hw => Bool.eq_false_iff.2 fun ha => e ⟨r, hl, hw, ha⟩

theorem inTurn_of_needs {st : Step} {r j : ℕ} (hr : st.attemptNo = some r)
    (n1 : vals.map (·.1) = c.needList Faults.none s η (valsAt vals) st)
    (n2 : c.servedBy Faults.none s η (msgAt ms) (valsAt vals) st = some j) : c.InTurn s η vals ms j st r := by
  obtain ⟨k1, k2⟩ := (servedBy_attempt hr).1 n2
  have hL := live_of_runs hr k1
  have hl := mem_live.1 hL
  have hw := attemptSetOf_eq hL
  refine ⟨fun k hk => n1 ▸ pre_needs hr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), hl, hw ▸ serves_of k2,
    fun k hk => settled_of fun r' hl' hw' u hu => n1 ▸ earlier_needs hr (mem_earlier (mem_live.2 hl') ?_ hu), ?_, ?_⟩
  · rw [attemptSetOf_eq (mem_live.2 hl'), hw, hw']
    exact hk
  · rintro rfl
    simp only [Ctx.runsAttempt, Ctx.looseAttempt_none, flag_off, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at k1
    exact k1.2
  · rintro rfl
    simp only [Ctx.runsAttempt, Ctx.looseAttempt_none, flag_off, Bool.false_or, Bool.and_eq_true] at k1
    exact ⟨picked_eq hl ▸ k1.2, fun r' hle hl' hw' => tested_of fun u hu =>
      n1 ▸ test_needs (mem_attemptSet.2 ⟨hl', hw'.trans hw.symm⟩) hle hu⟩

theorem trueInTurn_of {D : Stmts P A} {st : Step} {xs : List A} (h : c.TrueOpen Faults.none s D ms none st xs) :
    c.TrueInTurn Faults.none s D ms st xs := by
  induction h with
  | @mk st vals j xs hv hj _ hx ih =>
    obtain ⟨k1, k2⟩ := needsOn_spec.1 hv
    refine .mk (fun u hu => k1 ▸ reads_needs hu) hj (fun e => ?_) (fun r hr => inTurn_of_needs hr k1 k2) ih ?_
    · rw [servedBy_other e] at k2
      exact ⟨(Option.some.inj k2).symm, k1.trans (needList_other e)⟩
    · rw [hx, Ctx.pubAt, ite_self]

theorem first_unique {r r' : ℕ} (hl : c.liveAttempt s η V r = true) (hl' : c.liveAttempt s η V r' = true)
    (hw : c.attemptSetNumber s η V r = c.attemptSetNumber s η V r') (h : c.firstAccepted s η V r = true)
    (h' : c.firstAccepted s η V r' = true) : r = r' := by
  rcases lt_trichotomy r r' with e | e | e
  · exact absurd ((first_iff.1 h').2 r e hl hw) (by simp [(first_iff.1 h).1])
  · exact e
  · exact absurd ((first_iff.1 h).2 r' e hl' hw.symm) (by simp [(first_iff.1 h').1])

theorem serves_unique {k j j' : ℕ} (h : c.Serves s η V ms k j) (h' : c.Serves s η V' ms k j')
    (e : ∀ b < k, ∀ m, c.attemptSetSigned s η V m b = c.attemptSetSigned s η V' m b) : j = j' := by
  obtain ⟨index, rfl, hi⟩ := h
  obtain ⟨index', rfl, hi'⟩ := h'
  suffices ∀ a ≤ k, index a = index' a from this k (le_refl _)
  intro a
  induction a using Nat.strong_induction_on with | _ a ih => ?_
  intro ha
  rw [hi a ha, hi' a ha]
  congr 1
  refine List.countP_congr fun b hb => ?_
  have hb := List.mem_range.1 hb
  rw [ih b hb (by omega), funext (e b (by omega))]

theorem accepted_both (hb : Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1))) {r : ℕ}
    (t : c.Tested s η vals r) (t' : c.Tested s η vals' r) :
    c.acceptedAttempt s η (valsAt vals) r = c.acceptedAttempt s η (valsAt vals') r := by
  have hv : c.voidAttempt s η (valsAt vals) r = c.voidAttempt s η (valsAt vals') r := by
    unfold Ctx.voidAttempt
    rw [valsOn_congr fun u hu => hb u (t.1 u hu) (t'.1 u hu)]
  unfold Ctx.acceptedAttempt
  cases e : c.voidAttempt s η (valsAt vals') r
  · rw [hv, e, valsOn_congr fun u hu => hb u (t.2 (hv.trans e) u hu) (t'.2 e u hu)]
  · rw [hv, e]
    rfl

theorem index_unique (hb : Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1))) {st : Step}
    {r j j' : ℕ} (h : c.InTurn s η vals ms j st r) (h' : c.InTurn s η vals' ms j' st r) : j = j' := by
  have el : c.liveAttempt s η (valsAt vals) = c.liveAttempt s η (valsAt vals') := by
    funext a
    unfold Ctx.liveAttempt
    rw [valsOn_congr (V' := valsAt vals') fun u hu => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
      exact hb _ (h.1 k (List.mem_range.1 hk)) (h'.1 k (List.mem_range.1 hk))]
  have ew : c.attemptSetNumber s η (valsAt vals) = c.attemptSetNumber s η (valsAt vals') := by
    funext a
    unfold Ctx.attemptSetNumber
    rw [el]
  obtain ⟨-, -, sv, se, -⟩ := h
  obtain ⟨-, -, sv', se', -⟩ := h'
  rw [← ew] at sv' se'
  refine serves_unique sv sv' fun b hlt m => ?_
  obtain ⟨t, u⟩ := se b hlt
  obtain ⟨t', u'⟩ := se' b hlt
  rw [← el, ← ew] at t' u'
  have ea : ∀ a, c.liveAttempt s η (valsAt vals) a = true → c.attemptSetNumber s η (valsAt vals) a = b → _ :=
    fun a hl hw => accepted_both hb (t a hl hw) (t' a hl hw)
  have ef : ∀ a, c.liveAttempt s η (valsAt vals) a = true → c.attemptSetNumber s η (valsAt vals) a = b →
      (c.firstAccepted s η (valsAt vals) a = true ↔ c.firstAccepted s η (valsAt vals') a = true) := fun a hl hw => by
    rw [first_iff, first_iff, ← el, ← ew, ← ea a hl hw]
    exact and_congr_right fun _ => forall₂_congr fun a' _ => forall₂_congr fun hl' hw' => by
      rw [ea a' hl' (hw'.trans hw)]
  rw [Bool.eq_iff_iff, signed_iff, signed_iff, ← el, ← ew]
  refine exists_congr fun a => and_congr_right fun hl => and_congr_right fun hw => ?_
  rw [← ef a hl hw]
  refine and_congr_right fun hf => ?_
  have ha := (first_iff.1 hf).1
  have hv : c.voidAttempt s η (valsAt vals) a = false := by
    simp only [Ctx.acceptedAttempt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact ha.1
  have hv' : c.voidAttempt s η (valsAt vals') a = false := by
    rw [ea a hl hw] at ha
    simp only [Ctx.acceptedAttempt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact ha.1
  rw [attemptResult_congr (V' := valsAt vals') fun w hw' => ?_]
  rcases List.mem_cons.1 hw' with rfl | hw'
  · refine hb _ ?_ ?_
    · rcases u with u | ⟨a', l1, l2, l3, l4⟩
      · exact absurd (u a hl hw) (by simp [ha])
      · exact first_unique l1 hl (l2.trans hw.symm) l3 hf ▸ l4
    · rcases u' with u' | ⟨a', l1, l2, l3, l4⟩
      · exact absurd (u' a hl hw) (by simp [← ea a hl hw, ha])
      · exact first_unique l1 hl (l2.trans hw.symm) ((ef a' l1 l2).2 l3) hf ▸ l4
  · exact hb w ((t a hl hw).2 hv w hw') ((t' a hl hw).2 hv' w hw')

theorem trueInTurn_unique {F : Faults} {D : Stmts P A} (hR : c.ReadsNamed) :
    ∀ {st : Step} {xs : List A}, c.TrueInTurn F s D ms st xs → ∀ {xs' : List A}, c.TrueInTurn F s D ms st xs' →
      xs = xs' := by
  intro st xs h1
  induction h1 with
  | @mk st vals j xs hv _ ho ht _ hx ih =>
    intro xs' h2
    cases h2 with
    | @mk _ vals' j' _ hv' _ ho' ht' hT' hx' =>
      have ag : ∀ u ys ys', (u, ys) ∈ vals → (u, ys') ∈ vals' → ys = ys' := fun u ys ys' h h' => ih _ h (hT' _ h')
      have hb := both_vals ag
      cases hr : st.attemptNo with
      | none =>
        obtain rfl : vals = vals' := vals_ext ((ho hr).2.trans (ho' hr).2.symm) ag
        rw [hx, hx', (ho hr).1, (ho' hr).1]
      | some r =>
        obtain rfl : j = j' := index_unique hb (ht r hr) (ht' r hr)
        have e := fun m => hR s _ m vals vals' st r hr (live_lt (ht r hr).2.1) fun u hu => hb u (hv u hu) (hv' u hu)
        have es : ∀ v : List (Step × List A),
            c.shapeOn F s ⟨[D], ms.take j, none, v⟩ = c.shape F s 1 D := fun v => shapeOn_eq (by simp)
        rw [hx, hx']
        cases st <;> cases hr <;> simp only [Ctx.stepVals, es, Ctx.wires, Pub.msg, e]

theorem msgAt_prefix {ms ms' : List ℕ} (hp : ms <+: ms') {i : ℕ} (hi : i ≤ ms.length) : msgAt ms i = msgAt ms' i := by
  unfold msgAt
  split_ifs with h
  · rfl
  · obtain ⟨t, rfl⟩ := hp
    rw [List.getElem?_append_left (by omega)]

theorem take_prefix {ms ms' : List ℕ} (hp : ms <+: ms') {j : ℕ} (hj : j ≤ ms.length) : ms.take j = ms'.take j := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.take_append_of_le_length hj]

theorem serves_unique_prefix {ms ms' : List ℕ} (hp : ms <+: ms') {k j j' : ℕ} (h : c.Serves s η V ms k j)
    (hj : j ≤ ms.length) (h' : c.Serves s η V' ms' k j')
    (e : ∀ b < k, ∀ m, c.attemptSetSigned s η V m b = c.attemptSetSigned s η V' m b) : j = j' := by
  obtain ⟨index, rfl, hi⟩ := h
  obtain ⟨index', rfl, hi'⟩ := h'
  have mono : ∀ a ≤ k, index a ≤ index k := fun a ha => by
    rw [hi a ha, hi k le_rfl]
    exact Nat.add_le_add_left ((List.range_sublist.2 ha).countP_le) 1
  suffices ∀ a ≤ k, index a = index' a from this k (le_refl _)
  intro a
  induction a using Nat.strong_induction_on with | _ a ih => ?_
  intro ha
  rw [hi a ha, hi' a ha]
  congr 1
  refine List.countP_congr fun b hb => ?_
  have hb := List.mem_range.1 hb
  rw [← ih b hb (by omega), msgAt_prefix hp ((mono b (by omega)).trans hj), funext (e b (by omega))]

theorem index_unique_prefix {ms ms' : List ℕ} (hp : ms <+: ms')
    (hb : Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1))) {st : Step}
    {r j j' : ℕ} (h : c.InTurn s η vals ms j st r) (hj : j ≤ ms.length) (h' : c.InTurn s η vals' ms' j' st r) :
    j = j' := by
  have el : c.liveAttempt s η (valsAt vals) = c.liveAttempt s η (valsAt vals') := by
    funext a
    unfold Ctx.liveAttempt
    rw [valsOn_congr (V' := valsAt vals') fun u hu => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
      exact hb _ (h.1 k (List.mem_range.1 hk)) (h'.1 k (List.mem_range.1 hk))]
  have ew : c.attemptSetNumber s η (valsAt vals) = c.attemptSetNumber s η (valsAt vals') := by
    funext a
    unfold Ctx.attemptSetNumber
    rw [el]
  obtain ⟨-, -, sv, se, -⟩ := h
  obtain ⟨-, -, sv', se', -⟩ := h'
  rw [← ew] at sv' se'
  refine serves_unique_prefix hp sv hj sv' fun b hlt m => ?_
  obtain ⟨t, u⟩ := se b hlt
  obtain ⟨t', u'⟩ := se' b hlt
  rw [← el, ← ew] at t' u'
  have ea : ∀ a, c.liveAttempt s η (valsAt vals) a = true → c.attemptSetNumber s η (valsAt vals) a = b → _ :=
    fun a hl hw => accepted_both hb (t a hl hw) (t' a hl hw)
  have ef : ∀ a, c.liveAttempt s η (valsAt vals) a = true → c.attemptSetNumber s η (valsAt vals) a = b →
      (c.firstAccepted s η (valsAt vals) a = true ↔ c.firstAccepted s η (valsAt vals') a = true) := fun a hl hw => by
    rw [first_iff, first_iff, ← el, ← ew, ← ea a hl hw]
    exact and_congr_right fun _ => forall₂_congr fun a' _ => forall₂_congr fun hl' hw' => by
      rw [ea a' hl' (hw'.trans hw)]
  rw [Bool.eq_iff_iff, signed_iff, signed_iff, ← el, ← ew]
  refine exists_congr fun a => and_congr_right fun hl => and_congr_right fun hw => ?_
  rw [← ef a hl hw]
  refine and_congr_right fun hf => ?_
  have ha := (first_iff.1 hf).1
  have hv : c.voidAttempt s η (valsAt vals) a = false := by
    simp only [Ctx.acceptedAttempt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact ha.1
  have hv' : c.voidAttempt s η (valsAt vals') a = false := by
    rw [ea a hl hw] at ha
    simp only [Ctx.acceptedAttempt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact ha.1
  rw [attemptResult_congr (V' := valsAt vals') fun w hw' => ?_]
  rcases List.mem_cons.1 hw' with rfl | hw'
  · refine hb _ ?_ ?_
    · rcases u with u | ⟨a', l1, l2, l3, l4⟩
      · exact absurd (u a hl hw) (by simp [ha])
      · exact first_unique l1 hl (l2.trans hw.symm) l3 hf ▸ l4
    · rcases u' with u' | ⟨a', l1, l2, l3, l4⟩
      · exact absurd (u' a hl hw) (by simp [← ea a hl hw, ha])
      · exact first_unique l1 hl (l2.trans hw.symm) ((ef a' l1 l2).2 l3) hf ▸ l4
  · exact hb w ((t a hl hw).2 hv w hw') ((t' a hl hw).2 hv' w hw')

theorem trueInTurn_unique_prefix {F : Faults} {D : Stmts P A} {ms' : List ℕ} (hR : c.ReadsNamed) (hp : ms <+: ms') :
    ∀ {st : Step} {xs : List A}, c.TrueInTurn F s D ms st xs → ∀ {xs' : List A}, c.TrueInTurn F s D ms' st xs' →
      xs = xs' := by
  intro st xs h1
  induction h1 with
  | @mk st vals j xs hv hj ho ht _ hx ih =>
    intro xs' h2
    cases h2 with
    | @mk _ vals' j' _ hv' _ ho' ht' hT' hx' =>
      have ag : ∀ u ys ys', (u, ys) ∈ vals → (u, ys') ∈ vals' → ys = ys' := fun u ys ys' h h' => ih _ h (hT' _ h')
      have hb := both_vals ag
      cases hr : st.attemptNo with
      | none =>
        obtain rfl : vals = vals' := vals_ext ((ho hr).2.trans (ho' hr).2.symm) ag
        rw [hx, hx', (ho hr).1, (ho' hr).1, List.take_zero, List.take_zero]
      | some r =>
        obtain rfl : j = j' := index_unique_prefix hp hb (ht r hr) hj (ht' r hr)
        have e := fun m => hR s _ m vals vals' st r hr (live_lt (ht r hr).2.1) fun u hu => hb u (hv u hu) (hv' u hu)
        have es : ∀ v : List (Step × List A),
            c.shapeOn F s ⟨[D], ms'.take j, none, v⟩ = c.shape F s 1 D := fun v => shapeOn_eq (by simp)
        rw [hx, hx', take_prefix hp hj]
        cases st <;> cases hr <;> simp only [Ctx.stepVals, es, Ctx.wires, Pub.msg, e]

end Circuit

end Opening

namespace Ctx

open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

theorem noLuck_oneSignedAttempt (R : Rows c) : c.AlwaysNoLuck (c.OneSignedAttempt Faults.none) := by
  intro hG σ hR hN s r r' run run' pub pub' sg sg' h1 h2 hlen hs hs'
  have I := inv_reach R hG σ hR hN
  have hD := R.oneDecision hG σ hR
  have v := used_attempt I rfl h1
  have v' := used_attempt I rfl h2
  rcases lt_trichotomy r r' with hlt | rfl | hlt
  · obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 hs
    have e : c.attemptResult s (c.shapeOn Faults.none s pub) m _ r = some sg := e
    rw [earlier_unsigned hG hD v v' hlt hlen hm] at e
    cases e
  · obtain rfl := presc_unique hG hD v v'
    exact ⟨rfl, Option.some.inj (hs.symm.trans hs')⟩
  · obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 hs'
    have e : c.attemptResult s (c.shapeOn Faults.none s pub') m _ r' = some sg' := e
    rw [earlier_unsigned hG hD v' v hlt hlen.symm hm] at e
    cases e

theorem noLuck_attemptsInTurn (R : Rows c) : c.AlwaysNoLuck (c.AttemptsInTurn Faults.none) := by
  intro hG σ hR hN
  have I := inv_reach R hG σ hR hN
  refine ⟨fun s st run pub r h hr => ?_, fun y hy fr st e hv hst => ?_⟩
  · have v := used_attempt I hr h
    obtain ⟨n1, n2⟩ := presc_needs v
    have ha : pub.acks = none := acks_none v.2.1 (by rw [needs_msg_iff.2 ⟨r, hr⟩]; simp)
    exact ⟨deals_one v.1, fun u hu => n1 ▸ reads_needs hu, fun y hy => trueInTurn_of (ha ▸ v.2.2.2.1 y hy),
      inTurn_of_needs hr n1 n2⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hst
    have notMul : ∀ {pub}, c.modeOn Faults.none fr.sid pub st ≠ .mul := fun k => by
      obtain ⟨a, rfl⟩ := pre_of_mul k
      cases hr
    have start : ∀ {pub}, Sent.firstRun fr.pay = some st → c.Prescribed Faults.none σ fr.sid st pub →
        c.FrameOn Faults.none fr pub → ∃ x ∈ σ.procs, x.party = y.p ∧ ∃ pub, .used fr.sid st 1 pub ∈ x.mem ∧
          c.FrameOn Faults.none fr pub := fun e1 v k => by
      obtain ⟨x, pub', hx, hp, hu⟩ := (Sent.inv_reach hR).net y hy fr st e e1
      exact ⟨x, List.mem_of_getElem? hx, hp, pub', hu, presc_unique hG (R.oneDecision hG σ hR) v
        (used_attempt I hr ⟨x, List.mem_of_getElem? hx, hu⟩) ▸ k⟩
    have hp := (I.net y hy fr e).2.1
    cases hpay : fr.pay <;> rw [hpay] at hv hp <;> cases hv
    case toKing.refl =>
      obtain ⟨pub, v, -, k⟩ := hp
      exact start (by rw [hpay]; rfl) v (by simp only [Ctx.FrameOn, hpay, k])
    case shown.refl =>
      obtain ⟨pub, v, -, k⟩ := hp
      exact start (by rw [hpay]; rfl) v (by simp only [Ctx.FrameOn, hpay, k])
    case fromKing.refl =>
      obtain ⟨pub, v, ⟨rfl, -⟩ | ⟨-, m⟩, k⟩ := hp
      · exact start (by rw [hpay]; rfl) v (by simp only [Ctx.FrameOn, hpay, k])
      · exact absurd m notMul
    case part.refl => exact hp.elim fun _ k => absurd k.1.2 notMul
    case sums.refl => exact hp.elim fun _ k => k.elim fun _ k => absurd k.1.2 notMul
    case check.refl => exact hp.elim fun _ k => k.elim fun _ k => absurd k.1.2 notMul
    case mulVec.refl => exact hp.elim fun _ k => absurd k.1.1.2 notMul
    case proof.refl => exact hp.elim fun _ k => k.elim fun _ k => absurd k.1.1.2 notMul
    case ends.refl =>
      obtain ⟨pub, pf, ⟨-, k, -⟩ | ⟨-, k⟩, -⟩ := hp
      · exact absurd k.2 notMul
      · exact absurd k.1.2 notMul

end Ctx

end Gyre.Async
