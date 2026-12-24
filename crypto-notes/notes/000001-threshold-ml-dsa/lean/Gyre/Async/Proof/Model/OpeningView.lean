import Gyre.Async.Proof.Model.OpeningLook
import Gyre.Async.Proof.Model.OpeningVals
import Gyre.Async.Statement.Model.Claims

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

theorem attempt_kind {s : Sid P A} {pub : Pub P A} {st : Step} {r : ℕ} (hr : st.attemptNo = some r)
    (h : c.hasStep Faults.none s pub st = true) :
    s.hd.kind = .sign ∧ r < c.circ.nattempts s (c.shapeOn Faults.none s pub) := by
  rw [Ctx.hasStep_none] at h
  unfold Ctx.steps at h
  simp only [decide_eq_true_eq] at h
  rcases h with h | h
  · cases st <;> cases hr <;> split at h <;> (try split_ifs at h) <;> simp_all
  · rw [h.1] at hr
    cases hr

theorem msgAt_compat {ms ms' : List ℕ} (hc : Compat ms ms') (i m m' : ℕ) (h : msgAt ms i = some m)
    (h' : msgAt ms' i = some m') : m = m' := by
  unfold msgAt at h h'
  split_ifs at h h'
  exact hc _ _ _ h h'

theorem vals_ext {vals vals' : List (Step × List A)} (hk : vals.map (·.1) = vals'.map (·.1))
    (h : ∀ u xs xs', (u, xs) ∈ vals → (u, xs') ∈ vals' → xs = xs') : vals = vals' := by
  apply List.ext_getElem (by simpa using congrArg List.length hk)
  intro i k1 k2
  have e1 : vals[i].1 = vals'[i].1 := by
    have := congrArg (fun l => l[i]?) hk
    simpa [List.getElem?_eq_getElem k1, List.getElem?_eq_getElem k2] using this
  exact Prod.ext e1 (h vals[i].1 _ _ (List.getElem_mem k1) (by rw [e1]; exact List.getElem_mem k2))

theorem both_vals {vals vals' : List (Step × List A)}
    (h : ∀ u xs xs', (u, xs) ∈ vals → (u, xs') ∈ vals' → xs = xs') :
    Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1)) :=
  fun u hu hu' => h u _ _ (valsAt_mem hu) (valsAt_mem hu')

section True

variable {s : Sid P A} {D : Stmts P A} {ms ms' : List ℕ} {js js' : Option (Acks A)}

theorem fix_up (hG : c.Good) {η : Shape} {V : Step → List A} {st u : Step}
    (h : u ∈ c.needList Faults.none s η V st) (hu : u.needs = some .fix) : st.needs = some .fix := by
  rcases needs_needs hG h with k | k
  · rw [k] at hu
    cases hu
  · exact k.symm.trans hu

theorem pubAt_congr {vals : List (Step × List A)} {st : Step} {j : ℕ} (hc : Compat ms ms') (h : j ≤ ms.length)
    (h' : j ≤ ms'.length) (hj : st.needs = some .fix → js = js') :
    Ctx.pubAt D ms js vals st j = Ctx.pubAt D ms' js' vals st j := by
  unfold Ctx.pubAt
  rw [take_eq_of_compat hc h h']
  split_ifs with e
  · rw [hj e]
  · rfl

theorem trueOpen_unique (hG : c.Good) (hc : Compat ms ms') : ∀ {st : Step} {xs : List A},
    c.TrueOpen Faults.none s D ms js st xs → ∀ {xs' : List A}, c.TrueOpen Faults.none s D ms' js' st xs' →
    (st.needs = some .fix → js = js') → xs = xs' := by
  intro st xs h1
  induction h1 with
  | @mk st vals j xs hv hj hT hx ih =>
    intro xs' h2 hf
    cases h2 with
    | @mk _ vals' j' _ hv' hj' hT' hx' =>
      obtain ⟨k1, k2⟩ := needsOn_spec.1 hv
      obtain ⟨k1', k2'⟩ := needsOn_spec.1 hv'
      have ag : ∀ u ys ys', (u, ys) ∈ vals → (u, ys') ∈ vals' → ys = ys' := fun u ys ys' h h' =>
        ih _ h (hT' _ h') fun e => hf (fix_up hG (k1 ▸ key_mem h) e)
      have hb := both_vals ag
      rw [k1, k1'] at hb
      obtain rfl : j = j' := servedBy_agree (msgAt_compat hc) hb k2 k2'
      obtain rfl : vals = vals' := vals_ext (k1.trans ((needList_congr hb).1.trans k1'.symm)) ag
      rw [hx, hx', pubAt_congr hc hj hj' hf]

theorem trueOpen_prefix (hG : c.Good) (hp : ms <+: ms') : ∀ {st : Step} {xs : List A},
    c.TrueOpen Faults.none s D ms js st xs → (st.needs = some .fix → js = js') →
      c.TrueOpen Faults.none s D ms' js' st xs := by
  intro st xs h
  induction h with
  | @mk st vals j xs hv hj hT hx ih =>
    intro hf
    obtain ⟨k1, k2⟩ := needsOn_spec.1 hv
    refine .mk (j := j) (needsOn_spec.2 ⟨k1, servedBy_ext k2 (fun i h1 h2 => ?_) fun _ _ _ => rfl⟩)
      (hj.trans hp.length_le) (fun y hy => ih y hy fun e => hf (fix_up hG (k1 ▸ key_mem hy) e)) ?_
    · unfold msgAt
      rw [get_of_prefix hp (by omega)]
    · rw [hx, pubAt_congr (compat_of_prefix hp) hj (hj.trans hp.length_le) hf]

end True

variable {σ : State P A}

theorem deals_compat (hD : σ.OneDecision) {s : Sid P A} {st st' : Step} {pub pub' : Pub P A}
    (h : σ.PubHeld s st pub) (h' : σ.PubHeld s st' pub') {b : ℕ} {D D' : Stmts P A} (e : pub.deals[b]? = some D)
    (e' : pub'.deals[b]? = some D') : D = D' :=
  (Entry.deal.inj (hD _ _ (h.1 b D e) (h'.1 b D' e') rfl)).2.2

theorem deal_get {pub : Pub P A} (h : pub.deals ≠ []) : pub.deals[0]? = some pub.deal := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  cases ds with
  | nil => exact absurd rfl h
  | cons D ds => rfl

theorem msgs_held {s : Sid P A} {st : Step} {pub : Pub P A} (h : σ.PubHeld s st pub) {i m : ℕ}
    (hm : pub.msgs[i]? = some m) : σ.Had (.held (.msg s (i + 1) m)) := by
  obtain ⟨_, h2, _⟩ := h
  split_ifs at h2
  · exact h2.2 i m hm
  · simp [h2] at hm

theorem msgs_compat (hD : σ.OneDecision) {s : Sid P A} {st st' : Step} {pub pub' : Pub P A}
    (h : σ.PubHeld s st pub) (h' : σ.PubHeld s st' pub') : Compat pub.msgs pub'.msgs :=
  fun _ _ _ hm hm' => (Entry.msg.inj (hD _ _ (msgs_held h hm) (msgs_held h' hm') rfl)).2.2

theorem msgs_nil {s : Sid P A} {st : Step} {pub : Pub P A} (h : σ.PubHeld s st pub) (hm : st.attemptNo = none) :
    pub.msgs = [] := by
  obtain ⟨_, h2, _⟩ := h
  rwa [if_neg fun e => by obtain ⟨r, hr⟩ := needs_msg_iff.1 e; rw [hm] at hr; cases hr] at h2

theorem acks_eq (hD : σ.OneDecision) {s : Sid P A} {st st' : Step} {pub pub' : Pub P A}
    (h : σ.PubHeld s st pub) (h' : σ.PubHeld s st' pub') (hm : st.needs = some .fix)
    (hm' : st'.needs = some .fix) : pub.acks = pub'.acks := by
  obtain ⟨_, _, h3⟩ := h
  obtain ⟨_, _, h3'⟩ := h'
  rw [if_pos hm] at h3
  rw [if_pos hm'] at h3'
  obtain ⟨acks, e, k⟩ := h3
  obtain ⟨acks', e', k'⟩ := h3'
  rw [e, e', (Entry.fix.inj (hD _ _ k k' rfl)).2]

theorem acks_none {s : Sid P A} {st : Step} {pub : Pub P A} (h : σ.PubHeld s st pub)
    (hm : ¬ st.needs = some .fix) : pub.acks = none := by
  obtain ⟨_, _, h3⟩ := h
  rwa [if_neg hm] at h3

theorem acks_held {s : Sid P A} {st : Step} {pub : Pub P A} {acks : Acks A} (h : σ.PubHeld s st pub)
    (hm : pub.acks = some acks) : σ.Had (.held (.fix s acks)) := by
  obtain ⟨_, _, h3⟩ := h
  split_ifs at h3
  · obtain ⟨acks', e, k⟩ := h3
    rw [hm] at e
    cases e
    exact k
  · rw [hm] at h3
    cases h3

variable {s : Sid P A} {st st' : Step} {pub pub' : Pub P A}

theorem presc_ne (h : c.Prescribed Faults.none σ s st pub) : pub.deals ≠ [] := fun e => by
  have := h.1
  simp [e] at this

theorem deal_eq (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st' pub') : pub.deal = pub'.deal :=
  deals_compat hD h.2.1 h'.2.1 (deal_get (presc_ne h)) (deal_get (presc_ne h'))

theorem deals_one (h : pub.deals.length = 1) : pub.deals = [pub.deal] := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  match ds, h with
  | [D], _ => rfl

theorem pubAt_self (h : c.Prescribed Faults.none σ s st pub) :
    Ctx.pubAt pub.deal pub.msgs pub.acks pub.vals st pub.msgs.length = pub := by
  have ea : (if st.needs = some .fix then pub.acks else none) = pub.acks := by
    split_ifs with hf
    · rfl
    · exact (acks_none h.2.1 hf).symm
  unfold Ctx.pubAt
  rw [List.take_length, ea, ← deals_one h.1]

theorem trueOpen_of_presc (h : c.Prescribed Faults.none σ s st pub) :
    c.TrueOpen Faults.none s pub.deal pub.msgs pub.acks st
      (padded s.f (c.stepVals Faults.none s pub st (c.truePt s 0))) :=
  .mk h.2.2.1 (le_refl _) h.2.2.2.1 (by rw [pubAt_self h])

theorem presc_needs (h : c.Prescribed Faults.none σ s st pub) :
    pub.vals.map (·.1) = c.needList Faults.none s (c.shape Faults.none s 1 pub.deal) (valsAt pub.vals) st ∧
      c.servedBy Faults.none s (c.shape Faults.none s 1 pub.deal) (msgAt pub.msgs) (valsAt pub.vals) st =
        some pub.msgs.length :=
  needsOn_spec.1 h.2.2.1

theorem true_eq (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st' pub') {u : Step} {xs xs' : List A}
    (t : c.TrueOpen Faults.none s pub.deal pub.msgs pub.acks u xs)
    (t' : c.TrueOpen Faults.none s pub'.deal pub'.msgs pub'.acks u xs')
    (hf : u.needs = some .fix → st.needs = some .fix ∧ st'.needs = some .fix) : xs = xs' := by
  rw [deal_eq hD h h'] at t
  exact trueOpen_unique hG (msgs_compat hD h.2.1 h'.2.1) t t' fun e => acks_eq hD h.2.1 h'.2.1 (hf e).1 (hf e).2

theorem presc_vals (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st' pub') (u : Step) (xs xs' : List A) (hr : (u, xs) ∈ pub.vals)
    (hr' : (u, xs') ∈ pub'.vals) : xs = xs' :=
  true_eq hG hD h h' (h.2.2.2.1 _ hr) (h'.2.2.2.1 _ hr') fun e =>
    ⟨fix_up hG ((presc_needs h).1 ▸ key_mem hr) e, fix_up hG ((presc_needs h').1 ▸ key_mem hr') e⟩

theorem presc_both (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st' pub') : Both (valsAt pub.vals) (valsAt pub'.vals)
      (c.needList Faults.none s (c.shape Faults.none s 1 pub.deal) (valsAt pub.vals) st)
      (c.needList Faults.none s (c.shape Faults.none s 1 pub.deal) (valsAt pub'.vals) st') := by
  have hb := both_vals (presc_vals hG hD h h')
  rwa [(presc_needs h).1, (presc_needs h').1, ← deal_eq hD h h'] at hb

theorem msgs_eq (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st' pub') {r : ℕ} (hr : st.attemptNo = some r) (hr' : st'.attemptNo = some r) :
    pub.msgs = pub'.msgs := by
  have hb := presc_both hG hD h h'
  have k' := (presc_needs h').2
  rw [← deal_eq hD h h', servedBy_attempt hr', ← live_eq hr hr' hb] at k'
  exact eq_of_compat (msgs_compat hD h.2.1 h'.2.1) (serves_agree (msgAt_compat (msgs_compat hD h.2.1 h'.2.1))
    (signs_eq hr hr' hb (le_refl _)).2 ((servedBy_attempt hr).1 (presc_needs h).2).2 k'.2)

theorem presc_unique (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed Faults.none σ s st pub)
    (h' : c.Prescribed Faults.none σ s st pub') : pub = pub' := by
  have ed := deal_eq hD h h'
  have em : pub.msgs = pub'.msgs := by
    cases hr : st.attemptNo with
    | none => rw [msgs_nil h.2.1 hr, msgs_nil h'.2.1 hr]
    | some r => exact msgs_eq hG hD h h' hr hr
  have ea : pub.acks = pub'.acks := by
    by_cases hm : st.needs = some .fix
    · exact acks_eq hD h.2.1 h'.2.1 hm hm
    · rw [acks_none h.2.1 hm, acks_none h'.2.1 hm]
  have ev : pub.vals = pub'.vals := vals_ext
    (by rw [(presc_needs h).1, (presc_needs h').1, ← ed]; exact (needList_congr (presc_both hG hD h h')).1)
    (presc_vals hG hD h h')
  have es : pub.deals = pub'.deals := by rw [deals_one h.1, deals_one h'.1, ed]
  cases pub
  cases pub'
  simp only [Pub.mk.injEq]
  exact ⟨es, em, ea, ev⟩

theorem readsM_length {ds : List (Stmts P A)} (h : c.readsM s (c.shapes Faults.none s ds) = true) :
    ds.length = if c.circ.rows s (c.shapes Faults.none s (ds.take 2)) = 0 then 2 else 3 := by
  rw [shapes_take]
  simpa [Ctx.readsM, Ctx.shapes] using h

theorem prescM_unique (hG : c.Good) (hD : σ.OneDecision) (h : c.PrescribedM Faults.none σ s st pub)
    (h' : c.PrescribedM Faults.none σ s st pub') : pub = pub' := by
  have e := presc_unique hG hD h.1.1 h'.1.1
  have l := readsM_length h.2.2
  have l' := readsM_length h'.2.2
  have tk : ∀ k, k ≤ pub.deals.length → k ≤ pub'.deals.length → pub.deals.take k = pub'.deals.take k := by
    intro k h1 h2
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro i k1 k2
    simp only [List.length_take] at k1 k2
    simp only [List.getElem_take]
    exact deals_compat hD h.2.1 h'.2.1 (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
  rw [← tk 2 (by split_ifs at l <;> omega) (by split_ifs at l' <;> omega), ← l] at l'
  have es := tk _ (le_refl _) l'.ge
  rw [List.take_length, List.take_of_length_le l'.le] at es
  cases pub
  cases pub'
  simp only [Pub.first, Pub.mk.injEq] at e ⊢
  exact ⟨es, e.2⟩

theorem view_mul {η : Shape} (h : σ.PubHeld s st pub) (hm : c.mode s η st = .mul) :
    pub = ⟨pub.deals, [], none, pub.vals⟩ := by
  obtain ⟨k, rfl⟩ := pre_of_mul hm
  rw [← msgs_nil h rfl, ← acks_none h fun e => by cases e]

theorem mulTrue_of_presc (h : c.PrescribedK Faults.none σ s st pub) :
    c.MulTrue s pub.deal st pub.vals ∧ pub = ⟨[pub.deal], [], none, pub.vals⟩ := by
  have e := view_mul h.1.2.1 h.2
  have em : pub.msgs = [] := congrArg Pub.msgs e
  have ea : pub.acks = none := congrArg Pub.acks e
  refine ⟨⟨?_, fun y hy => ?_, by rw [← shapeOn_eq (presc_ne h.1)]; exact h.2⟩, by rw [← deals_one h.1.1]; exact e⟩
  · simpa only [em, List.length_nil] using h.1.2.2.1
  · simpa only [em, ea] using h.1.2.2.2.1 y hy

end Opening

end Gyre.Async
