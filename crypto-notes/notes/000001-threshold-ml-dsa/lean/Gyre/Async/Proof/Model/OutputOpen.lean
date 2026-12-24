import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.OutputList
import Gyre.Async.Statement.Model.Claims

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {F : Faults} {σ : State P A} {s : Sid P A}

theorem attemptNo_none {st : Step} (h : st.needs ≠ some .msg) : st.attemptNo = none := by
  cases st <;> simp_all [Step.needs, Step.attemptNo]

theorem needsOn_spec {D : Stmts P A} {ms : List ℕ} {vals : List (Step × List A)} {st : Step} {j : ℕ}
    {L : List Step} (hst : st.needs ≠ some .msg) (h : c.needsOn F s D ms vals st = some (j, L)) :
    j = 0 ∧ L = c.circ.reads s (c.shape F s 1 D) st := by
  simp only [Ctx.needsOn, Ctx.needs, Ctx.needList, Ctx.servedBy, attemptNo_none hst, Option.map_some,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem steps_none {η : Shape} {r : Step} (hr : r ∈ c.steps s η) (h : r.needs = none) : ∃ k, r = .pre k := by
  cases r <;> simp only [Step.needs, reduceCtorEq] at h
  · exact ⟨_, rfl⟩
  · exfalso
    unfold Ctx.steps at hr
    split at hr
    · simp at hr
    · split_ifs at hr <;> simp at hr
    · simp at hr

theorem reads_none (hG : c.Good) {η : Shape} {st r : Step} (hst : st.needs = none)
    (hr : r ∈ c.circ.reads s η st) : ∃ k, r = .pre k := by
  obtain ⟨h1, -, h3⟩ := hG.reads_lower s η st r hr
  exact steps_none h1 (h3.elim id fun e => e.trans hst)

theorem reads_needs (hG : c.Good) {η : Shape} {st r : Step} (hst : st.needs ≠ some .msg)
    (hr : r ∈ c.circ.reads s η st) : r.needs ≠ some .msg ∧ (r.needs = some .fix → st.needs = some .fix) := by
  rcases (hG.reads_lower s η st r hr).2.2 with h | h <;> rw [h]
  · simp
  · exact ⟨hst, id⟩

theorem trueOpen_det (hG : c.Good) {D : Stmts P A} {ms ms' : List ℕ} {acks acks' : Option (Acks A)} :
    ∀ {st xs}, c.TrueOpen F s D ms acks st xs → st.needs ≠ some .msg → (st.needs = some .fix → acks = acks') →
      ∀ {xs'}, c.TrueOpen F s D ms' acks' st xs' → xs = xs' := by
  intro st xs h
  induction h with
  | @mk st vals j xs hn hj hsub hxs ih =>
    intro hst ha xs' h'
    cases h' with
    | @mk _ vals' j' _ hn' hj' hsub' hxs' =>
      obtain ⟨rfl, hm⟩ := needsOn_spec hst hn
      obtain ⟨rfl, hm'⟩ := needsOn_spec hst hn'
      have e : vals = vals' := list_eq_of_fst (hm.trans hm'.symm) fun y hy y' hy' e => by
        have k := hsub' y' hy'
        rw [← e] at k
        obtain ⟨k1, k2⟩ := reads_needs hG hst (hm ▸ List.mem_map.2 ⟨y, hy, rfl⟩)
        exact ih y hy k1 (fun e => ha (k2 e)) k
      have e2 : Ctx.pubAt D ms acks vals st 0 = Ctx.pubAt D ms' acks' vals' st 0 := by
        unfold Ctx.pubAt
        split_ifs with hf
        · rw [e, ha hf, List.take_zero, List.take_zero]
        · rw [e, List.take_zero, List.take_zero]
      rw [hxs, hxs', e2]

variable (c F s) in
def trueWires (D : Stmts P A) : Wire → A :=
  c.wire F s (c.shapes F s [D]) (Ctx.countedAll F s [D]) (c.truePt s 0)

theorem preOn_of_trueOpen (hG : c.Good) {D : Stmts P A} {ms : List ℕ} {acks : Option (Acks A)} :
    ∀ {st xs}, c.TrueOpen F s D ms acks st xs → (∃ k, st = .pre k) →
      c.PreOn s (c.shape F s 1 D) (trueWires c F s D) st xs := by
  intro st xs h
  induction h with
  | @mk st vals j xs hn hj hsub hxs ih =>
    rintro ⟨k, rfl⟩
    obtain ⟨-, hm⟩ := needsOn_spec (by simp [Step.needs]) hn
    exact Ctx.PreOn.pre hm
      (fun y hy => ih y hy (reads_none hG (st := .pre k) rfl (hm ▸ List.mem_map.2 ⟨y, hy, rfl⟩))) hxs

theorem trueOpen_rho {D : Stmts P A} {ms : List ℕ} {acks : Option (Acks A)} {xs : List A}
    (h : c.TrueOpen F s D ms acks .rho xs) : xs = padded s.f (c.omegaOn fun k => trueWires c F s D (.key k)) := by
  cases h with
  | mk _ _ _ hxs => exact hxs

variable {st st' : Step} {pub pub' : Pub P A}

theorem presc_deals (h : c.Prescribed F σ s st pub) : pub.deals = [pub.deal] := by
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 h.1
  simp [Pub.deal, hD]

theorem presc_held (h : c.Prescribed F σ s st pub) : σ.Had (.held (.deal s 1 pub.deal)) :=
  h.2.1.1 0 pub.deal (by rw [presc_deals h]; rfl)

theorem presc_shape (h : c.Prescribed F σ s st pub) : c.shapeOn F s pub = c.shape F s 1 pub.deal := by
  unfold Ctx.shapeOn
  rw [presc_deals h]
  rfl

theorem presc_wires (h : c.Prescribed F σ s st pub) : c.wires F s pub (c.truePt s 0) = trueWires c F s pub.deal := by
  unfold Ctx.wires
  rw [presc_deals h]
  rfl

theorem presc_reads (h : c.Prescribed F σ s st pub) (hst : st.needs ≠ some .msg) :
    pub.vals.map (·.1) = c.circ.reads s (c.shape F s 1 pub.deal) st :=
  (needsOn_spec hst h.2.2.1).2

theorem presc_fix (h : c.Prescribed F σ s st pub) (hst : st.needs = some .fix) :
    ∃ acks, pub.acks = some acks ∧ σ.Had (.held (.fix s acks)) := by
  simpa only [hst, if_true] using h.2.1.2.2

theorem presc_deal (hD : σ.OneDecision) (h : c.Prescribed F σ s st pub) (h' : c.Prescribed F σ s st' pub') :
    pub.deal = pub'.deal :=
  (Entry.deal.inj (hD _ _ (presc_held h) (presc_held h') rfl)).2.2

theorem presc_vals (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed F σ s st pub)
    (h' : c.Prescribed F σ s .give pub') (hst : st = .give ∨ st = .coms) : pub.vals = pub'.vals := by
  have e := presc_deal hD h h'
  have hm' := presc_reads h' (by simp [Step.needs])
  have hm : pub.vals.map (·.1) = pub'.vals.map (·.1) := by
    rcases hst with rfl | rfl
    · rw [presc_reads h (by simp [Step.needs]), hm', e]
    · rw [presc_reads h (by simp [Step.needs]), hG.coms_reads, hm', e]
  refine list_eq_of_fst hm fun y hy y' hy' e1 => ?_
  obtain ⟨k, hk⟩ := reads_none hG (st := .give) rfl (hm' ▸ List.mem_map.2 ⟨y', hy', rfl⟩)
  have k1 := h.2.2.2.1 y hy
  have k2 := h'.2.2.2.1 y' hy'
  rw [← e, ← e1] at k2
  rw [← e1] at hk
  exact trueOpen_det hG k1 (by simp [hk, Step.needs]) (by simp [hk, Step.needs]) k2

theorem giveVals_same (hG : c.Good) (hD : σ.OneDecision) (h : c.Prescribed F σ s .give pub)
    (h' : c.Prescribed F σ s .give pub') (j : ℕ) (pt : ℕ → Header P A → Val → A) :
    c.giveVals F s pub j pt = c.giveVals F s pub' j pt := by
  simp only [Ctx.giveVals, Ctx.shapeOn, Ctx.wires]
  rw [presc_deals h, presc_deals h', presc_deal hD h h', presc_vals hG hD h h' (Or.inl rfl)]

end Output

end Gyre.Async
