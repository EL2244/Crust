import Refine.Yedoma.Proof.Script.ModelNext
/-! The round on each stage. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.ExactSeeds (Reply Step tail Shut Decided BandPasses doubt sure PerSlot RunReq unmarked)
open Common (Vec Fq q)
variable {t : List ℕ} {v : List Reply} [X : Engine] {y : Replies} {s s1 s' : Script} {b : Bool}

attribute [local irreducible] List.ofFn tally hintShifts doubtList ExactSeeds.sure vector
def fresh (s : Script) : Script := { s with done := s.done + 1, wants := [], spend := [], spendGate := false }
def Base (k : Core) : Prop := k.p.Valid ∧ k.limits.hints.val = 55 ∧ 0 < k.gates ∧ ∀ a < k.minds.length, Residues 16 1536 k.minds[a]!.w1
omit X in
theorem base_of {k : Core} {due} (h : k.Seen t due v) (ne : k.stage ≠ .top) : Base k := ⟨h.valid, h.hints, h.gates, h.small ne⟩
omit X in
theorem seen_of {k k' : Core} {due' v'} (h : Base k) (l : Like k k') (a : k'.At t due' v') : k'.Seen t due' v' := by
  have small : ∀ a < k'.minds.length, Residues 16 1536 k'.minds[a]!.w1 := fun a ha => (l.mind a).1 ▸ h.2.2.2 a (l.len ▸ ha)
  refine ⟨l.p ▸ h.1, l.limits ▸ h.2.1, l.gates ▸ h.2.2.1, fun x hx => ?_, fun _ => small, a⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa [hi] using (small i hi).1
omit X in
theorem Like.rfl' {k : Core} : Like k k := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The model stops at this view. -/
def Stops (t : List ℕ) (s s' : Script) (v : List Reply) : Prop := ∀ r : RunReq s.p.model.N, r.attempts.length = s.tries.length →
  r.gates.length = s.gates → ExactSeeds.step s.p.model r (s'.shiftsOf t) v = .stop
theorem stops_of {l g x z c} (hT : Tails t s.core v l g []) (hs : l = [] ∨ s.gates ≤ g)
    (e : Like { (fresh s).core with v := x, shifts := z, count := c } s'.core) : Stops t s s' v := fun r h1 h2 => by
  rw [es_eq, e.es]; exact hT.stop hs (by simpa [Script.core] using h1) h2
/-- The run goes on at the view v with no part spent. -/
def Moves (t : List ℕ) (s' : Script) (v : List Reply) : Prop := s'.core.Seen t s'.Due (v ++ s'.lead) ∧ s'.spend = []
theorem moves_of {k} (h : Base k) (z : k.spend = []) (g : Goes t k s1.core v) (e : s'.core = s1.core) :
    Moves t s' v := ⟨by rw [lead_eq, e]; exact seen_of h g.1 (g.2 _).1, ((congrArg Core.spend e).trans g.1.spend).trans z⟩
theorem late_of {due} (h : s.core.Seen t due v) (st : s.stage.rank = 7 ∧ (∀ k, s.stage ≠ .fetch k) ∧ (∀ k, s.stage ≠ .shift k) ∧ ∀ k, s.stage ≠ .mark k) :
    s.core.Late t due v := by
  have := h.stage
  unfold Core.At at this
  rw [show s.core.stage = s.stage from rfl] at this
  rcases e : s.stage with _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Stage.rank]

theorem round_low (h : s.core.Seen t s.Due v) (hy : Reduced y) (st : s.stage = .low) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : (b = true → Moves t s' (v ++ s.heard y s')) ∧ (b = false → Stops t s s' (v ++ s.heard y s')) := by
  simp only [step, run_bind, run_get] at run
  obtain ⟨_, _, e0, run⟩ := run
  cases e0
  simp only [show (fresh s).stage = .low from st, run_bind, run_get] at run
  obtain ⟨_, s2, h1, _, _, e0, h2⟩ := run
  cases e0
  obtain ⟨x, hx, len, hc, e2⟩ := tallies_core h1
  have hv : Residues q 1536 x := ⟨len, opened_under hx hy⟩
  obtain ⟨more, loc, hT, ha, b0, b1, ph⟩ := late_iff.1 (late_of h (by simp [st, Stage.rank]))
  simp only [Core.Phase, Core.lead, show s.core.stage = .low from st] at ph
  subst ph
  have base := base_of h (by simp [Script.core, st])
  have hg : s.core.begun - 1 < s.core.gates := by omega
  have hw := base.2.2.2 _ (current_lt ha)
  have hT' := hT.append [.low (vector q 6 x)]
  have cnt : s2.count = tally x (.ofFn (s.core.es t s.current)) s.core.minds[s.current]!.w1 s.p.range 55 := by rw [e2, ← h.hints]; rfl
  have heard : ∀ u : Script, u.core.v = s2.core.v → s.heard y u = [.low (vector q 6 x)] := fun u e => by
    simp only [Script.heard, st]; rw [show u.v = _ from e, e2]; rfl
  have base2 : Base s2.core := by rw [e2]; exact base
  by_cases c : s2.count = .closed
  · have shut : Shut s.p.model.setting.B (s.core.tops s.current) (s.core.es t s.current) (ExactSeeds.lift (vector q 6 x)) := by
      have := tally_cases h.valid hv hw (s.core.es t s.current)
      by_contra n
      simp only at this
      have := (c.symm.trans cnt).trans (this.trans (if_neg n))
      split_ifs at this
    have hT2 : Tails t s.core (v ++ [.low (vector q 6 x)]) more s.begun [] := hT'.moves fun u => by
      rw [List.append_assoc, show s.begun = s.core.begun - 1 + 1 by show s.core.begun = _; omega]
      exact tail_shut hg shut
    obtain ⟨g1, g2⟩ := passes_on (t := t) (v := v ++ [.low (vector q 6 x)]) h2 (by simp [c]) (by rw [e2]; exact ha)
      (by rw [e2]; exact hT2) (by rw [e2]; exact b1)
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [heard s' (e ▸ (g1 hb).1.v)]; exact moves_of base2 (by rw [e2]; rfl) (g1 hb) e
    · rw [heard s' (e ▸ (g2 hb).1.v)]
      obtain ⟨l, z⟩ := g2 hb
      rw [e2] at l z
      exact stops_of hT2 z (e ▸ l)
  · obtain ⟨rfl, ch, e3⟩ := goes_on h2 c
    have cd : s2.core.Counted t := by rw [e2] at cnt c ⊢; exact ⟨hv, rfl, cnt, c⟩
    have hT2 : Tails t s2.core (v ++ [.low (vector q 6 x)]) (s2.core.current :: more) (s2.core.begun - 1)
        (pre s2.core.short ++ [.low (vector q 6 s2.core.v)]) := by rw [e2]; exact hT'
    have a2 : s2.core.alive = s2.core.current :: more ∧ 0 < s2.core.begun ∧ s2.core.begun ≤ s2.core.gates := by rw [e2]; exact ⟨ha, b0, b1⟩
    refine ⟨fun _ => ?_, by simp⟩
    rw [heard s' (by rcases e3 with e3 | e3 <;> rw [e, e3])]
    refine moves_of base2 (by rw [e2]; rfl) ?_ e
    rcases e3 with e3 | e3 <;> rw [e3] <;> refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun due => ?_⟩
    · exact ⟨late_iff.2 ⟨more, _, hT2.append [], a2.1, a2.2.1, a2.2.2, List.append_nil _, cd⟩, by simp⟩
    · obtain ⟨p1, p2, p3, p4⟩ := past_second (k := { s2.core with check := some ch }) (more := more) (due := due) base2.1
        (base2.2.2.2 _ (current_lt a2.1)) cd (by have := a2.2; show s2.core.begun - 1 < s2.core.gates; omega)
      refine ⟨(p4 _).mpr ?_, p3⟩
      erw [p2]
      exact late_iff.2 ⟨more, _, List.append_assoc (pre _) [_] [_] ▸ hT2.append [.pass],
        a2.1, a2.2.1, a2.2.2, p1⟩

theorem round_band (h : s.core.Seen t s.Due v) (hy : Reduced y) (st : s.stage = .band) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : (b = true → Moves t s' (v ++ s.heard y s')) ∧ (b = false → Stops t s s' (v ++ s.heard y s')) := by
  simp only [step, run_bind, run_get] at run
  obtain ⟨_, _, e0, run⟩ := run
  cases e0
  simp only [show (fresh s).stage = .band from st, run_bind] at run
  obtain ⟨g, s2, h1, h2⟩ := run
  obtain ⟨more, loc, hT, ha, b0, b1, ph⟩ := late_iff.1 (late_of h (by simp [st, Stage.rank]))
  simp only [Core.Phase, show s.core.stage = .band from st] at ph
  obtain ⟨rfl, cd, sure, d, hc⟩ := ph
  have base := base_of h (by simp [Script.core, st])
  have hg : s.core.begun - 1 < s.core.gates := by omega
  have hw := base.2.2.2 _ (current_lt ha)
  obtain ⟨rfl, m, hm, len, hb⟩ := banded_core h1 hc
  obtain ⟨n1, ⟨_, n2⟩ | ⟨n2, n3⟩⟩ := counted_cases h.valid hw cd
  · rw [hc] at n2; cases n2
  rw [hc] at n3
  obtain ⟨rfl, rfl⟩ := Tally.band.inj n3
  have key := banded_iff h.valid cd.1 hw (s.core.es t s.current) (opened_under hm hy) n1 n2 len
  obtain ⟨M, hM, key⟩ : ∃ M, s.heard y s' = [.band M] ∧ (g ↔ BandPasses s.p.model.setting.B (s.core.tops s.current) (s.core.es t s.current)
      (ExactSeeds.lift (vector q 6 s.v)) (ExactSeeds.lift M)) := by
    refine ⟨_, ?_, hb.trans (Iff.trans ?_ key)⟩
    · simp only [Script.heard, st, show s.opened y = some m from hm, Option.getD_some, doubts, show s.count = _ from hc]; rfl
    · rw [show (fresh s).shifts = _ from cd.2.1, show (fresh s).limits.hints.val = 55 from h.hints]; rfl
  rw [hM]
  have hT' := hT.append [.band M]
  by_cases c : g
  · obtain ⟨rfl, ch, e3⟩ := goes_on h2 c
    have third := tail_third (more := more) (sh := s.core.short) hg n1 n2 (key.1 c)
    refine ⟨fun _ => moves_of (k := (fresh s).core) base rfl ?_ e, by simp⟩
    have : past 3 (fresh s).count = .release := by rw [show (fresh s).count = _ from hc]; rfl
    rw [this] at e3
    rcases e3 with e3 | e3 <;> rw [e3] <;> refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun due => ⟨?_, by simp⟩⟩
    · refine late_iff.2 ⟨more, _, hT'.append [], ha, b0, b1, ?_, ?_⟩ <;> simp only [List.append_assoc]
      exacts [third.1, third.2]
    · refine late_iff.2 ⟨more, _, hT'.append [.pass], ha, b0, b1, ?_⟩
      simp only [List.append_assoc]; exact third.2
  · have hT2 : Tails t s.core (v ++ [.band M]) more s.begun [] := hT'.moves fun u => by
      rw [show s.begun = s.core.begun - 1 + 1 by show s.core.begun = _; omega]
      simp only [List.append_assoc]
      exact tail_fails hg n1 n2 (mt key.2 c)
    obtain ⟨g1, g2⟩ := passes_on (t := t) (v := v ++ [Reply.band M]) h2 c ha hT2 b1
    exact ⟨fun hb => moves_of (k := (fresh s).core) base rfl (g1 hb) e, fun hb => stops_of hT2 (g2 hb).2 (e ▸ (g2 hb).1)⟩

theorem round_check {n} (h : s.core.Seen t s.Due v) (st : s.stage = .check n) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : b = true ∧ s'.core.Seen t s'.Due (v ++ s'.lead.drop s.lead.length) ∧ s'.spend = [] ∧
      (.pass ∈ s'.lead.drop s.lead.length → ∀ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1) := by
  simp only [step, run_bind, run_get] at run
  obtain ⟨_, _, e0, run⟩ := run
  cases e0
  simp only [show (fresh s).stage = .check n from st, run_bind, run_pure] at run
  obtain ⟨_, s2, h1, e0⟩ := run
  cases e0
  obtain ⟨more, loc, hT, ha, b0, b1, ph⟩ := late_iff.1 (late_of h (by simp [st, Stage.rank]))
  have base : Base (fresh s).core := base_of (k := s.core) h (by simp [Script.core, st])
  have hg : s.core.begun - 1 < s.core.gates := by omega
  have st' : s.core.stage = .check n := st
  rw [lead_eq, lead_eq, e, show s'.spend = s1.core.spend from congrArg Core.spend e]
  have l : ∀ x, Like (fresh s).core { (fresh s).core with stage := x } := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rcases n with _ | _ | _ | _ | n <;> simp only [Core.Phase, st'] at ph
  · rcases after_core h1 with ⟨w, e3⟩ | ⟨w, e3⟩ <;> rw [e3]
    · have : s.core.lead s.Due = [] := by
        obtain ⟨c, hc, k, hk, lt⟩ := w
        simp only [Core.lead, st']
        refine if_pos (Or.inr ?_)
        rintro ⟨c', hc', d⟩
        cases hc.symm.trans hc'
        rw [show Build.verdict c s.program = some k from hk] at d
        exact lt.ne (Option.some.inj d).symm
      rw [this] at ph ⊢
      subst ph
      refine ⟨rfl, seen_of base (l _) (late_iff.2 ⟨more, _, hT.append _, ha, b0, b1, List.nil_append _⟩), rfl, fun x => ?_⟩
      simp only [Core.lead, List.length_nil, List.drop_zero] at x
      split at x <;> simp at x
    · refine ⟨rfl, seen_of base (l _) (late_iff.2 ⟨more, _, hT.append _, ha, b0, b1, ?_⟩), rfl, fun _ => w⟩
      subst ph
      show s.core.lead s.Due ++ (pre s.core.short).drop _ = pre s.core.short
      simp only [Core.lead, st', pre]
      cases s.core.short <;> by_cases d : s.Due <;> simp [d]
  · obtain ⟨rfl, cd⟩ := ph
    rw [show s.core.lead s.Due = [] by simp only [Core.lead, st'], List.length_nil, List.drop_zero]
    rcases after_core h1 with ⟨w, e3⟩ | ⟨w, e3⟩ <;> rw [e3]
    · exact ⟨rfl, seen_of base (l _) (late_iff.2 ⟨more, _, hT.append [], ha, b0, b1, List.append_nil _, cd⟩), rfl, by simp [Core.lead]⟩
    · obtain ⟨p1, p2, p3, p4⟩ := past_second (k := (fresh s).core) (more := more) (due := s'.Due) base.1 (base.2.2.2 _ (current_lt ha)) cd hg
      refine ⟨rfl, seen_of base (l _) ((p4 _).mpr ?_), rfl, fun _ => w⟩
      erw [p2]
      exact late_iff.2 ⟨more, _, List.append_assoc (pre _) [_] [_] ▸ hT.append [.pass], ha, b0, b1, p1⟩
  · rw [show s.core.lead s.Due = [] by simp only [Core.lead, st'], List.length_nil, List.drop_zero]
    have : past 3 (fresh s).count = .release := by cases (fresh s).count <;> rfl
    rcases after_core h1 with ⟨w, e3⟩ | ⟨w, e3⟩ <;> rw [e3]
    · exact ⟨rfl, seen_of base (l _) (late_iff.2 ⟨more, _, hT.append [], ha, b0, b1, by rw [List.append_nil]; exact ph⟩), rfl, by simp [Core.lead]⟩
    · rw [this]
      exact ⟨rfl, seen_of base (l _) (late_iff.2 ⟨more, _, hT.append [.pass], ha, b0, b1, ph.2⟩), rfl, fun _ => w⟩

end Refine.Yedoma.Sign.Model
