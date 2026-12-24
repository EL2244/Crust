import MoulinHelped.Adaptive.Proof.LinkMatchAlg
import MoulinHelped.Adaptive.Proof.LinkVoid
/-! # A round 4 that meets the event that pays nothing -/
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags (Elt)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {cs : List (Crowd G)} {C C₀ : Crowd G} {c : ℕ} {r : Broadcast G}
  {o : Private G} {a : OnlineRun G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {h : Held G} {Φ : Fam G}

theorem tested_eq (T : s.Tidy g cs) (hC : C ∈ cs) (hb : ¬ C.t matches .batch ..) {j : Party G} (hj : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no)
    {x : Output} (hx : x ≠ .wideMask) : s.tested C.no j x = C.E j x := by
  have one (p : OnlineRun G → Bool) (h1 : ∀ b, p b = true → b.party = j ∧ b.own.1 = C.no) (h2 : ∃ b ∈ s.runs, p b = true) :
      (s.runs.find? p).elim 0 (·.own.2) x = C.E j x := by
    rcases e : s.runs.find? p with _ | b
    · obtain ⟨b, m, hb⟩ := h2
      exact absurd hb (List.find?_eq_none.1 e b m)
    · obtain ⟨e1, e2⟩ := h1 b (List.find?_some e)
      exact e1 ▸ (Hand.own_of T hC hb (List.mem_of_find?_eq_some e) e2).2.2 x hx
  obtain ⟨b, m, e1, e2⟩ := hj
  exact one _ (fun b h => (of_decide_eq_true h).2) ⟨b, m, decide_eq_true ⟨(Hand.own_of T hC hb m e2).1 ▸ hb, e1, e2⟩⟩
theorem present_of (T : s.Tidy g cs) (hC : C ∈ cs) (hb : ¬ C.t matches .batch ..) {i d} (re : s.Reached C i d) (h2 : 2 ≤ C.at d)
    (ha : a ∈ s.runs) (na : a.own.1 = C.no) : s.Present a := fun j hj => by
  obtain ⟨b, m, e1, e2⟩ := Hand.run_of T hC hb re h2 ((Hand.own_of T hC hb ha na).1 ▸ hj)
  exact ⟨b, m, (Hand.own_of T hC hb m e1).1 ▸ hb, e2, e1.trans na.symm⟩
/-- The points do not fit, or a value that the blinding value hides has been guessed. C₀ is the generation of the key. -/
def Lucky (C C₀ : Crowd G) (d : Transcript G) : Prop :=
  ¬ Fit C ∨ Guess (gapOf C d) (gapOf C d - lack C d (raised (C₀.tot .key)) (element (C₀.tot .macKeys) 1))
theorem Fourth.no (W : Well w g s ds) (F : Fourth g w s ds c r o a C) : a.own.1 = C.no := (W.tidy.no_eq F.run.2).symm
theorem Fourth.flies (F : Fourth g w s ds c r o a C) : ∃ k, (C.flow g a.party (a.took r).transcript).head g =
    .send (C.tagSent a.party (a.took r).transcript 4) k ∧ (C.flow g a.party (a.took r).transcript).asks g = [] :=
  Tags.flies_tag (by have := F.four.1; revert this; unfold Tags.Tests; cases C.t <;> simp) (by decide) F.four.2

theorem guessed_of (W : Well w g s ds) (F : Fourth g w s ds c r o a C) (ht : C.t = .reshare S key ρ) (h₀ : C₀ ∈ w.crowds ds)
    (made : C₀.Made g key) {x d₀} (hx : x ∈ s.stored) (wr : Hand.Wrote g s C₀ x d₀) (bad : Lucky C C₀ (a.took r).transcript) :
    ∀ y ∈ (fixed g (State.answer (plainHooks midWide State.ideal) (.next c r o) s)).support, y.2.Guessed := by
  intro y hy
  have L := lasting_answer midWide _ y hy
  have T := W.tidy
  have hC := List.mem_of_getElem? F.run.2
  have hb : ¬ C.t matches .batch .. := by simp [ht]
  have ha := List.mem_of_getElem? F.run.1
  have na := F.no W
  have new := new_of_hand (T.ok F.run.2) ht
  have h2 : 2 ≤ C.at (a.took r).transcript := by rw [F.four.2, Crowd.lag, ht]; exact (by decide : 2 ≤ 3)
  have pa := present_of T hC hb F.reached h2 ha na
  obtain ⟨k, hd, ask⟩ := F.flies
  rw [Tags.fixed_next, PMF.mem_support_pure_iff, Tags.nextOf, F.run.1] at hy
  dsimp only at hy
  rw [F.take] at hy
  dsimp only [State.ends] at hy
  rw [hd] at hy
  obtain ⟨a', e', nx⟩ := L.runs c a F.run.1
  have lg : ∃ m, (C.tagSent a.party (a.took r).transcript 4, m) ∈ a'.log := by
    subst hy
    simp only [State.sends, called_runs] at e'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 (put_get F.run.1 _)).1] at e'
    obtain rfl := Option.some.inj e'
    exact ⟨_, List.mem_cons_self⟩
  obtain ⟨m, hm⟩ := lg
  have ta : a'.transcript.task = C.t := nx.seat.2.2.trans F.reached.under.t
  have held {C : Crowd G} (hC : C ∈ w.crowds ds) (hb : ¬ C.t matches .batch ..) {i d} (re : s.Reached C i d) (h2 : 2 ≤ C.at d) (j)
      (hj : j ∈ C.t.testers \ G.corrupt) {x : Output} (h1 : x ≠ .part) (h3 : x ≠ .wideMask) : y.2.tested C.no j x = C.E j x := by
    obtain ⟨b, m, e1, e2⟩ := Hand.run_of T hC hb re h2 hj
    rw [L.tested ⟨b, m, (Hand.own_of T hC hb m e1).1 ▸ hb, e2, e1⟩ h1, tested_eq T hC hb ⟨b, m, e2, e1⟩ h3]
  refine ⟨a', List.mem_of_getElem? e', nx.seat.1 ▸ (mem_sdiff.1 F.reached.seat).2, by rw [ta, ht], L.present nx pa, _, hm, _, _, _, rfl, ?_⟩
  rw [ta, nx.seat.2.1, na]
  have tst := Task.testers_new new
  rcases bad with bad | bad
  · refine .inl fun h => bad (h.imp fun c hc j hj => ?_)
    rw [← held hC hb F.reached h2 j hj (x := .tagTest) nofun nofun]; exact hc j (tst ▸ hj)
  refine .inr ?_
  obtain ⟨b, hb', nb, sb⟩ := Hand.run_of T h₀ wr.plain wr.reached wr.two wr.tester
  obtain ⟨b', m', nx'⟩ := L.mem hb'
  obtain ⟨ρ₀, mk⟩ := made.make
  have tb : b'.transcript.task = C₀.t := nx'.seat.2.2.trans (Hand.own_of T h₀ wr.plain hb' nb).1
  refine ⟨b', m', by rw [nx'.seat.1, sb]; exact (mem_sdiff.1 wr.tester).2, by rw [tb, mk],
    L.present nx' (present_of T h₀ wr.plain wr.reached wr.two hb' nb), ⟨x, L.stored hx, (nx'.seat.1.trans sb).symm, ?_,
      wr.no.symm.trans (nx'.seat.2.1.trans nb).symm⟩, ?_⟩
  · rw [← wr.of]; simp only [Crowd.keyNo, mk, ht]; exact made.of
  have old : C₀.t.testers = C₀.t.parties := Task.testers_old (by rw [mk]; rfl)
  have e₀ {z : Output} (h1 : z ≠ .part) (h3 : z ≠ .wideMask) : secretOf C₀.t.parties C₀.t.f (y.2.tested C₀.no) z = C₀.tot z :=
    total_congr fun j hj => held h₀ wr.plain wr.reached wr.two j (old ▸ hj) h1 h3
  have e₁ {z : Output} (h1 : z ≠ .part) (h3 : z ≠ .wideMask) : secretOf C.t.receivers (C.t.degree true) (y.2.tested C.no) z = C.totT z := by
    rw [Crowd.totT, tst]; exact total_congr fun j hj => held hC hb F.reached h2 j (tst ▸ hj) h1 h3
  have rec' : C.record (a.took r).transcript (Pi.single .keyMask (C.totT .keyMask)) = C.record (a.took r).transcript C.totT := by
    rw [Hand.record_hand ht, handShare, Pi.single_eq_same]; rfl
  rw [tb, nx'.seat.2.1, nb]
  dsimp only
  rw [e₀ (z := .key) nofun nofun, e₀ (z := .macKeys) nofun nofun, e₁ (z := .tagTest) nofun nofun, e₁ (z := .keyMask) nofun nofun, rec']
  unfold Guess gapOf lack tagGap at bad
  rw [r_hand ht] at bad
  exact bad

/-- Each member comes to round 4 too. -/
theorem Fourth.member (hG : G.Ok) (W : Well w g h.s ds) (M : Members g w ds Φ h) (F : Fourth g w h.s ds c r o a C) (u : Noise G) :
    Fourth g (Fam.world w Φ u) (Fam.held w Φ u h).s ds c r o ((Fam.gap w Φ u).run a) (moved (Φ.pre u C.no) C) := by
  have run : (Fam.held w Φ u h).s.runs[c]? = some ((Fam.gap w Φ u).run a) := (Tags.state_get ..).trans (by rw [F.run.1]; rfl)
  have hC : ((Fam.world w Φ u).crowds ds)[a.own.1]? = some (moved (Φ.pre u C.no) C) := F.no W ▸ Fam.crowd W.owes F.run.2
  obtain ⟨k, hd, -⟩ := F.flies
  rcases (truth G g _ _ hG (M.well u).tidy _ (List.mem_of_getElem? run) _ hC).1 r o _ F.take with e | ⟨e, re⟩
  · rw [e] at hd; cases hd
  · exact ⟨⟨run, hC⟩, F.take.trans (congrArg (fun P => some (Sum.inr P)) e), re, F.four⟩
theorem all_dead (hG : G.Ok) (W : Well w g h.s ds) (M : Members g w ds Φ h) (F : Fourth g w h.s ds c r o a C) (open' : C.no ∉ Φ.shut)
    (ht : C.t = .reshare S key ρ) (h₀ : C₀ ∈ w.crowds ds) (made : C₀.Made g key) {x d₀} (hx : x ∈ h.s.stored) (wr : Hand.Wrote g h.s C₀ x d₀)
    (bad : Lucky C C₀ (a.took r).transcript) (u : Noise G) :
    ∀ y ∈ (fixed g (State.answer (plainHooks midWide State.ideal) (.next c r o) (Fam.held w Φ u h).s)).support, y.2.Guessed := by
  have ok := W.tidy.ok F.run.2
  obtain ⟨τ, he, calm, -⟩ := (M.bumps C (List.mem_of_getElem? F.run.2) F.four.1 open').1.test (nth u C.no)
  rw [← Fam.pre_open open'] at he
  obtain ⟨ρ₀, mk⟩ := made.make
  have m₀ : C₀ ∈ (Fam.world w Φ u).crowds ds := by
    have := Fam.crowd (Φ := Φ) (u := u) W.owes (crowd_at h₀)
    rw [M.pre_zero (crowd_at h₀) (by simp [mk]), moved_zero] at this
    exact List.mem_of_getElem? this
  refine guessed_of (M.well u) (F.member hG W M u) ht m₀ made (x := x) (d₀ := d₀) (by rw [Fam.held_s]; exact hx)
    ⟨wr.reached.more fun _ => id, wr.plain, wr.last, wr.passed, wr.key, wr.share⟩ (bad.imp (mt (fit_moved hG ok ht he)) fun bad => ?_)
  show Guess (gapOf _ (a.took r).transcript) (gapOf _ (a.took r).transcript - lack _ (a.took r).transcript _ _)
  rwa [(gap_moved hG ok ht he calm 0 0).1, (gap_moved hG ok ht he calm _ _).2]
end MoulinHelped.Adaptive.Link
