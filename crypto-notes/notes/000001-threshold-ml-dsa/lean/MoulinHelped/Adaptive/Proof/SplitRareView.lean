import MoulinHelped.Adaptive.Proof.SplitMemberBase
/-! # What the members of a family show alike -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {n : Noise G} {s : State G} {k : ℕ} {I : SessionId G} {m : Shot G} {C : Crowd G} {b : OnlineRun G}

theorem at_get (c : ℕ) : (i.at n).2.1.runs[c]? = i.s.runs[c]?.map (i.up n) := by rw [at_runs, List.getElem?_map]
theorem tries_at : Tries g (i.at n).2.1 k I m ↔ Tries g i.s k I m := by
  unfold Tries
  rw [at_get]
  rcases i.s.runs[m.1]? with _ | a
  · simp
  · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    rfl
theorem coming_some {a : OnlineRun G} {x : Step} (h : coming g s m = some (a, x)) : s.runs[m.1]? = some a ∧
    ∃ P f q, a.take s.tags (fun _ => False) m.2.1 m.2.2 = some (.inr P) ∧ P.head g = .send f q ∧ f.step = x := by
  unfold coming at h
  obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i P hP
    split at h
    · rename_i f q hf
      cases h
      exact ⟨ha, P, f, q, hP, hf, rfl⟩
    · cases h
  · cases h
theorem take_would {a : OnlineRun G} {tags r p P f q} (h : a.take tags (fun _ => False) r p = some (.inr P)) (hf : P.head g = .send f q) :
    would g a r p = some f.step := by
  obtain ⟨k, hk, f', b, hl, rfl, -⟩ := take_goes h
  simp only [would, show a.wait = some k from hk, hl, Option.bind_some]
  rw [show PartySteps.head g (k r (if f'.spread = true then p.received false else r.list)) = .send f q from hf]
theorem strikes_tries (h : Strikes g s k I m) : Tries g s k I m := by
  obtain ⟨a, of, x, sm, hc, seat, t, sid, un, -⟩ := h
  obtain ⟨ha, P, f, q, tk, hf, st⟩ := coming_some hc
  exact ⟨a, ha, t, sid, un a (List.mem_of_getElem? ha) seat rfl, of, x, sm, st ▸ take_would tk hf⟩
/-- What a first miss at member n says of the family. -/
structure Aimed (g : Oracles) (i : Kin G) (k : ℕ) (C : Crowd G) (j : Party G) (d : Transcript G) : Prop where
  mem : C ∈ i.cs
  tests : Tests C
  reached : i.s.Reached C j d
  step : C.at d = C.lag k
  has : ∀ j ∈ C.t.testers \ G.corrupt, Has i.s C.no j
  first : ∀ τ ∈ i.s.tags, ¬ AtStep C τ.2.1 k
theorem strikes_view (hG : G.Ok) (fine : Fine g i) (hb : i.s.runs[m.1]? = some b) (hC : i.cs[b.own.1]? = some C)
    (h : Strikes g (i.at n).2.1 k I m) : let d := (b.took m.2.1).transcript
    Aimed g i k C b.party d ∧ Each (i.at n).2.1 k C.t (points (i.at n).2.1 C.no) C.keyNo (C.record d) (C.sums d) := by
  intro d
  have good := fine.good
  have T := good.well.tidy
  obtain ⟨a, of, x, sm, hc, -, -, -, un, has, each⟩ := h
  obtain ⟨ha, P, f, q, tk, hf, st⟩ := coming_some hc
  rw [at_get, hb] at ha
  obtain rfl : i.up n b = a := Option.some.inj ha
  have mem := List.mem_of_getElem? hb
  have mC := List.mem_of_getElem? hC
  have no := crowd_no good hC
  obtain ⟨C', hC', F⟩ := T.runs b mem
  obtain rfl := Option.some.inj (hC.symm.trans hC')
  have tb : b.transcript.task = C.t := F.under.1.t
  rcases (truth G g i.s _ hG T b mem C hC).1 m.2.1 m.2.2 P tk with rfl | ⟨rfl, re⟩
  · cases hf
  obtain ⟨t, hk, at', rfl, -⟩ := step_tag hf st
  have e := Step.tag.inj (show Step.tag k C.keyNo (C.record d) (C.sums d) = .tag k of x sm from st)
  obtain ⟨-, rfl, rfl, rfl⟩ := e
  change Unsent _ b.own.1 b.transcript.task k at un
  change ∀ j ∈ b.transcript.task.testers \ G.corrupt, Has _ b.own.1 j at has
  change Each _ k b.transcript.task (points _ b.own.1) _ _ _ at each
  rw [tb, ← no] at un has each
  refine ⟨⟨mC, t, re, at', fun j hj => ?_, fun τ hτ y => ?_⟩, each⟩
  · obtain ⟨a, ha, e⟩ := has j hj
    rw [at_runs] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact ⟨a', ha', e⟩
  · obtain ⟨a, ha, e1, e2, sent⟩ := fine.logged.log C mC t τ hτ k hk y
    obtain ⟨r1, r2, -⟩ := tag_under T mC hτ y.1
    rw [y.2, Hand.echo_lag (good.ok mC) t (Icc_subset_Icc le_rfl (by decide) hk)] at r2
    exact un (i.up n a) (at_runs ▸ List.mem_map_of_mem ha) (mem_sdiff.2 ⟨e1 ▸ r2, e1 ▸ (mem_sdiff.1 r1.seat).2⟩) e2 _ _ _ sent
theorem strikes_run (fine : Fine g i) (h : Strikes g (i.at n).2.1 k I m) : ∃ b C, i.s.runs[m.1]? = some b ∧ i.cs[b.own.1]? = some C := by
  obtain ⟨a, of, x, sm, hc, -⟩ := h
  have ha := (coming_some hc).1
  rw [at_get] at ha
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨C, hC, -⟩ := fine.good.well.tidy.runs b (List.mem_of_getElem? hb)
  exact ⟨b, C, hb, hC⟩
variable {j : Party G} {d : Transcript G} (hG : G.Ok) (fine : Fine g i) (A : Aimed g i k C j d)
include hG fine A
theorem Aimed.live : Live i C := live_of hG fine.good A.mem A.tests A.has
omit hG in
theorem Aimed.undrawn (hk : k ∈ Icc 3 5) : drew i.s C.no k = none := by
  by_contra c
  rcases fine.told C A.mem A.tests k hk (Option.isSome_iff_ne_none.2 c) with e | ⟨τ, hτ, y⟩
  · cases e
  · exact A.first τ hτ y
theorem Aimed.unrooted (nb : ¬ i.Rooty) (h : 2 < k) : ¬ RootFit i.s C d := fun x =>
  nb ⟨C, A.mem, A.tests, (A.live hG fine).free, j, d, A.reached, A.step ▸ lag_lt (by decide) h, x⟩
theorem Aimed.fit (nb : ¬ i.Rooty) (h : 3 < k) : Fit C := by
  refine (Classical.em _).imp id fun hn => not_not.1 fun nf => A.unrooted hG fine nb (by omega) (.inr ⟨hn, nf, ?_⟩)
  obtain ⟨-, c, hc⟩ := A.reached.rows 3 (by decide) A.tests (A.step ▸ lag_lt (by decide) h)
  refine ⟨fun k => skip (16, 32) (c k), fun j hj => ?_⟩
  have := congrArg (skip (16, 32)) (hc j hj)
  rw [show C.entry d 3 = entryKey (C.record d) C.more C.r from rfl, entryKey_rest] at this
  refine Eq.trans ?_ (this.trans (map_curve' (skipL _) ..))
  rcases A.tests.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩
  · exact absurd (new_make e) hn
  · rw [Crowd.more, e]; rfl
end MoulinHelped.Adaptive.Rift
