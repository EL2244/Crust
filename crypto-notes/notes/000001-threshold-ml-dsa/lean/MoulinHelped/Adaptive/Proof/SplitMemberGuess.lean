import MoulinHelped.Adaptive.Proof.SplitMember
/-! # A guess of a blinding value shows as a miss -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

omit [Bad] in
theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, find_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]
variable (hG : G.Ok) (fine : Fine g i)
include fine in
theorem tested_eq (mem : C ∈ i.cs) (test : Tests C) {y : Output} (h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) (j : Party G) :
    (i.at n).2.1.tested C.no j y = i.pts C n j y := by
  rw [Kin.pts, points, strip_in h, State.tested, State.sharesOf, find_congr fun b hb => ?_]
  obtain ⟨a, ha, rfl⟩ := mem_at.1 hb
  refine decide_eq_decide.2 ⟨And.right, fun x => ⟨?_, x⟩⟩
  show ¬ a.transcript.task matches .batch ..
  rw [(own_of fine.good.well.tidy mem test ha x.2).1]; exact test
include fine in
theorem tested_total (mem : C ∈ i.cs) (test : Tests C) {y : Output} (h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) :
    secretOf C.t.testers (C.t.degree true) ((i.at n).2.1.tested C.no) y = (crowd C.t (i.pts C n)).totT y :=
  total_congr fun j _ => tested_eq fine mem test h j
include hG fine
/-- The secrets of the key generation that wrote a share give a true record. -/
theorem made_truly (mem : C ∈ i.cs) (test : Tests C) (hn : C.t.receivers ≠ ∅) {b : OnlineRun G} (hb : b ∈ i.s.runs)
    (make : b.transcript.task matches .keygen _) {x} (hx : x ∈ i.s.stored) (of : x.2.1.keyNo = C.keyNo) (no : x.2.1.runNo = b.own.1) :
    let made := secretOf b.transcript.task.parties b.transcript.task.f ((i.at n).2.1.tested b.own.1)
    ∃ v, Truly i C d n v ∧ tagKey v = element (made .macKeys) 1 ∧
      keyOf v = cut (2944, 1280) fun k => ((made .key k).1, ((made .key k).1.valMinAbs : Fq)) := by
  have good := fine.good
  obtain ⟨C₁, h₁, d₁, W⟩ := wrote good.well.tidy hx
  have no₁ : b.own.1 = C₁.no := no.symm.trans W.no.symm
  have tk := (own_of good.well.tidy h₁ W.plain hb no₁).1
  rw [tk] at make
  obtain ⟨ρ, m⟩ : ∃ ρ, C₁.t = .keygen ρ := by revert make; cases C₁.t <;> simp
  obtain ⟨L, B, -⟩ := live_reached hG good h₁ W.plain W.reached (W.last ▸ lag_lt (by decide) (by decide))
  have T := truly_make (n := n) hG good L B (new_make m)
  have key : C₁.keyNo = C.keyNo := W.of.trans of
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((good.hid mem test).hand hn).1
  have f : first i.s C₁ d₁ = first i.s C d := by unfold Tags.first; rw [key, hy]; rfl
  have tot {y : Output} (h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) :
      secretOf b.transcript.task.parties b.transcript.task.f ((i.at n).2.1.tested b.own.1) y = (crowd C₁.t (i.pts C₁ n)).totT y := by
    rw [← tested_total fine h₁ W.plain h, tk, no₁, m, testers_make]; rfl
  refine ⟨_, ⟨by rw [T.whole, f, key], key ▸ T.key, f ▸ T.keyOf⟩, ?_, ?_⟩
  · rw [tot (by simp), record_make m]; exact (keyTagged_parts ..).2.1
  · rw [tot (by simp), record_make m, ← keyOf_cut, cut_keyTagged, keyOf_cut]; rfl
omit hG fine
theorem guesses : Guesses := by
  intro G g i n hG fine un ⟨_, h', _, hand, _, y, hy, of, x, u, st, h⟩
  have good := fine.good
  obtain ⟨a, ha, rfl⟩ := mem_at.1 h'
  have se : Sent a 4 of x u := ⟨y, hy, st⟩
  obtain ⟨C, hC, test, -, τ, hτ, e, at4, rfl, rfl, rfl⟩ := fine.logged.tag a ha 4 _ _ _ se
  have mem := List.mem_of_getElem? hC
  have no : a.own.1 = C.no := (good.no_at hC).symm
  have tk : a.transcript.task = C.t := (own_of good.well.tidy mem test ha no).1
  have re := (tag_under good.well.tidy mem hτ at4.1).1
  have past {m} (h1 : 1 ≤ m) (h : m < 4) : C.lag m < C.at τ.2.1 := at4.2 ▸ lag_lt h1 h
  obtain ⟨L, B, op⟩ := live_reached hG good mem test re (past (by decide) (by decide))
  have fit := fit_of hG good mem test re (fun x => un (.inl x)) (past (by decide) (by decide))
  replace hand : a.transcript.task matches .reshare .. := hand
  rw [tk] at hand
  obtain ⟨S, key, ρ, m⟩ : ∃ S key ρ, C.t = .reshare S key ρ := by revert hand; cases C.t <;> simp
  have hn := new_hand (good.ok mem) m
  have new : C.t.receivers = C.t.testers := (if_neg hn).symm
  rw [show (i.up n a).transcript.task = C.t from tk, show (i.up n a).own.1 = C.no from no] at h
  dsimp only at h
  rw [new] at h
  rcases h with h | ⟨_, h', -, make, -, ⟨z', hz', -, of, run⟩, h⟩
  · obtain ⟨c, hc⟩ := ((fit_iff (n := n) hG good L).2 fit).resolve_left hn
    refine absurd ⟨fun k => skip (5912, 2608) (c k), fun j hj => ?_⟩ h
    have := congrArg (skip (5912, 2608)) (hc j hj)
    rw [dealt, Tags.cut_over (m := (48, 96)) (by decide), skip_cat] at this
    rw [tested_eq fine mem test (by simp)]
    exact this.trans (map_curve' (skipL _) ..)
  obtain ⟨b, hb, rfl⟩ := mem_at.1 h'
  obtain ⟨z, hz, rfl⟩ := member_recs hz'
  obtain ⟨v, T, k1, k2⟩ := made_truly (n := n) (d := τ.2.1) hG fine mem test hn hb make hz of run
  have met : Met i.s C τ.2.1 4 n := by
    refine (misses_four hG good L B T fit op).1 ?_
    have r : (crowd C.t (i.pts C n)).r = element ((crowd C.t (i.pts C n)).totT .tagTest) 7 := by
      show wide (narrow (element _ C.coinAt)) = _
      rw [wide_narrow, Crowd.coinAt, m]
    have rec' : C.record τ.2.1 (Pi.single .keyMask ((crowd C.t (i.pts C n)).totT .keyMask)) = C.record τ.2.1 (crowd C.t (i.pts C n)).totT := by
      rw [record_hand m, handShare, handShare, Pi.single_eq_same]
    rw [tested_total fine mem test (by simp), tested_total fine mem test (by simp), rec'] at h
    simp only [Misses, show ¬ 4 = 2 by decide, if_true, if_false, flaw, errors, skip_cat, wide_narrow, r, k1, k2, triples_zero, tagGap, Either]
    simp only [add_comm (element (C.sums τ.2.1) 0 - _)]
    exact ⟨hn, h⟩
  exact broken_of (a := i.up n a) (.refl _) test (by simp) (mem_at.2 ⟨a, ha, rfl⟩)
    (e ▸ mem_sdiff.2 ⟨(re.rows 2 (by decide) test (past (by decide) (by decide))).1, (mem_sdiff.1 re.seat).2⟩) no tk se
    (all_at hG good fine.logged mem test re (k := 3) (by decide) (past (by decide) (by decide)))
    (some_truly hG good L B fine.logged fun v T => (misses_four hG good L B T fit op).2 met)
end MoulinHelped.Adaptive.Rift
