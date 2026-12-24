import MoulinHelped.Adaptive.Proof.SplitMemberAlg
/-! # The true record of a key in a member of a family -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

omit [Bad] in
theorem keyOf_cut (v : Vals) : keyOf (cut (2944, 1280) v) = keyOf v := by
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [keyOf, cut] <;> split_ifs <;> first | rfl | omega
theorem ok_at (hG : G.Ok) {D : Finset (Party G)} (h : G.Bears D) : @Setup.Ok (Bad.of D) G :=
  ⟨hG.1, fun ρ => ⟨(hG.2 ρ).1, by rw [corrupt_of]; exact h ρ, (hG.2 ρ).2.2⟩⟩
theorem bears_corrupt (hG : G.Ok) : G.Bears G.corrupt := fun ρ => (hG.2 ρ).2.1
variable (hG : G.Ok) (good : Good i.s i.Γ g i.w i.ds)
include hG good
/-- Honest testers that all have runs are not stuck. -/
theorem live_of (mem : C ∈ i.cs) (test : Tests C) (has : ∀ j ∈ C.t.testers \ G.corrupt, Has i.s C.no j) : Live i C := by
  refine ⟨mem, test, fun st => ?_, has⟩
  obtain ⟨j, hj, bar⟩ := (good.hid mem test).stuck st
  obtain ⟨b, hb, rfl, no⟩ := has j hj
  exact unbarred enters_holds hG good.well mem hb no bar
theorem live_reached (mem : C ∈ i.cs) (test : Tests C) (re : i.s.Reached C j d) (h : C.lag 2 < C.at d) :
    Live i C ∧ Based i C d ∧ ¬ Shut i.s C i.Γ := by
  refine ⟨live_of hG good mem test fun j hj => ?_, fun e => ?_, fun c => c.2.2 (some_tag hG good.well.tidy mem test re (by decide) h)⟩
  · obtain ⟨b, hb, e, e'⟩ := run_of good.well.tidy mem test re (by have := (lag_bounds (C := C) 2).1; omega) hj
    exact ⟨b, hb, e', e⟩
  · rcases test.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
    exacts [good.first_make mem hG test re m h, absurd e (new_hand (good.ok mem) m)]
omit hG in
theorem based_early (mem : C ∈ i.cs) (test : Tests C) (h : drew i.s C.no 5 = none) : Based i C d := fun e => by
  rcases test.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
  · unfold Tags.first
    rcases q : drew i.s C.keyNo 0 with _ | b
    · rfl
    · rw [Crowd.keyNo, m] at q
      have := (good.noted.base C mem (by rw [m]) b q).1
      rw [h] at this; cases this
  · exact absurd e (new_hand (good.ok mem) m)
theorem rep_at (mem : C ∈ i.cs) (test : Tests C) (re : i.s.Reached C j d) (h : C.lag 2 < C.at d) {τ : Tag G} (hτ : τ ∈ i.s.tags)
    (hk : k ∈ Icc 2 5) (st : AtStep C τ.2.1 k) : C.rep τ.2.1 1 = C.rep d 1 := by
  have one := (lag_bounds (C := C) 2).1
  rcases (mem_Icc.1 hk).1.eq_or_lt with rfl | c
  · exact rep_tag hG good.well.tidy mem test re h hτ st
  · have := lag_lt (C := C) (k := 2) (by decide) c
    exact sum_eq hG good.well.tidy mem test (tag_under good.well.tidy mem hτ st.1).1 (by rw [st.2]; omega) re (by omega)
theorem all_at (logged : Logged i.s i.cs) (mem : C ∈ i.cs) (test : Tests C) (re : i.s.Reached C j d) (hk : k ∈ Icc 2 5) (h : C.lag k < C.at d) :
    All (i.at n).2.1 C.no C.t k C.keyNo (C.record d) (C.sums d) := fun j hj => by
  obtain ⟨τ, hτ, rfl, st⟩ := Tags.tagged_at good.well.tidy mem test re (Icc_subset_Icc le_rfl (by decide : 5 ≤ 6) hk) h hj
  obtain ⟨b, hb, e, no, se⟩ := logged.log C mem test τ hτ k hk st
  have r := rep_at hG good mem test re (((lag_bounds 2).2 k (mem_Icc.1 hk).1).trans_lt h) hτ hk st
  rw [record_congr r, sums_congr r] at se
  exact ⟨_, mem_at.2 ⟨b, hb, rfl⟩, e, no, (own_of good.well.tidy mem test hb no).1, se⟩
theorem truly_make (L : Live i C) (B : Based i C d) (e : C.t.receivers = ∅) : Truly i C d n (C.record d (crowd C.t (i.pts C n)).totT) := by
  obtain ⟨ρ, m⟩ : ∃ ρ, C.t = .keygen ρ := L.test.cases.resolve_right fun ⟨_, _, _, m⟩ => new_hand (good.ok L.mem) m e
  have z := (good.noted.zero C L.mem L.test).2 e
  obtain ⟨p0, p1, -⟩ := keyTagged_parts (C.rep d 1).sum C.totT
  rw [← record_make m] at p0 p1
  have r0 : shareBlock (C.record d C.totT) 0 = 0 := by rw [p0, ← wide_cut (n := (16, 32)) (by decide) (by decide), z, wide_zero]
  have k0 : tagKey (C.record d C.totT) = 0 := p1.trans ((element_cut (n := (16, 32)) (k := 1) (by decide) _).symm.trans (by rw [z, element_zero]))
  have c : cut (2944, 1280) (C.record d (crowd C.t (i.pts C n)).totT) = first i.s C d := by
    rw [record_eq hG good L B, Tags.cut_add, (cut_recGap ..).1, add_zero, B e]
  have k1 : tagKey (C.record d (crowd C.t (i.pts C n)).totT) = nth n C.keyNo 6 := by
    rw [record_eq hG good L B, tagKey_add, k0, tagKey_recGap, zero_add]
  refine ⟨?_, k1, by rw [← keyOf_cut, c]⟩
  rw [whole, withTags_eq, c, k1, record_eq hG good L B, recordAt_add, r0, recordAt_recGap, if_pos rfl, zero_add]
/-- The secrets of a key generation are the same from the parties outside any larger set. -/
theorem total_at (L : Live i C) {ρ} (m : C.t = .keygen ρ) {D : Finset (Party G)} (sub : G.corrupt ⊆ D) (bears : G.Bears D) :
    @Crowd.totT (Bad.of D) G (crowd (.keygen ρ) (i.pts C n)) = (crowd C.t (i.pts C n)).totT := by
  have ne : (G.members ρ).Nonempty := by have := (good.ok L.mem).2.1; rwa [m] at this
  obtain ⟨c, hc⟩ := good.well.fit C L.mem (by rw [m])
  funext y
  obtain ⟨c', hc'⟩ : ∃ c', ∀ j ∈ G.members ρ \ G.corrupt, i.pts C n j y = curve (G.f ρ) c' (G.point j) := by
    have base : ∃ c', ∀ j ∈ G.members ρ \ G.corrupt, strip (C.E j) y = curve (G.f ρ) c' (G.point j) := by
      by_cases h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]
      · refine ⟨(c · y), fun j hj => ?_⟩
        rw [strip_in h, hc j (by rw [m]; exact hj) y (by rintro rfl; simp at h) (by rintro rfl; simp at h), m]; rfl
      · exact ⟨0, fun j _ => by rw [strip_out h]; simp [curve]⟩
    obtain ⟨c', hc'⟩ := curve_Z hG (outGap i C n y) base
    refine ⟨c', fun j hj => ?_⟩
    rw [← hc' j hj, pts_eq good L (by rw [m, testers_make]; exact hj), m]; rfl
  have a : @Crowd.totT (Bad.of D) G (crowd (.keygen ρ) (i.pts C n)) y = c' 0 := by
    refine Eq.trans (congrFun (congrArg (@secretOf (Bad.of D) G · (G.f ρ) (i.pts C n)) (testers_make ρ)) y)
      (@Tags.total_on (Bad.of D) G ρ (ok_at hG bears) ne _ _ _ fun j hj => hc' j ?_)
    rw [corrupt_of] at hj
    exact sdiff_subset_sdiff subset_rfl sub hj
  rw [a, m]
  exact (Eq.trans (congrFun (congrArg (secretOf · (G.f ρ) (i.pts C n)) (testers_make ρ)) y) (Tags.total_on hG ne hc')).symm
/-- A resharing has one true record, seen from the parties outside any larger set. -/
theorem born_truly (logged : Logged i.s i.cs) (mem : C ∈ i.cs) (test : Tests C) (hn : C.t.receivers ≠ ∅) :
    ∃ v, Truly i C d n v ∧ ∀ D, G.corrupt ⊆ D → G.Bears D → ∀ v', BornAt D (i.at n).2.1 C.keyNo v' ↔ v' = v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((good.hid mem test).hand hn).1
  obtain ⟨C₀, h₀, m₀, of⟩ := good.noted.made _ b hb
  obtain ⟨ρ, m⟩ : ∃ ρ, C₀.t = .keygen ρ := by revert m₀; cases C₀.t <;> simp
  have key : C₀.keyNo = C.keyNo := by rw [← of, Crowd.keyNo, m]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (good.noted.base C₀ h₀ m₀ b (of ▸ hb)).1
  obtain ⟨-, t₀, j₀, d₀, re, st, -⟩ := good.drawn h₀ (by decide) hy
  have past {k} (h1 : 1 ≤ k) (h : k < 5) : C₀.lag k < C₀.at d₀ := st.2 ▸ lag_lt h1 h
  obtain ⟨L₀, B₀, -⟩ := live_reached hG good h₀ t₀ re (past (by decide) (by decide))
  have T := truly_make (n := n) hG good L₀ B₀ (new_make m)
  have f : first i.s C₀ d₀ = first i.s C d := by unfold Tags.first; rw [key, hb]; rfl
  have ne : (G.members ρ).Nonempty := by have := (good.ok h₀).2.1; rwa [m] at this
  refine ⟨_, ⟨by rw [T.whole, f, key], key ▸ T.key, f ▸ T.keyOf⟩, fun D sub bears v' => ⟨?_, ?_⟩⟩
  · rintro ⟨no, ρ', x, sm, ne', all, rfl⟩
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (@honest_on (Bad.of D) G (ok_at hG bears) ρ' ne'))
    obtain ⟨_, h', -, rfl, tk, se⟩ := all j (by rw [testers_make]; exact hj)
    obtain ⟨a, ha, rfl⟩ := mem_at.1 h'
    obtain ⟨C', hC', t', -, τ, hτ, -, st', o', rfl, -⟩ := logged.tag a ha 4 _ _ _ se
    have m' := List.mem_of_getElem? hC'
    have no' := good.no_at hC'
    have ct : C'.t = .keygen ρ' := (own_of good.well.tidy m' t' ha no'.symm).1.symm.trans tk
    obtain rfl : C' = C₀ := make_unique good.well.owes m' h₀ ⟨_, ct⟩ ⟨_, m⟩ (by rw [of, o', Crowd.keyNo, ct])
    rw [record_congr (rep_at hG good m' t' re (past (by decide) (by decide)) hτ (by decide) st'), ← total_at hG good L₀ ct sub bears]
    show _ = C'.record d₀ (@Crowd.totT (Bad.of D) G (crowd (.keygen ρ') (points _ C'.no)))
    rw [no']; rfl
  · rintro rfl
    refine ⟨C₀.no, ρ, C₀.record d₀, C₀.sums d₀, ne, fun j hj => ?_, congrArg _ (total_at hG good L₀ m sub bears).symm⟩
    rw [corrupt_of] at hj
    rw [← key, ← m]
    exact all_at hG good logged h₀ t₀ re (k := 4) (by decide) (past (by decide) (by decide)) j (m ▸ sdiff_subset_sdiff subset_rfl sub hj)
end MoulinHelped.Adaptive.Rift
