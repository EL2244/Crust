-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLastBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalKey
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandPin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {cs : List (Crowd G)} {C : Crowd G} {Γ : Ghost G}
  {i j : Party G} {d d' : Transcript G} {x : Party G × KeyInfo × Vals}

theorem record_same (e : C.rep d 1 = C.rep d' 1) : C.record d = C.record d' ∧ C.sums d = C.sums d' := by
  unfold Crowd.record Crowd.sums; rw [e]; exact ⟨rfl, rfl⟩
theorem test_congr (e : C.rep d 1 = C.rep d' 1) : C.z d = C.z d' ∧ errs s C d = errs s C d' := by
  obtain ⟨e1, e2⟩ := record_same e
  simp only [Crowd.z, Crowd.y, Crowd.l, errs, first, e1, e2, and_self]
theorem lag_less {k k' : ℕ} (h1 : 1 ≤ k) (h : k < k') : C.lag k < C.lag k' := by unfold Crowd.lag; split <;> omega
theorem tag_at (hG : G.Ok) (T : s.Tidy g cs) (hC : C ∈ cs) (hb : Tests C) (r : s.Reached C i d) {k : ℕ} (hk : k ∈ Icc 2 6)
    (h : C.lag k < C.at d) : ∃ τ ∈ s.tags, AtStep C τ.2.1 k := by
  have ok := (crowd_facts T hC).1
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG ok hb))
  obtain ⟨τ, hτ, -, e⟩ := r.vouched _ h j (echo_lag ok hb hk ▸ hj)
  exact ⟨τ, hτ, e ▸ r.under.upto _, e ▸ Crowd.at_upto h.le⟩
theorem rep_step (hG : G.Ok) (T : s.Tidy g cs) (hC : C ∈ cs) (hb : Tests C) (r : s.Reached C i d) (h2 : 2 ≤ C.at d) {τ : Tag G}
    (hτ : τ ∈ s.tags) (st : AtStep C τ.2.1 2) : C.rep τ.2.1 1 = C.rep d 1 := by
  rcases (show C.lag 2 = 1 ∨ C.lag 2 = 4 by unfold Crowd.lag; split <;> simp) with e | e
  · exact sum_tagged T hC hb r h2 ⟨τ, hτ, rfl, rfl⟩ st.1 (st.2.trans e)
  · exact sum_eq hG T hC hb (tag_under T hC hτ st.1).1 (by rw [st.2, e]; decide) r h2
theorem rep_coined (hG : G.Ok) (T : s.Tidy g cs) (hC : C ∈ cs) (hb : Tests C) (r : s.Reached C i d) (h : C.lag 2 < C.at d) :
    C.rep (coinDigest s C) 1 = C.rep d 1 := by
  obtain ⟨τ, hτ, st⟩ := tag_at hG T hC hb r (k := 2) (by decide) h
  unfold coinDigest
  generalize e : (s.tags.find? fun τ => AtStep C τ.2.1 2) = y
  rcases y with _ | y
  · exact absurd (decide_eq_true st) (List.find?_eq_none.1 e τ hτ)
  · have h1 := (lag_bounds (C := C) 2).1
    exact rep_step hG T hC hb r (by omega) (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)

theorem unbarred (enters : Enters) (hG : G.Ok) (W : Well (virt w s) g s ds) (hC : C ∈ crowds s w ds) {b : OnlineRun G} (hb : b ∈ s.runs)
    (no : b.own.1 = C.no) : ¬ Barred C.base w b.party := by
  rintro ⟨new, i, hi, par⟩
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 hC
  have base : D.base.afterCommit = D.base := Transcript.after_plain (by
    change D.base.afterCommit.task.receivers ≠ ∅ at new
    rw [Transcript.after_t] at new
    rcases e : D.base.task with _ | ⟨S, key, K, _ | k, m, T⟩ | _ <;> rw [e] at new <;> first | rfl | exact absurd rfl new)
  obtain ⟨a, ha, hk⟩ := W.entered b hb D (no ▸ hD)
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  have hp := List.find?_some ha
  simp only [decide_eq_true_eq] at hp
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hp.2.1
  obtain ⟨no', D', v, hD', hv, -, -, up, -, hB⟩ := enters G _ ds a κ I hG W.sane W.owes (List.mem_of_find?_eq_some ha) hκ hI
  obtain ⟨y, hy, hr, -⟩ := owes_get W.owes hD'
  obtain rfl : (I, v) = y := Option.some.inj (hv.symm.trans hy)
  have rid : D'.base.sid = D.base.sid := hr.trans (hI.symm.trans hp.2.2)
  have task {d : Transcript G} (h : d.sid = some I) : I.1 = d.task := by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  have e : a.transcript.task = D.base.task := (task hI).symm.trans (task (hp.2.2.symm.trans hI))
  change D.base.afterCommit.task.receivers ≠ ∅ at new
  change i ∈ ((D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt).erase _ at hi
  change w.Parted D.base.afterCommit _ _ ∨ w.Parted D.base.afterCommit _ _ at par
  rw [base] at new hi par
  have := hB (e ▸ new) i (e ▸ (mem_erase.1 hi).2) (hp.1 ▸ (mem_erase.1 hi).1)
  simp only [World.Parted, World.peerRun, rid, hp.1] at this
  exact par.elim this.1 this.2

theorem aff_total (hG : G.Ok) {f L : OutputShares → Vals} (h : Aff f L) {ρ : ℕ} (ne : (G.members ρ).Nonempty) {E : Party G → OutputShares} {c : ℕ → Vals}
    (hc : ∀ j ∈ G.members ρ \ G.corrupt, f (E j) = curve (G.f ρ) c (G.point j)) : f (secretOf (G.members ρ) (G.f ρ) E) = c 0 := by
  have sub := least_subset (G := G) (G.members ρ) (G.f ρ)
  have inj : Set.InjOn G.point (lowest G (G.members ρ) (G.f ρ) : Set (Party G)) := (point_injOn hG ρ).mono fun _ h => (mem_sdiff.1 (sub h)).1
  have card := (card_least (honest_on hG ne)).ge
  have thr (c : ℕ → Vals) := (through_curve inj (fun j _ => (point_le hG j).2) card c 0).trans (curve_at_zero _ c)
  have one := thr fun k => 0 + if k = 0 then f 0 else 0
  simp only [if_true, zero_add] at one
  rw [← thr c, h.2, ← one]
  show L (∑ j ∈ lowest G (G.members ρ) (G.f ρ), MoulinMajority.weight G.point _ j 0 • E j) + _ = _
  rw [show L _ = _ from map_sum (h.1.mk' L) _ _, through, through, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← hc j (sub hj), h.2 (E j), smul_add]
  refine congrArg₂ _ (h.1.map_smul ..) ?_
  simp [curve]
theorem keyTagged_congr (r : Vals) {o o' : OutputShares} (h : ∀ y, y ≠ Output.pad → y ≠ Output.wideMask → o y = o' y) : keyTagged r o = keyTagged r o' := by
  have : keyWithMasks o = keyWithMasks o' := by rw [keyWithMasks, keyWithMasks, h .key nofun nofun, h .tieMask nofun nofun, h .macKeys nofun nofun]
  rw [keyTagged, keyTagged, this]
theorem cut_record (o : OutputShares) : cut (5912, 2608) (C.record d o) = C.record d o := by
  unfold Crowd.record; cases C.t <;> exact cut_cut ..

variable (enters : Enters) (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Bad s Γ w ds) (hC : C ∈ crowds s w ds) (h : Wrote g s C x d)
include enters hG good hC h
theorem unstuck : ¬ Γ.stuck C.no := fun st => by
  have H := good.hides C hC
  rw [if_pos (show Tests C from h.plain)] at H
  obtain ⟨j, hj, bar⟩ := H.stuck st
  obtain ⟨b, hb, no, rfl⟩ := run_of good.well.tidy hC h.plain h.reached h.two hj
  exact unbarred enters hG good.well hC hb no bar
include un
theorem fitted : ∃ c, ∀ j ∈ C.t.testers \ G.corrupt, C.record d (C.E j) = curve (C.t.degree true) c (G.point j) := by
  have T := good.well.tidy
  rcases m : C.t with ρ | _ | ⟨S, k, ρ⟩
  · obtain ⟨c, hc⟩ := good.well.fit C hC (by rw [m])
    refine ⟨_, fun j hj => ((congrFun (record_make m) _).trans (keyTagged_congr _ fun y h1 h2 => ?_)).trans
      ((aff_keyTagged _).curve (G.f ρ) c (G.point j))⟩
    rw [curve_name, hc j (by rw [m]; rwa [testers_make] at hj) y h1 h2, m]; rfl
  · exact absurd (by rw [m]) h.plain
  have past {k : ℕ} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at d := h.last ▸ lag_less h1 h6
  have fit : Fitted G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) := by
    by_contra no
    refine un ⟨C, hC, unstuck enters hG good hC h, .inl ⟨h.plain, tag_at hG T hC h.plain h.reached (by decide) (past (by decide) (by decide)),
      fun τ _ _ => .inr ⟨by rw [m]; exact (m ▸ (crowd_facts T hC).1).2.2.2.2.2.ne_empty, no, ?_⟩⟩⟩
    obtain ⟨-, c, hc⟩ := h.reached.rows 3 (by decide) h.plain (past (by decide) (by decide))
    refine ⟨fun k => skip (16, 32) (c k), fun j hj => ?_⟩
    have := congrArg (skipL (16, 32)) (hc j hj)
    rw [map_curve'] at this
    refine Eq.trans ?_ this
    show _ = skip (16, 32) (entryKey _ C.more C.r _)
    rw [entryKey_rest, Crowd.more, m]; rfl
  obtain ⟨c, hc⟩ := fit
  rw [← m]
  refine ⟨fun k => cut (5912, 2608) (c k) + if k = 0 then cut (5912, 2608) (C.rep d 1).sum else 0, fun j hj => ?_⟩
  have := congrArg (cutL (5912, 2608)) (hc j hj)
  rw [map_curve', cutL_apply, cut_cut, dealt] at this
  rw [record_hand m, curve_add_const, handShare, ← cutL_apply, map_add, cutL_apply, cutL_apply]
  exact congrArg (· + _) ((cut_cat ..).symm.trans this)
theorem clean : ∃ b, drew s C.keyNo 0 = some b ∧ cut (2944, 1280) b = b ∧ ∃ c, c 0 = b ∧
    ∀ j ∈ C.t.testers \ G.corrupt, C.record d (C.E j) = curve (C.t.degree true) c (G.point j) := by
  have T := good.well.tidy
  have past {k : ℕ} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at d := h.last ▸ lag_less h1 h6
  obtain ⟨τ, hτ, st⟩ := tag_at hG T hC h.plain h.reached (k := 5) (by decide) (past (by decide) (by decide))
  have five := good.noted.sent C hC h.plain τ hτ 5 (by decide) st
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (good.noted.based C hC h.plain five)
  obtain ⟨C₀, h₀, m₀, of⟩ := good.noted.made _ b hb
  have cb : cut (2944, 1280) b = b := by rw [(good.noted.base C₀ h₀ m₀ b (of ▸ hb)).2]; exact cut_cut ..
  obtain ⟨c, hc⟩ := fitted enters hG good un hC h
  refine ⟨b, hb, cb, c, ?_, hc⟩
  obtain ⟨e1, e2⟩ := test_congr (s := s) (rep_coined hG T hC h.plain h.reached (past (by decide) (by decide)))
  have e : errs s C d = 0 := by
    have nf : ¬ Fooled s C := fun f => un ⟨C, hC, unstuck enters hG good hC h, .inr f⟩
    simp only [Fooled, e1, e2, h.passed, five, Prod.fst_zero, Prod.snd_zero, and_true, true_and, not_or, Dirty4, Dirty8, not_exists,
      not_not] at nf
    exact funext fun k => Prod.ext (nf.1 k) (nf.2 k)
  have tot : C.record d C.totT = b := by
    have := congrArg (cutL (5912, 2608)) e
    rw [map_zero, cutL_apply, errs, errors, cut_cat, first, hb, Option.getD_some, ← cutL_apply, map_sub, cutL_apply, cutL_apply,
      cut_record, sub_eq_zero] at this
    rw [this, ← cb, cut_cut]; rfl
  obtain ⟨ρ, t, f, ne⟩ := testers_on (crowd_facts T hC).1 h.plain
  rw [← tot, Crowd.totT, t, f]
  rw [t, f] at hc
  have aff : ∃ L, Aff (C.record d) L := by
    unfold Crowd.record; split
    exacts [⟨_, aff_handHeld _⟩, ⟨_, aff_keyTagged _⟩]
  exact (aff_total hG aff.choose_spec ne hc).symm
end MoulinHelped.Adaptive.Tags
