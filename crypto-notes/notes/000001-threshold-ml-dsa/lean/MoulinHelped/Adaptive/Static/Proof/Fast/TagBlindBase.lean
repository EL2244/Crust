-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagBlindBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalRow
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandFacts
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i j : Party G}
  {d d' : Transcript G} {cs : List (Crowd G)}

section
variable (e : C.rep d 1 = C.rep d' 1)
include e
theorem record_congr : C.record d = C.record d' := by rw [Crowd.record, e]; rfl
theorem sums_congr : C.sums d = C.sums d' := by rw [Crowd.sums, e]; rfl
theorem l_congr : C.l d = C.l d' := by rw [Crowd.l, record_congr e]; rfl
theorem y_congr : C.y d = C.y d' := by rw [Crowd.y, record_congr e, sums_congr e, l_congr e]; rfl
theorem z_congr : C.z d = C.z d' := by rw [Crowd.z, sums_congr e, y_congr e]; rfl
theorem first_congr : first s C d = first s C d' := by rw [first, record_congr e]; rfl
theorem errs_congr : errs s C d = errs s C d' := by rw [errs, record_congr e, first_congr e, sums_congr e]; rfl
end

theorem Tests.cases (h : Tests C) : (∃ ρ, C.t = .keygen ρ) ∨ ∃ S k ρ, C.t = .reshare S k ρ := by
  unfold Tests at h
  rcases e : C.t with ρ | _ | ⟨S, k, ρ⟩
  exacts [.inl ⟨ρ, rfl⟩, absurd (by rw [e]) h, .inr ⟨S, k, ρ, rfl⟩]
theorem new_make {ρ} (h : C.t = .keygen ρ) : C.t.receivers = ∅ := by rw [h]; rfl
theorem new_hand (ok : C.t.Ok) {S k ρ} (h : C.t = .reshare S k ρ) : C.t.receivers ≠ ∅ := by
  rw [h] at ok ⊢; exact ok.2.2.2.2.2.ne_empty
theorem testers_land (ok : C.t.Ok) (h : Tests C) : C.t.testers = G.members (land C.t) ∧ C.t.degree true = G.f (land C.t) := by
  rw [← stores_eq ok]; unfold Crowd.stores
  rcases h.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
theorem home_tester (ok : C.t.Ok) (h : Tests C) (hj : j ∈ C.t.testers) : G.committee j = land C.t :=
  (mem_filter.1 (show j ∈ G.members (land C.t) from (testers_land ok h).1 ▸ hj)).2
theorem lag_lt {k k' : ℕ} (h1 : 1 ≤ k) (h : k < k') : C.lag k < C.lag k' := by unfold Crowd.lag; split <;> omega

section
variable (hG : G.Ok) (T : s.Tidy g cs) (hC : C ∈ cs) (ht : Tests C) (re : s.Reached C i d)
include T hC ht re in
theorem tagged_at {k : ℕ} (hk : k ∈ Icc 2 6) (h : C.lag k < C.at d) (hj : j ∈ C.t.testers \ G.corrupt) :
    ∃ τ ∈ s.tags, τ.1 = j ∧ AtStep C τ.2.1 k := by
  obtain ⟨τ, hτ, e, e'⟩ := re.vouched _ h j (echo_lag (crowd_facts T hC).1 ht hk ▸ hj)
  exact ⟨τ, hτ, e, e' ▸ re.under.upto _, e' ▸ Crowd.at_upto h.le⟩
include hG T hC ht re
theorem some_tag {k : ℕ} (hk : k ∈ Icc 2 6) (h : C.lag k < C.at d) : ∃ τ ∈ s.tags, AtStep C τ.2.1 k := by
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG (crowd_facts T hC).1 ht))
  obtain ⟨τ, hτ, -, e⟩ := tagged_at T hC ht re hk h hj
  exact ⟨τ, hτ, e⟩
theorem rep_tag (h : C.lag 2 < C.at d) {τ : Tag G} (hτ : τ ∈ s.tags) (st : AtStep C τ.2.1 2) : C.rep τ.2.1 1 = C.rep d 1 := by
  have one := (lag_bounds (C := C) 2).1
  rcases Nat.lt_or_ge 1 (C.at τ.2.1) with c | c
  · exact sum_eq hG T hC ht (tag_under T hC hτ st.1).1 c re (by omega)
  · exact sum_tagged T hC ht re (by omega) ⟨τ, hτ, rfl, rfl⟩ st.1 (by have := st.2; omega)
theorem rep_coin (h : C.lag 2 < C.at d) : C.rep (coinDigest s C) 1 = C.rep d 1 := by
  unfold coinDigest
  cases e : s.tags.find? fun τ => AtStep C τ.2.1 2 with
  | none =>
    obtain ⟨τ, hτ, st⟩ := some_tag hG T hC ht re (k := 2) (by decide) h
    exact absurd (decide_eq_true st) (List.find?_eq_none.1 e τ hτ)
  | some τ => exact rep_tag hG T hC ht re h (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
end

variable (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds)
include good hC
theorem Good.ok : C.t.Ok := (crowd_facts good.well.tidy hC).1
theorem Good.at : (crowds s w ds)[C.no]? = some C := crowd_index good.well.tidy hC
theorem Good.hid (ht : Tests C) : Hides s C Γ w := by have := good.hides C hC; rwa [if_pos ht] at this
theorem Good.no_lt : C.no < G.maxRuns := by
  have := (List.getElem?_eq_some_iff.1 (good.at hC)).1
  exact this.trans_le (List.length_mapIdx.trans_le good.len)
theorem Good.task : lump (taskAt w C.no) = lump C.t := by
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 hC
  obtain ⟨y, hy, -, ty⟩ := owes_get good.well.owes hD
  have : taskAt w n = D.base.task := by
    rw [virt, Gap.world, List.getElem?_mapIdx] at hy
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [taskAt, hy']; exact ty
  show lump (taskAt w n) = lump D.base.afterCommit.task
  rw [this, Transcript.after_t]
  rcases D.base.task with _ | ⟨S, key, K, _ | k, x, y⟩ | _
  all_goals first | rfl | (funext ε j; simp [lump, Task.afterCommit])
theorem Good.unbarred (enters : Enters) (hG : G.Ok) {τ : Tag G} (hτ : τ ∈ s.tags) (u : C.Under τ.2.1) : ¬ Barred C.base w τ.1 := by
  rintro ⟨hn, k, hk, p⟩
  obtain ⟨-, -, a, ha, na, sa, -⟩ := tag_under good.well.tidy hC hτ u
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 hC
  obtain ⟨b, hb, kept⟩ := good.well.entered a ha D (by rw [na]; exact hD)
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 kept
  have mem := List.mem_of_find?_eq_some hb
  have pr := List.find?_some hb
  simp only [decide_eq_true_eq] at pr
  obtain ⟨y, hy, rid, -⟩ := owes_get good.well.owes hD
  obtain ⟨no, D', v, hD', hv, -, -, up, -, part⟩ := enters G _ ds b κ y.1 hG good.well.sane good.well.owes mem hκ (pr.2.2.trans rid)
  have same : no = n := by
    have nd := good.well.sane.passed.1
    have h1 : ((virt w s).committed.map (·.1))[no]? = some y.1 := by rw [List.getElem?_map, hv]; rfl
    have h2 : ((virt w s).committed.map (·.1))[n]? = some y.1 := by rw [List.getElem?_map, hy]; rfl
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h2
    exact nd.getElem_inj_iff.1 (e1.trans e2.symm)
  subst same
  obtain rfl := Option.some.inj (hD.symm.trans hD')
  have tb : b.transcript.task = D.base.task := (congrArg Transcript.task up :)
  have plain : D.base.afterCommit = D.base := by
    change D.base.afterCommit.task.receivers ≠ ∅ at hn
    refine Transcript.after_plain ?_
    rw [Transcript.after_t] at hn
    rcases e : D.base.task with _ | ⟨S, key, K, _ | k, x, y⟩ | _ <;> rw [e] at hn <;> first | rfl | exact absurd rfl hn
  change D.base.afterCommit.task.receivers ≠ ∅ at hn
  change k ∈ ((D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt).erase τ.1 at hk
  change w.Parted D.base.afterCommit τ.1 k ∨ w.Parted D.base.afterCommit k τ.1 at p
  rw [plain] at hn hk p
  have := part (tb ▸ hn) k (tb ▸ mem_of_mem_erase hk) (by rw [pr.1, sa]; exact ne_of_mem_erase hk)
  rw [pr.1, sa] at this
  exact p.elim this.1 this.2
variable (hG : G.Ok) (ht : Tests C) (re : s.Reached C i d)
include hG ht re
theorem Good.unstuck (enters : Enters) (h : C.lag 2 < C.at d) : ¬ Γ.stuck C.no := fun x => by
  obtain ⟨j, hj, b⟩ := (good.hid hC ht).stuck x
  obtain ⟨τ, hτ, rfl, st⟩ := tagged_at good.well.tidy hC ht re (k := 2) (by decide) h hj
  exact good.unbarred hC enters hG hτ st.1 b
theorem Good.sent {k : ℕ} (hk : k ∈ Icc 3 5) (h : C.lag k < C.at d) : (drew s C.no k).isSome := by
  obtain ⟨τ, hτ, st⟩ := some_tag hG good.well.tidy hC ht re (Icc_subset_Icc (by decide) (by decide) hk) h
  exact good.noted.sent C hC ht τ hτ k hk st
theorem Good.unrooted (enters : Enters) (nb : ¬ Bad s Γ w ds) (h : C.lag 2 < C.at d) : ¬ RootAt s C d := fun x =>
  nb ⟨C, hC, good.unstuck hC hG ht re enters h, .inl ⟨ht, some_tag hG good.well.tidy hC ht re (by decide) h, fun τ hτ st => by
    rw [RootAt, errs_congr (rep_tag hG good.well.tidy hC ht re h hτ st)]; exact x⟩⟩
theorem Good.fit (enters : Enters) (nb : ¬ Bad s Γ w ds) (h : C.lag 3 < C.at d) : Fit C := by
  refine (Classical.em _).imp id fun hn => not_not.1 fun nf => good.unrooted hC hG ht re enters nb ((lag_lt (by decide) (by decide)).trans h)
    (.inr ⟨hn, nf, ?_⟩)
  obtain ⟨-, c, hc⟩ := re.rows 3 (by decide) ht h
  refine ⟨fun k => skip (16, 32) (c k), fun j hj => ?_⟩
  have := congrArg (skip (16, 32)) (hc j hj)
  rw [show C.entry d 3 = entryKey (C.record d) C.more C.r from rfl, entryKey_rest] at this
  refine Eq.trans ?_ (this.trans (map_curve' (skipL _) ..))
  rcases ht.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩
  · exact absurd (new_make e) hn
  · rw [Crowd.more, e]; rfl
theorem Good.first_make {ρ} (m : C.t = .keygen ρ) (h : C.lag 2 < C.at d) : first s C d = cut (2944, 1280) (C.record d C.totT) := by
  unfold first
  cases e : drew s C.keyNo 0 with
  | none => rfl
  | some v =>
    rw [Crowd.keyNo, m] at e
    exact ((good.noted.base C hC (by rw [m]) v e).2.trans (by rw [record_congr (rep_coin hG good.well.tidy hC ht re h)]) :)
omit hG ht re hC
theorem Good.cut_first : cut (2944, 1280) (first s C d) = first s C d := by
  unfold first
  cases e : drew s C.keyNo 0 with
  | none => exact cut_cut ..
  | some v =>
    obtain ⟨C₀, h₀, m, o⟩ := good.noted.made _ v e
    rw [Option.getD_some, (good.noted.base C₀ h₀ m v (o ▸ e)).2]; exact cut_cut ..
include hC
theorem Good.drawn {k v} (hk : k ≠ 0) (h : drew s C.no k = some v) : k ∈ Icc 3 5 ∧ Tests C ∧ ∃ i d, s.Reached C i d ∧ AtStep C d k ∧
    ∃ u, v = Tags.noted (C.t.receivers ≠ ∅) k C.r (errs s C d) u := by
  obtain ⟨h1, C', hC', rest⟩ := (good.noted.drawn _ _ _ h).resolve_left hk
  obtain rfl := Option.some.inj ((good.at hC).symm.trans hC')
  exact ⟨h1, rest⟩
theorem Good.undrawn {k n : ℕ} (hk : k ≠ 0) (hj : j ∈ C.t.testers \ G.corrupt) (hn : n ≤ C.lag (k - 1))
    (fresh : ∀ τ ∈ s.tags, τ.1 = j → C.Under τ.2.1 → C.at τ.2.1 < n) : drew s C.no k = none := by
  cases e : drew s C.no k with
  | none => rfl
  | some v =>
    obtain ⟨h1, ht, i, d, re, st, -⟩ := good.drawn hC hk e
    have := mem_Icc.1 h1
    obtain ⟨τ, hτ, e1, e2⟩ := tagged_at good.well.tidy hC ht re (k := k - 1) (mem_Icc.2 (by omega))
      (st.2 ▸ lag_lt (by omega) (by omega)) hj
    have := fresh τ hτ e1 e2.1
    have := e2.2
    omega
theorem Good.before (hG : G.Ok) {k : ℕ} (hk : k = 3 ∨ k = 4) (h : drew s C.no k = none) : drew s C.no (k + 1) = none := by
  cases e : drew s C.no (k + 1) with
  | none => rfl
  | some v =>
    obtain ⟨-, ht, i, d, re, st, -⟩ := good.drawn hC (by omega) e
    have := good.sent hC hG ht re (k := k) (mem_Icc.2 (by omega)) (st.2 ▸ lag_lt (by omega) (by omega))
    rw [h] at this; cases this

omit good hC in
theorem element_picked (hand : Prop) (k : ℕ) (e u : Vals) {n : ℕ} (hn : n < 8) : element (picked hand k e u) n =
    let p := if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k
    (if p ∧ (k = 5 → Dirty4 e) then (element u n).1 else 0, if p ∧ (k = 5 → Dirty8 e) then (element u n).2 else 0) := by
  rw [picked, only_eq, element_row _ hn]
  congr
omit good hC in
theorem noted_off (hand : Prop) {k : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5) (r : Elt) (e u : Vals) {n : ℕ} (h8 : n < 8)
    (hn : n = 6 → ¬ hand) (h : if k = 3 then 2 ≤ n else n ≠ k) : element (noted hand k r e u) n = 0 := by
  by_cases c : n = 6
  · subst c; exact (element_noted r hand hk e u (n := 0) (by decide)).2 (hn rfl)
  · rw [(element_noted r hand hk e u c).1, element_picked _ _ _ _ h8]
    rcases hk with rfl | rfl | rfl <;> simp at h ⊢ <;> omega
theorem Good.part_off {k : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5) {n : ℕ} (h8 : n < 8) (hn : n = 6 → C.t.receivers = ∅)
    (h : if k = 3 then 2 ≤ n else n ≠ k) : element ((drew s C.no k).getD 0) n = 0 := by
  cases e : drew s C.no k with
  | none => exact element_zero n
  | some v =>
    obtain ⟨-, -, i, d, -, -, u, rfl⟩ := good.drawn hC (by omega) e
    exact noted_off _ hk _ _ _ h8 (fun c => not_not.2 (hn c)) h
theorem Good.notes_off {n : ℕ} (h : n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 6 ∧ C.t.receivers = ∅) : element (notes s C.no) n = 0 := by
  have h6 : n = 6 → C.t.receivers = ∅ := fun c => by rcases h with h | h | h | h <;> first | omega | exact h.2
  rw [notes, element_add, element_add, good.part_off hC (k := 3) (by decide) (by omega) h6 (by simp; omega),
    good.part_off hC (k := 4) (by decide) (by omega) h6 (by simp; omega),
    good.part_off hC (k := 5) (by decide) (by omega) h6 (by simp; omega), add_zero, add_zero]
theorem Good.notes_five (h : drew s C.no 5 = none) : element (notes s C.no) 5 = 0 := by
  rw [notes, element_add, element_add, good.part_off hC (k := 3) (by decide) (n := 5) (by omega) (by omega) (by simp),
    good.part_off hC (k := 4) (by decide) (n := 5) (by omega) (by omega) (by simp), h, Option.getD_none, element_zero, add_zero, add_zero]
theorem Good.cut_notes : cut (64, 128) (notes s C.no) = notes s C.no := by
  have p {k : ℕ} (hk : k ≠ 0) : cut (64, 128) ((drew s C.no k).getD 0) = (drew s C.no k).getD 0 := by
    cases e : drew s C.no k with
    | none => exact map_zero (cutL _)
    | some v => obtain ⟨-, -, i, d, -, -, u, rfl⟩ := good.drawn hC hk e; exact cut_noted ..
  rw [notes, ← cutL_apply, map_add, map_add, cutL_apply, cutL_apply, cutL_apply, p (by decide), p (by decide), p (by decide)]
theorem Good.coin_off (ht : Tests C) : element (notes s C.no) C.coinAt = 0 := by
  refine good.notes_off hC ?_
  rcases ht.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩
  · exact .inr (.inr (.inr ⟨by rw [Crowd.coinAt, e], new_make e⟩))
  · exact .inr (.inr (.inl (by rw [Crowd.coinAt, e])))
end MoulinHelped.Adaptive.Tags
