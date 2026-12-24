-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpTagSays`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagAlg
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpTag
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i i' j : Party G} {d d' : Transcript G} {t : Task G} {cs : List (Crowd G)} {k : ℕ}

abbrev Tests (t : Task G) : Prop := ¬ t matches .batch ..
def land : Task G → ℕ | .reshare _ _ ρ => ρ | t => t.committee
theorem testers_eq (ok : t.Ok) (hb : Tests t) : t.testers = G.members (land t) ∧ t.degree true = G.f (land t) := by
  rcases t with ρ | _ | ⟨S, key, ρ⟩
  · exact ⟨if_pos rfl, rfl⟩
  · exact absurd rfl hb
  · exact ⟨if_neg (new_of_hand ok rfl), rfl⟩
theorem home_of (ok : t.Ok) (hb : Tests t) (hj : j ∈ t.testers) : G.committee j = land t :=
  (mem_filter.1 ((testers_eq ok hb).1 ▸ hj : j ∈ G.members (land t))).2
theorem testers_count (hG : G.Ok) (ok : t.Ok) (hb : Tests t) : G.f (land t) + 1 ≤ #(t.testers \ G.corrupt) := by
  have ne : (G.members (land t)).Nonempty := by
    rcases t with ρ | _ | ⟨S, key, ρ⟩
    exacts [ok.2.1, absurd rfl hb, ok.2.2.2.2.2]
  have := (hG.2 _).2.2.resolve_left ne.ne_empty
  rw [(testers_eq ok hb).1]
  exact honest_count hG subset_rfl ((le_max_right _ _).trans this.2.1)
theorem tester_seat (hj : j ∈ t.testers) : j ∈ t.parties ∪ t.receivers := by
  unfold Task.testers at hj; split_ifs at hj
  exacts [mem_union_left _ hj, mem_union_right _ hj]
theorem echo_lag (hb : ¬ C.t matches .batch ..) (hk : k ∈ Icc 2 5) : C.echo (C.lag k) = C.t.testers := by
  have := mem_Icc.1 hk
  unfold Crowd.echo Crowd.lag
  rcases ht : C.t with ρ | _ | _ <;> rw [ht] at hb
  · exact (if_pos (show 1 ≤ k + 2 ∧ k + 2 ≤ 8 by omega)).trans (if_pos rfl).symm
  · exact absurd rfl hb
  · exact if_pos (show 1 ≤ k - 1 ∧ k - 1 ≤ 4 by omega)
theorem lag_pos (hk : 2 ≤ k) : 1 ≤ C.lag k := by unfold Crowd.lag; split <;> omega
theorem lag_lt {n : ℕ} (hk : 2 ≤ k) : C.lag k < C.lag n ↔ k < n := by unfold Crowd.lag; split <;> omega
theorem tagged_past (hb : ¬ C.t matches .batch ..) (hk : k ∈ Icc 2 5) (re : s.Reached C i d) (h : C.lag k < C.at d)
    (hj : j ∈ C.t.testers \ G.corrupt) : s.Tagged j (d.upto (C.len + C.lag k)) := re.vouched _ h j (echo_lag hb hk ▸ hj)
theorem sum_same (hG : G.Ok) (T : s.Tidy g cs) (hC : cs[C.no]? = some C) (hb : ¬ C.t matches .batch ..) (re : s.Reached C i d)
    (re' : s.Reached C i' d') (h : C.lag 2 < C.at d) (h' : C.lag 2 < C.at d') : C.rep d 1 = C.rep d' 1 := by
  have ok := T.ok hC
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (testers_count hG ok hb))
  obtain ⟨a, ha, e, na, had⟩ := T.has_run hC (tagged_past hb (by decide) re h hj) (re.under.upto _)
  obtain ⟨b, hb', e', nb, had'⟩ := T.has_run hC (tagged_past hb (by decide) re' h' hj) (re'.under.upto _)
  obtain rfl := T.run_eq hC ha hb' (e.trans e'.symm) na nb (.inl ⟨Crowd.not_wave hb, Crowd.not_wave hb⟩)
  have eq := had.pre.eq had'.pre (by
    rw [(re.under.upto _).length, (re'.under.upto _).length, Crowd.at_upto h.le, Crowd.at_upto h'.le])
  have one := lag_pos (C := C) le_rfl
  rw [← Crowd.rep_pre (d.pre_upto (C.len + C.lag 2)) (by rw [Crowd.at_upto h.le]; exact one) le_rfl, eq,
    Crowd.rep_pre (d'.pre_upto _) (by rw [Crowd.at_upto h'.le]; exact one) le_rfl]
theorem l_same (e : C.rep d 1 = C.rep d' 1) : C.l d = C.l d' := by simp only [Crowd.l, Crowd.record, e]

theorem cut_boxKey (l : List KeyState) (of : ℕ) : cut (2944, 1280) (boxKey l of) = boxKey l of := by
  unfold boxKey
  cases l[of]? with
  | none => exact map_zero (cutL _)
  | some k => exact cut_cut ..
def recLin (C : Crowd G) (d : Transcript G) : OutputShares → Vals := match C.t with
  | .reshare .. => fun o => cut (5912, 2608) (o .keyMask) | _ => keyTaggedLin (C.rep d 1).sum
theorem aff_record (C : Crowd G) (d : Transcript G) : Aff (C.record d) (recLin C d) := by
  unfold Crowd.record recLin; cases C.t
  exacts [aff_keyTagged _, aff_keyTagged _, aff_handHeld _]
variable (enters : Enters) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C)
  (hb : ¬ C.t matches .batch ..)
include J hC hb in
theorem hides_test : ∃ σ, HidesTest s C (γ C.no) (boxKey l C.keyNo) σ := by
  unfold Crowd.keyNo
  rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩
  exacts [(J.make hC ht).test, absurd (by rw [ht]) hb, (J.hand hC ht).test]
include enters hG W J hC hb in
theorem rec_gap (re : s.Reached C i d) (h : C.lag 2 < C.at d) (hj : j ∈ C.t.testers) (d' : Transcript G) :
    recLin C d' (γ C.no j) = vanishing (G.committee j) j • boxKey l C.keyNo := by
  have ok := W.tidy.ok hC
  rw [home_of ok hb hj]
  have tag {j} := tagged_past (j := j) hb (by decide) re h
  unfold recLin Crowd.keyNo
  rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩
  · have H := J.make hC ht
    refine (keyLin_gap _ (H.guard j)).trans ((H.store j).trans ?_)
    rw [ht]; rfl
  · exact absurd (by rw [ht]) hb
  · have new := new_of_hand ok ht
    rw [Task.testers_new new] at hj tag
    rcases (J.hand hC ht).rest with ⟨a, ha, b, hb', pt, -⟩ | ⟨-, H⟩
    · refine absurd pt (unparted enters hG W new (W.entered_of_tag hC (tag hb') (re.under.upto _) new)
        (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 ha).1, (mem_sdiff.1 ha).2⟩) fun e => ?_).2
      exact disjoint_left.1 (disjoint_old_new ok) (mem_sdiff.1 ha).1 (e ▸ (mem_sdiff.1 hb').1)
    · exact H j hj

theorem keySum_wide (t : Task G) (i : Party G) (o : OutputShares) (u : Vals) :
    keySum t i (o + Pi.single .wideMask u) = keySum t i o - cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • u) 0) := by
  have e (x : Output) (h : x ≠ .wideMask) : (o + Pi.single .wideMask u : OutputShares) x = o x := by simp [h]
  have m : movedValues (o + Pi.single .wideMask u) = movedValues o := by unfold movedValues; rw [e .key nofun, e .tieMask nofun]
  have c : tagRelations (o + Pi.single .wideMask u) = tagRelations o := by
    simp only [tagRelations, keyWithMasks, triples, e .key nofun, e .tieMask nofun, e .macKeys nofun, e .tagTest nofun]
  rw [keySum, keySum, m, c, e .pad nofun, Pi.add_apply, Pi.single_eq_same, ← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_sub]
  refine congrArg _ (eq_sub_of_add_eq ?_)
  rw [add_right_comm, ← cat_add, ← smul_add, add_zero, sub_add_eq_sub_sub, sub_add_cancel]
theorem list_congr {a b : Finset (Party G)} {x : OutputShares → Vals} {st : Step} {o o' : OutputShares} (h : i ∈ a → x o' = x o) :
    (upList i a b x st).body o' = (upList i a b x st).body o := by
  simp only [upList]; split_ifs with e
  · rw [h e]
  · rfl
theorem says_tags (enters : Enters) : SaysTags := by
  intro G g w s ds p γ l C i d hG W J hC re en hb _ tm f k o ho hf
  have h : C.Does g i d (.send f k) ((C.flow g i d).asks g) := hf ▸ C.does g i d
  obtain ⟨t0, t3, tk⟩ := tm hb
  have ok := W.tidy.ok hC
  obtain ⟨σ, H⟩ := hides_test J hC hb
  generalize (C.flow g i d).asks g = a at h
  cases h with
  | key0 ht h0 =>
    obtain ⟨u, rfl⟩ := ho h0
    have hi := old_of_reached re (by rw [ht]; rfl)
    refine congrArg (fun v => ({ sum := v } : Message G)) ?_
    rw [add_sub_right_comm, keySum_wide, keySum_wide, (J.make hC ht).sums (t0 h0 ?_) i hi]
    rw [Task.testers_old (by rw [ht]; rfl)]; exact (mem_sdiff.1 hi).1
  | key1 ht => exact list_congr fun _ => (Lin.name .seedCoin).less ((J.make hC ht).om i) o
  | key2 ht => simp only [spreadSent, ((lin_tzPoints _).cut _).less ((J.make hC ht).tz i) o]
  | key3 ht => exact list_congr fun _ => by rw [(lin_keyMore _).less ((J.make hC ht).more i) o]
  | @tag n _ hn ha =>
    refine list_congr fun hi => ?_
    have ht := H.test i hi
    have calm (e) (h : e ∈ [0, 2, 3, 5, C.coinAt]) := H.calm e h
    have past (h : 2 < n) : C.lag 2 < C.at d := ha ▸ (lag_lt le_rfl).2 h
    have hx (h : 2 < n) (o) := ((aff_record C d).sub o _).trans (congrArg _ (rec_gap enters hG W J hC hb re (past h) hi d))
    obtain rfl | rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by have := mem_Icc.1 hn; omega
    · exact coin_less ht (calm _ (by simp))
    · obtain ⟨-, h1, h2⟩ := H.key (tk 3 (by decide) ha)
      refine key_less ht (cut_boxKey ..) (hx (by decide) o) (calm 0 (by simp)) h1 ?_
      replace h2 := h2 (t3 ha)
      have hm := rec_gap enters hG W J hC hb re (past (by decide)) hi d
      unfold Crowd.more at h2 ⊢; unfold recLin at hm
      rcases e : C.t with _ | _ | _ <;> rw [e] at h2 hm
      · rfl
      · rfl
      · exact fit_less ht hm (by simpa [handFit] using h2)
    · obtain ⟨j, d', re', ha', h4⟩ := H.gap (tk 4 (by decide) ha)
      rw [l_same (sum_same hG W.tidy hC hb re' re (ha' ▸ (lag_lt le_rfl).2 (by decide)) (past (by decide)))] at h4
      rw [Crowd.entry]; exact gap_less ht (cut_boxKey ..) (hx (by decide) o) (calm 0 (by simp)) (calm 2 (by simp)) h4
    · exact last_less ht (calm 3 (by simp)) (calm 5 (by simp))
  | store => rfl
  | @hand0 S key ρ ht h0 =>
    have K := J.hand hC ht
    have new := new_of_hand ok ht
    refine congrArg (fun v => ({ sum := v } : Message G)) ?_
    unfold handSum; split_ifs with hi
    · refine (Lin.cut (5912, 2608) (((Lin.name .key).times _).plus (.name .pad))).less ?_ o
      have hi' : i ∈ C.t.parties \ G.corrupt := mem_sdiff.2 ⟨hi, (mem_sdiff.1 re.seat).2⟩
      rcases K.rest with ⟨a, -, b, hb', pt, H⟩ | ⟨H, -⟩
      · refine H i hi' fun e => (unparted enters hG W new (en new) (i := b)
          (mem_sdiff.2 ⟨mem_union_right _ (mem_sdiff.1 hb').1, (mem_sdiff.1 hb').2⟩) fun e' => ?_).1 (e ▸ pt)
        exact disjoint_left.1 (disjoint_old_new ok) hi (e' ▸ (mem_sdiff.1 hb').1)
      · exact H i hi'
    · have hn : i ∈ C.t.receivers := (mem_union.1 (mem_sdiff.1 re.seat).1).resolve_left hi
      have pad : γ C.no i .pad = 0 := (K.pads i (mem_sdiff.2 ⟨hn, (mem_sdiff.1 re.seat).2⟩)).resolve_left fun ⟨b, hb', ne, pt⟩ =>
        (unparted enters hG W new (en new) (mem_sdiff.2 ⟨mem_union_right _ (mem_sdiff.1 hb').1, (mem_sdiff.1 hb').2⟩) ne).1 pt
      rw [triples_less (H.test i (Task.testers_new new ▸ hn)) fun e he => ?_, Pi.sub_apply, pad, sub_zero]
      have := H.early (t0 h0 (Task.testers_new new ▸ hn))
      interval_cases e
      exacts [H.calm _ (by simp), this.1, H.calm _ (by simp), H.calm _ (by simp), this.2, H.calm _ (by simp)]
  | load0 ht | load1 ht | wave3 ht | wave4 ht | wave5 ht | wave6 ht | wave7 ht | wave8 ht => exact absurd (by rw [ht]) hb
theorem stores_tags (enters : Enters) : Stores := by
  intro G g w s ds p γ l C i d hG W J hC re _ key share o hs
  have h := C.does g i d
  generalize (C.flow g i d).head g = q, (C.flow g i d).asks g = a at h hs
  cases h
  case fail h' => exact absurd (h' _ hs) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, Ask.store.injEq] at hs
  rename_i hb ha _
  obtain ⟨rfl, rfl⟩ := hs
  have past : C.lag 2 < C.at d := ha ▸ (lag_lt le_rfl).2 (by decide)
  have hi := (re.rows 2 (by decide) hb past).1
  rw [(aff_record C d).sub, rec_gap enters hG W J hC hb re past hi, home_of (W.tidy.ok hC) hb hi]
  unfold Crowd.writes Crowd.keyNo
  rcases e : C.t with _ | _ | _
  · simp only [Crowd.made, e]; rfl
  · exact absurd (by rw [e]) hb
  · rfl
end MoulinHelped.Adaptive.UpTag
