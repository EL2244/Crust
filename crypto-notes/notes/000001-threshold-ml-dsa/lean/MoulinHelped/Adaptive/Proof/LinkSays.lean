import MoulinHelped.Adaptive.Proof.LinkOldSays
/-! # Messages and stored shares of key generation and resharing, with real tags on both sides -/
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Elt)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d : Transcript G}

section
variable {X σ : Vals} {c : Twin} {o o' : OutputShares} {r tk : Elt} {x : OutputShares → Vals} (ht : o' .tagTest = c • σ)
include ht
theorem last_less {u : Vals} {y : Elt} (h : y * element σ 3 + element σ 5 = 0) : entryTest u y (o - o') = entryTest u y o := by
  simp only [entryTest, UpTag.test_less ht 3, UpTag.test_less ht 5]
  exact congrArg narrow (by linear_combination (-up c) * h)
variable (hx : x (o - o') = x o - c • X)
include hx
theorem key_less {mo : Elt → OutputShares → Vals} (hk : tagKey X = 0) (h0 : element σ 0 = 0) (h1 : element σ 1 = combineBy r (shareBlock X))
    (hm : mo r (o - o') = mo r o) : entryKey x mo r (o - o') = entryKey x mo r o := by
  have e : combineBy r (shareBlock (x o - c • X)) = combineBy r (shareBlock (x o)) - up c * combineBy r (shareBlock X) := by
    rw [← weighedBy_mul, ← weighedBy_sub]; exact congrArg _ (funext fun b => by rw [recordAt_sub, recordAt_smul])
  rw [entryKey, entryKey, hx, hm, UpTag.test_same ht h0, UpTag.test_less ht, h1, e, tagKey_sub, tagKey_smul, hk, mul_zero, sub_zero,
    sub_sub_sub_cancel_right]
theorem gap_less {u v : Vals} (h0 : element σ 0 = 0) (hX : combineBy r (tagAt X) = tk * element σ 1)
    (h4 : element v 0 * element σ 1 + element σ 2 - tk * element σ 1 - element σ 4 = 0) : entryGap x u r v (o - o') = entryGap x u r v o := by
  have e : combineBy r (tagAt (x o - c • X)) = combineBy r (tagAt (x o)) - up c * (tk * element σ 1) := by
    rw [← hX, ← weighedBy_mul, ← weighedBy_sub]; exact congrArg _ (funext fun b => by rw [tagAt_sub, tagAt_smul])
  simp only [entryGap, hx, e, UpTag.test_same ht h0, UpTag.test_less ht 1, UpTag.test_less ht 2, UpTag.test_less ht 4]
  exact congrArg narrow (by linear_combination (-up c) * h4)
end
theorem handSum_wide (t : Task G) (i : Party G) (ρ : ℕ) (o : OutputShares) (u : Vals) :
    handSum t i ρ (o + Pi.single .wideMask u) = handSum t i ρ o := by
  have e (x : Output) (h : x ≠ .wideMask) : (o + Pi.single .wideMask u : OutputShares) x = o x := by simp [h]
  simp only [handSum, triples, e .key nofun, e .pad nofun, e .tagTest nofun]
theorem y_same {d' : Transcript G} (e : C.rep d 1 = C.rep d' 1) : C.y d = C.y d' := by simp only [Crowd.y, Crowd.l, Crowd.record, Crowd.sums, e]

variable (hG : G.Ok) (W : Well w g s ds)
include hG W
/-- A party that has passed the commit point holds equal keys with all others. -/
theorem not_barred (en : w.Entered d j) : ¬ Tags.Barred d w j := fun ⟨new, _, hi, pt⟩ =>
  let h := unparted enters_holds hG W new en (mem_of_mem_erase hi) (ne_of_mem_erase hi); pt.elim h.1 h.2
variable (hC : (w.crowds ds)[C.no]? = some C)
include hC
/-- In a resharing that has come past the coin, all honest new parties have passed the commit point. -/
theorem not_stuck (re : s.Reached C i d) (h : C.lag 2 < C.at d) : ¬ Stuck w C := fun ⟨j, hj, b⟩ => by
  have new : C.t.receivers ≠ ∅ := b.1
  have hb : ¬ C.t matches .batch .. := by revert new; cases C.t <;> simp [Task.receivers]
  exact not_barred hG W (W.entered_of_tag hC (UpTag.tagged_past hb (by decide) re h (Task.testers_new new ▸ hj)) (re.under.upto _) new) b
variable [Side] (J : Joined g w s ds p γ l)
include J
theorem timed_of (re : s.Reached C i d) (h : C.t matches .reshare .. → C.at d = C.lag 4 → Side.pin C.no = none) : Timed C d := by
  intro hand four
  rcases four.eq_or_lt with e | lt
  · exact h hand e.symm
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, C.t = .reshare S key ρ := by revert hand; cases C.t <;> simp
  have hb : ¬ C.t matches .batch .. := by simp [ht]
  obtain ⟨σ, -, -, H⟩ := (J.hand hC ht).test
  replace H := (H.resolve_left (not_stuck hG W hC re (((UpTag.lag_lt le_rfl).2 (by decide)).trans lt))).2.2.2.2
  rcases e : Side.pin C.no with _ | δ
  · rfl
  rw [e] at H
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (UpTag.testers_count hG (W.tidy.ok hC) hb))
  have := H.early j _ (UpTag.tagged_past hb (by decide) re lt hj) (re.under.upto _)
  rw [Crowd.at_upto lt.le] at this
  exact absurd this (lt_irrefl _)
/-- What the gap of an honest party does to its record and to the values of the tag test. -/
theorem test_gap (hb : ¬ C.t matches .batch ..) (re : s.Reached C i d) (hi : i ∈ C.t.testers) : let c := vanishing (UpTag.land C.t) i
    ∃ σ, γ C.no i .tagTest = c • σ ∧ element σ C.coinAt = 0 ∧ (C.lag 2 < C.at d → UpTag.recLin C d (γ C.no i) = c • fullKey l C.keyNo ∧
      element σ 0 = 0 ∧ element σ 1 = combineBy C.r (shareBlock (boxKey l C.keyNo)) ∧ (∀ o, C.more C.r (o - γ C.no i) = C.more C.r o) ∧
      (Timed C d → C.lag 4 ≤ C.at d → element (C.l d) 0 * element σ 1 + element σ 2 - Side.tk C.keyNo * element σ 1 - element σ 4 = 0 ∧
        C.y d * element σ 3 + element σ 5 = 0)) := by
  have ok := W.tidy.ok hC
  rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩
  · have H := J.make hC ht
    obtain ⟨σ, h, z, h1, h2⟩ := H.test
    have home : C.t.committee = ρ := by rw [ht]; rfl
    have no : C.keyNo = C.of := by simp only [Crowd.keyNo, ht]
    have tot : C.totT = C.tot := by simp only [Crowd.totT, Crowd.tot, ht]; rfl
    refine ⟨σ, home ▸ h i, by simp only [Crowd.coinAt, ht]; exact z 6 (by simp), fun _ => ⟨?_, z 0 (by simp), no ▸ h1,
      fun o => by simp only [Crowd.more, ht]; rfl, fun _ _ => ⟨?_, by rw [z 3 (by simp), z 5 (by simp), mul_zero, add_zero]⟩⟩⟩
    · have k : tagKey (keyWithMasks (γ C.no i)) = 0 := by
        rw [← (parts_cut _).2.1, H.store i, tagKey_smul, fullKey, key_tagsOn (cut_boxKey ..), mul_zero]
      simp only [UpTag.recLin, ht, keyTaggedLin, k, mul_zero, byCoef_zero, cat_zero, add_zero]
      rw [H.store i, home, no]; rfl
    · have k : tagKey (C.record d C.totT) = Side.tk C.of := by
        simp only [Crowd.record, ht]; rw [(keyTagged_parts ..).2.1, tot, H.lift.2]
      rw [Crowd.l, entryKey_zero, k, h2, no, z 4 (by simp), Crowd.test]; ring
  · exact absurd (by rw [ht]) hb
  · have new := new_of_hand ok ht
    have hi' : i ∈ C.t.receivers \ G.corrupt := mem_sdiff.2 ⟨Task.testers_new new ▸ hi, (mem_sdiff.1 re.seat).2⟩
    obtain ⟨σ, h, z, H⟩ := (J.hand hC ht).test
    have no : C.keyNo = key.keyNo := by simp only [Crowd.keyNo, ht]
    refine ⟨σ, h i hi', by simp only [Crowd.coinAt, ht]; exact z, fun past => ?_⟩
    obtain ⟨hm, h0, h1, row, H⟩ := H.resolve_left (not_stuck hG W hC re past)
    refine ⟨by simp only [UpTag.recLin, ht]; exact no ▸ hm i hi', h0, no ▸ h1,
      fun o => by simp only [Crowd.more, ht]; exact UpTag.fit_less (h i hi') (hm i hi') row, fun tm four => ?_⟩
    rw [tm (by rw [ht]) four] at H
    obtain ⟨j, d', re', a4, H⟩ := H
    have e := UpTag.sum_same hG W.tidy hC hb re' re (a4 ▸ (UpTag.lag_lt le_rfl).2 (by decide)) past
    rwa [UpTag.l_same e, y_same e, ← no] at H
omit hG W hC J [Side]

theorem saysTags : SaysTags := by
  intro _ G g w s ds p γ l C i d hG W J hC re en hb _ tm f k o ho hf
  have h : C.Does g i d (.send f k) ((C.flow g i d).asks g) := hf ▸ C.does g i d
  have ok := W.tidy.ok hC
  generalize (C.flow g i d).asks g = a at h
  cases h with
  | key0 ht h0 =>
    obtain ⟨u, rfl⟩ := ho h0
    refine congrArg (fun v => ({ sum := v } : Message G)) ?_
    rw [add_sub_right_comm, UpTag.keySum_wide, UpTag.keySum_wide, (J.make hC ht).sums i (old_of_reached re (by rw [ht]; rfl))]
  | key1 ht => exact UpTag.list_congr fun _ => (Lin.name .seedCoin).less ((J.make hC ht).om i) o
  | key2 ht => simp only [spreadSent, ((lin_tzPoints _).cut _).less ((J.make hC ht).tz i) o]
  | key3 ht => exact UpTag.list_congr fun _ => by rw [(lin_keyMore _).less ((J.make hC ht).more i) o]
  | @tag n _ hn ha =>
    refine UpTag.list_congr fun hi => ?_
    obtain ⟨σ, ht, coin, H⟩ := test_gap hG W hC J hb re hi
    replace H (h : 2 < n) := H (ha ▸ (UpTag.lag_lt le_rfl).2 h)
    have hx (h : 2 < n) := ((UpTag.aff_record C d).sub o _).trans (congrArg _ (H h).1)
    obtain rfl | rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by have := mem_Icc.1 hn; omega
    · exact UpTag.coin_less ht coin
    · obtain ⟨-, h0, h1, hm, -⟩ := H (by decide)
      exact key_less ht (hx (by decide)) (key_tagsOn (cut_boxKey ..)) h0 (by rw [fullKey, block_tagsOn]; exact h1) (hm o)
    · obtain ⟨-, h0, h1, -, h4⟩ := H (by decide)
      exact gap_less ht (hx (by decide)) h0 (by rw [fullKey, tags_tagsOn (cut_boxKey ..), h1]) (h4 tm ha.ge).1
    · exact last_less ht ((H (by decide)).2.2.2.2 tm (ha ▸ ((UpTag.lag_lt (by decide)).2 (by decide)).le)).2
  | store => rfl
  | @hand0 S key ρ ht h0 =>
    have K := J.hand hC ht
    have free := not_barred hG W (en (new_of_hand ok ht))
    have hs := mem_sdiff.1 re.seat
    refine congrArg (fun v => ({ sum := v } : Message G)) ?_
    by_cases hi : i ∈ C.t.parties
    · unfold handSum
      rw [if_pos hi, if_pos hi]
      exact (Lin.cut (5912, 2608) (((Lin.name .key).times _).plus (.name .pad))).less ((K.olds i (mem_sdiff.2 ⟨hi, hs.2⟩)).resolve_left free) o
    · obtain ⟨u, rfl⟩ := ho h0
      rw [add_sub_right_comm, handSum_wide, handSum_wide,
        (K.news i (mem_sdiff.2 ⟨(mem_union.1 hs.1).resolve_left hi, hs.2⟩)).resolve_left free]
  | load0 ht | load1 ht | wave3 ht | wave4 ht | wave5 ht | wave6 ht | wave7 ht | wave8 ht => exact absurd (by rw [ht]) hb
theorem stores : Stores := by
  intro _ G g w s ds p γ l C i d hG W J hC re _ key share o hs
  have h := C.does g i d
  generalize (C.flow g i d).head g = q, (C.flow g i d).asks g = a at h hs
  cases h
  case fail h' => exact absurd (h' _ hs) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, Ask.store.injEq] at hs
  rename_i hb ha _
  obtain ⟨rfl, rfl⟩ := hs
  have past : C.lag 2 < C.at d := ha ▸ (UpTag.lag_lt le_rfl).2 (by decide)
  obtain ⟨σ, -, -, H⟩ := test_gap hG W hC J hb re (re.rows 2 (by decide) hb past).1
  rw [(UpTag.aff_record C d).sub, (H past).1]
  unfold Crowd.writes Crowd.keyNo
  rcases e : C.t with _ | _ | _
  · simp only [Crowd.made, e]; rfl
  · exact absurd (by rw [e]) hb
  · rfl
theorem says_holds : Says := says_of saysTags
end MoulinHelped.Adaptive.Link
