-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagBlind`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBlindBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpLaws
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalKey
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i j : Party G}
  {d : Transcript G} {n : Noise G} {o γ : OutputShares}

theorem lump_at (ht : Tests C) (hj : j ∈ C.t.testers) (ε : Vals) : lump C.t ε j .tagTest = vanishing (land C.t) j • ε := by
  rw [lump_test ht hj, Pi.single_eq_same]
theorem row_nil : row (fun _ => 0) = 0 := by
  have := row_add (fun _ => 0) fun _ => 0
  simp only [add_zero] at this; exact left_eq_add.1 this
theorem row_single_zero (k : ℕ) : row (Pi.single k 0) = 0 := by rw [Pi.single_zero]; exact row_nil
theorem cut_single {k : ℕ} (h : 6 ≤ k) (y : Elt) : cut (48, 96) (row (Pi.single k y)) = 0 := by
  funext i
  refine Prod.ext ?_ ?_ <;> simp only [cut, row_fst, row_snd] <;> split_ifs <;>
    first | rfl | (rw [Pi.single_eq_of_ne (by omega)]; simp)
theorem six_le : 6 ≤ C.coinAt ∧ C.coinAt < 8 := by unfold Crowd.coinAt; split <;> decide
theorem element_single {k m : ℕ} (h : m < 8) (ne : m ≠ k) (y : Elt) : element (row (Pi.single k y)) m = 0 := by
  rw [element_row _ h, Pi.single_eq_of_ne ne]
theorem row_less (y : ℕ → Elt) {N : Vals} (h : cut (64, 128) N = N) : row y - N = row fun k => y k - element N k := by
  rw [sub_eq_iff_eq_add]
  conv_rhs => rw [← h, ← row_element, row_element, h, ← h, ← row_element, ← row_add, row_element, h]
  exact row_congr fun k _ => (sub_add_cancel ..).symm

theorem firstSum_congr {o' : OutputShares} (h : ∀ y, y ≠ .tagTest → o' y = o y) (h' : cut (48, 96) (o' .tagTest) = cut (48, 96) (o .tagTest)) :
    firstSum C j o' = firstSum C j o := by
  have tr := triples_congr h'
  have held : keyWithMasks o' = keyWithMasks o := by simp only [keyWithMasks, h .key nofun, h .tieMask nofun, h .macKeys nofun]
  have mv : movedValues o' = movedValues o := by unfold movedValues; rw [h .key nofun, h .tieMask nofun]
  unfold firstSum; split_ifs
  · simp only [keySum, tagRelations, mv, held, tr, h .wideMask nofun, h .pad nofun]
  · simp only [handSum, tr, h .key nofun, h .pad nofun]
theorem record_test (h : ∀ y, y ≠ .tagTest → γ y = 0) : C.record d (o + γ) = C.record d o := by
  unfold Crowd.record; cases C.t
  case reshare => simp only [handShare, Pi.add_apply, h .keyMask nofun, add_zero]
  all_goals simp only [keyTagged, keyWithMasks, Pi.add_apply, h .key nofun, h .tieMask nofun, h .macKeys nofun, add_zero, Pi.zero_apply]
theorem early_gap (h : ∀ y ∈ [Output.seedCoin, .key, .quotient, .testBits, .tieMask], γ y = 0) (A : Mat) (W : Weights) :
    (o + γ) .seedCoin = o .seedCoin ∧ publicVectorShares A (o + γ) = publicVectorShares A o ∧ keyMore W (o + γ) = keyMore W o := by
  have e (y) (hy : y ∈ [Output.seedCoin, .key, .quotient, .testBits, .tieMask]) : (o + γ) y = o y := by rw [Pi.add_apply, h y hy, add_zero]
  refine ⟨e _ (by simp), ?_, ?_⟩
  · simp only [publicVectorShares, e .key (by simp), e .quotient (by simp)]
  · have mv : movedValues (o + γ) = movedValues o := by unfold movedValues; rw [e .key (by simp), e .tieMask (by simp)]
    rw [keyMore, keyMore, mv, e .testBits (by simp)]

theorem testRow_congr {x x' : Loc} (h0 : x 0 = x' 0) (h1 : x 1 = x' 1) (h2 : x 2 = x' 2) (h3 : x 3 = x' 3) {k : ℕ} (hk : k ≠ 6) :
    testRow C Γ x k = testRow C Γ x' k := by
  unfold testRow; split <;> first | exact absurd rfl hk | simp only [h0, h1, h2, h3]
theorem testRow_vec (x : Loc) {k : ℕ} (hk : k ≠ 6) : testRow C Γ ![x 0, x 1, x 2, x 3, 0, 0, 0, 0] k = testRow C Γ x k :=
  testRow_congr (x' := x) (by simp) (by simp) (by simp) (by simp) hk
theorem loc_three (h : (drew s C.no 3).isSome) : let x := loc s C Γ n; let N := element (notes s C.no)
    x 0 = x 6 + N 0 ∧ x 1 = C.r * x 7 + N 1 ∧ (C.t.receivers ≠ ∅ → x 4 = N 6 - wide (fitSum (5960, 2704) C.r (cat (5912, 2608)
      (recGap (x 6) (x 7) (first s C (coinDigest s C))) (row (update (fun k => testRow C Γ x k - N k) 6 0))))) := by
  intro x N
  refine ⟨if_pos h, if_pos h, fun hn => ?_⟩
  have e : x 4 = if C.t.receivers = ∅ then 0 else if (drew s C.no 3).isSome then N 6 - wide (fitSum (5960, 2704) C.r (cat (5912, 2608)
    (recGap (x 6) (x 7) (first s C (coinDigest s C))) (row (update (fun k => testRow C Γ ![x 0, x 1, x 2, x 3, 0, 0, 0, 0] k - N k) 6 0))))
    else nth n C.no 4 := rfl
  rw [e, if_neg hn, if_pos h, row_congr (y := update (fun k => testRow C Γ x k - N k) 6 0) fun k _ => ?_]
  by_cases c : k = 6
  · rw [c, update_self, update_self]
  · rw [update_of_ne c, update_of_ne c, testRow_vec x c]
theorem loc_four (h : (drew s C.no 4).isSome) : let x := loc s C Γ n; let l := element (C.l (coinDigest s C))
    x 3 = element (notes s C.no) 4 + l 0 * (C.r * x 7) + l 1 * x 6 + x 0 * x 1 -
      combineBy C.r (tagAt (recGap (x 6) (x 7) (first s C (coinDigest s C)))) := if_pos h
theorem mend_none (h : drew s C.no 5 = none) (x : Loc) : mend s C Γ x = 0 := if_neg (by rw [h]; nofun)

variable (enters : Enters) (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d)
include enters hG good hC ht re
theorem record_gap (h : C.lag 2 < C.at d) (hj : j ∈ C.t.testers \ G.corrupt) (x : Loc) (hγ : ∀ y, y ≠ .tagTest → γ y = filled s C Γ x j y) :
    C.record d (o + γ) = C.record d o + vanishing (land C.t) j • recGap (x 6) (x 7) (first s C d) ∧
      (C.t.receivers ≠ ∅ → cut (5912, 2608) (γ .keyMask) = vanishing (land C.t) j • recGap (x 6) (x 7) (first s C d)) := by
  have H := good.hid hC ht
  have st := stores_eq (good.ok hC)
  rcases ht.cases with ⟨ρ, m⟩ | ⟨S, k, ρ, m⟩
  · refine ⟨?_, fun hn => absurd (new_make m) hn⟩
    rw [good.first_make hC hG ht re m h, show C.record d = keyTagged (C.rep d 1).sum by rw [Crowd.record, m],
      show land C.t = C.t.committee by rw [m]; rfl]
    refine keyTagged_gap _ _ _ _ _ _ _ 0 fun y h1 h2 => (hγ y h2).trans ((H.make (new_make m)).2 x j ?_ y h1 h2)
    rwa [← st, show C.stores = C.t.parties by rw [Crowd.stores, m]] at hj
  · have hn := new_hand (good.ok hC) m
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (H.hand hn).1
    have e : γ .keyMask = vanishing (land C.t) j • recGap (x 6) (x 7) (first s C d) := by
      rw [hγ .keyMask nofun, (H.hand hn).2 (good.unstuck hC hG ht re enters h) x j (by rwa [← st, show C.stores = C.t.receivers by rw [Crowd.stores, m]] at hj),
        keyGap, first, hv]; rfl
    have c : cut (5912, 2608) (γ .keyMask) = γ .keyMask := by rw [e, ← cutL_apply, map_smul, cutL_apply, (cut_recGap ..).2]
    refine ⟨?_, fun _ => c.trans e⟩
    rw [show C.record d = handShare (C.rep d 1).sum by rw [Crowd.record, m], handShare, handShare, Pi.add_apply, add_right_comm,
      ← cutL_apply, map_add, cutL_apply, cutL_apply, c, e]
theorem entry_gap (nb : ¬ Bad s Γ w ds) {k : ℕ} (hk : k ∈ Icc 3 5) (st : C.at d = C.lag k) (dr : (drew s C.no k).isSome)
    (late : k < 5 → drew s C.no 5 = none) (hj : j ∈ C.t.testers \ G.corrupt) (hγ : ∀ y, y ≠ .tagTest → γ y = filled s C Γ (loc s C Γ n) j y)
    (hτ : γ .tagTest = vanishing (land C.t) j • (row (testRow C Γ (loc s C Γ n)) - notes s C.no - mend s C Γ (loc s C Γ n))) :
    C.entry d k (o + γ) = C.entry d k o := by
  obtain ⟨h3, h5⟩ := mem_Icc.1 hk
  have past : C.lag 2 < C.at d := st ▸ lag_lt (by decide) (by omega)
  have rep := rep_coin hG good.well.tidy hC ht re past
  obtain ⟨hx, hm⟩ := record_gap (o := o) enters hG good hC ht re past hj _ hγ
  rw [row_less _ (good.cut_notes hC)] at hτ
  have two := good.notes_off hC (n := 2) (by simp)
  have three := good.notes_off hC (n := 3) (by simp)
  generalize hl : loc s C Γ n = x at hτ hx hm
  interval_cases k
  · obtain ⟨e0, e1, e4⟩ := loc_three (Γ := Γ) (n := n) dr
    rw [hl, first_congr rep] at e4; rw [hl] at e0 e1
    rw [mend_none (late (by decide)), sub_zero] at hτ
    refine key_gap _ _ _ _ hτ hx ?_ ?_ ?_
    · rw [element_row _ (by decide)]; exact sub_eq_of_eq_add e0
    · rw [element_row _ (by decide)]; exact sub_eq_of_eq_add e1
    · rcases ht.cases with ⟨ρ, m⟩ | ⟨S, k, ρ, m⟩
      · rw [Crowd.more, m]; rfl
      · have hn := new_hand (good.ok hC) m
        rw [show C.more = more by rw [Crowd.more, m]; rfl]
        refine more_gap _ _ _ _ hτ (hm hn) (blind_gap _ _ _ _ _ ?_)
        show (if C.t.receivers = ∅ then 0 else x 4) - _ = _
        rw [if_neg hn, e4 hn, sub_sub_cancel_left]
  · have lt : C.lag 3 < C.at d := st ▸ lag_lt (by decide) (by decide)
    obtain ⟨e0, e1, -⟩ := loc_three (Γ := Γ) (n := n) (good.sent hC hG ht re (k := 3) (by decide) lt)
    have e3 := loc_four (Γ := Γ) (n := n) dr
    have pr := ((good.hid hC ht).prod (good.unstuck hC hG ht re enters past) (good.fit hC hG ht re enters nb lt) (x 0) (x 1)).1
    rw [hl, first_congr rep, l_congr rep] at e3; rw [hl] at e0 e1
    rw [mend_none (late (by decide)), sub_zero] at hτ
    refine gap_gap _ _ _ _ hτ hx ?_
    simp only [element_row _ (show 0 < 8 by decide), element_row _ (show 1 < 8 by decide), element_row _ (show 2 < 8 by decide),
      element_row _ (show 4 < 8 by decide), testRow, pr, two]
    rw [e3]
    linear_combination element (C.l d) 0 * e1 + element (C.l d) 1 * e0
  · refine test_gap hτ ?_
    rw [mend, if_pos dr, y_congr rep, element_sub, element_sub, element_single (by decide) (by decide), element_row _ (by decide),
      element_row _ (by decide), element_row _ (by decide), Pi.single_eq_same, three]
    simp only [testRow]; ring
omit enters hG good hC ht re

theorem mask_at {cs : List (Crowd G)} (h : cs[C.no]? = some C) : mask s Γ cs n C.no =
    if Shut s C Γ then row (Pi.single C.coinAt (nth n C.no 5)) else 0 := by rw [mask, h]; rfl
theorem cut_mask {cs : List (Crowd G)} (h : cs[C.no]? = some C) : cut (48, 96) (mask s Γ cs n C.no) = 0 := by
  rw [mask_at h]; split_ifs
  exacts [cut_single six_le.1 _, map_zero (cutL _)]
theorem owns_eq {a : OnlineRun G} : ∀ y, y ≠ .part → C.owns g a y = C.E a.party y := fun y hy => by
  unfold Crowd.owns; split_ifs
  exacts [update_of_ne hy .., rfl]
theorem blinds_of (enters : Enters) : Blinds := by
  intro G g s Γ w ds C a n hG good nb hC re ⟨u, own⟩ bar drawn shut fresh P R a' a''
  have mem := List.mem_of_getElem? hC
  have no : C.no = a.own.1 := (good.well.tidy.crowds.2 _ _ hC).1
  have hC' : (crowds s w ds)[C.no]? = some C := no ▸ hC
  have ok := good.ok mem
  let M := mask s Γ (crowds s w ds) n C.no; let x := loc s C Γ n; let j := a.party
  have e1 : a'.own.2 = a.own.2 + lump C.t M j := by
    show a.own.2 + lump (taskAt w a.own.1) (mask _ _ _ _ a.own.1) _ = _
    rw [← no, good.task mem]
  by_cases ht : Tests C
  swap
  · have z : lump C.t M j = 0 := lump_out (.inr (not_not.1 ht)) _
    have h1 : a' = a := run_zero (by rw [← no, good.task mem]; exact z)
    have h2 : a'' = a := by
      show ({ a' with own := (a'.own.1, a'.own.2 + (crowds s w ds)[a'.own.1]?.elim 0 _) } : OnlineRun G) = a
      rw [h1, hC, Option.elim, if_neg ht, add_zero]
    rw [h1, h2]
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun key share h => absurd (store_of h).1 ht, fun _ => ⟨rfl, rfl⟩⟩
  let γ := lump C.t M j + (filled s C Γ x j - lump C.t (notes s C.no + mend s C Γ x) j)
  have e2 : a''.own.2 = a.own.2 + γ := by
    show a'.own.2 + (crowds s w ds)[a.own.1]?.elim 0 _ = _
    rw [hC, Option.elim, if_pos ht, e1, add_assoc]
    show _ + (_ + (_ - lump _ (notes s a.own.1 + _) _)) = _
    rw [← no]; rfl
  have hγ (y) (hy : y ≠ Output.tagTest) : γ y = filled s C Γ x j y := by
    simp only [γ, Pi.add_apply, Pi.sub_apply, lump_ne _ _ _ hy, zero_add, sub_zero]
  have hM (y) (hy : y ≠ Output.tagTest) : lump C.t M j y = 0 := lump_ne _ _ _ hy
  have H := good.hid mem ht
  have seat := re.seat
  have un {k} (hk : k ≠ 0) (hj : j ∈ C.t.testers) (h : C.at a.transcript ≤ C.lag (k - 1)) : drew s C.no k = none :=
    good.undrawn mem hk (mem_sdiff.2 ⟨hj, (mem_sdiff.1 seat).2⟩) h (fresh ht)
  have opened (h : C.lag 2 < C.at a.transcript) : M = 0 :=
    (mask_at hC').trans (if_neg fun c => c.2.2 (some_tag hG good.well.tidy mem ht re (by decide) h))
  have first (h0 : C.at a.transcript = 0) : firstSum C j a'.own.2 = firstSum C j a.own.2 ∧ firstSum C j a''.own.2 = firstSum C j a.own.2 := by
    have c1 : cut (48, 96) (lump C.t M j .tagTest) = 0 := by
      by_cases c : j ∈ C.t.testers
      · rw [lump_at ht c, ← cutL_apply, map_smul, cutL_apply, cut_mask hC', smul_zero]
      · rw [lump_out (.inl c)]; exact map_zero (cutL _)
    have h1 : firstSum C j a'.own.2 = firstSum C j a.own.2 := by
      rw [e1]
      exact firstSum_congr (fun y hy => by rw [Pi.add_apply, hM y hy, add_zero])
        (by rw [Pi.add_apply, ← cutL_apply, map_add, cutL_apply, cutL_apply, c1, add_zero])
    have z : lump C.t (notes s C.no) j = 0 ∧ lump C.t (notes s C.no + mend s C Γ x) j = 0 := by
      by_cases c : j ∈ C.t.testers
      · have d5 := un (k := 5) (by decide) c (by omega)
        rw [mend_none d5, notes, un (k := 3) (by decide) c (by omega), un (k := 4) (by decide) c (by omega), d5]
        simp [lump_zero]
      · exact ⟨lump_out (.inl c) _, lump_out (.inl c) _⟩
    refine ⟨h1, Eq.trans ?_ h1⟩
    rw [e2, e1]
    simp only [γ, z.2, sub_zero, ← add_assoc]
    refine H.sum x j seat (bar h0) _ (fun y hy => ?_) ?_
    · have : y ≠ .tagTest ∧ y ≠ .part ∧ y ≠ .wideMask := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp
      rw [Pi.add_apply, hM y this.1, add_zero, own, Pi.add_apply, Pi.single_eq_of_ne this.2.2, add_zero, owns_eq y this.2.1]
    · rw [z.1, sub_zero, Pi.add_apply, ← cutL_apply, map_add, cutL_apply, cutL_apply, c1, add_zero, own, Pi.add_apply,
        Pi.single_eq_of_ne (show Output.tagTest ≠ .wideMask from nofun), add_zero, owns_eq .tagTest nofun]
  have early {ρ} (m : C.t = .keygen ρ) (A W) : _ ∧ _ := ⟨early_gap (o := a.own.2) (γ := lump C.t M j) (fun y hy => hM y (by
      rintro rfl; simp at hy)) A W, early_gap (o := a.own.2) (γ := γ) (fun y hy => by
    have : y ≠ .tagTest ∧ y ≠ .pad ∧ y ≠ .macKeys := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hγ y this.1, (H.make (new_make m)).2 x j (by rwa [new_make m, union_empty] at seat) y this.2.1 this.1, makeGap, Pi.add_apply,
      Pi.single_eq_of_ne this.2.2, Pi.single_eq_of_ne this.1, add_zero, smul_zero]) A W⟩
  refine ⟨fun f k hf => ?_, fun key share h => ?_, fun c => absurd ht c⟩
  · have D := C.does g a.party a.transcript
    generalize (C.flow g a.party a.transcript).asks g = l at D
    rw [show (C.flow g a.party a.transcript).head g = .send f k from hf] at D
    generalize e : PartySteps.send f k = p at D
    cases D with
    | key0 m h0 =>
      cases e
      have := first h0
      rw [firstSum, if_pos (new_make m)] at this
      exact ⟨congrArg (fun v => ({ sum := v } : Message G)) this.1, congrArg (fun v => ({ sum := v } : Message G)) this.2⟩
    | hand0 m h0 =>
      cases e
      have := first h0
      rw [firstSum, if_neg (new_hand ok m), show land C.t = _ from congrArg land m] at this
      exact ⟨congrArg (fun v => ({ sum := v } : Message G)) this.1, congrArg (fun v => ({ sum := v } : Message G)) this.2⟩
    | key1 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [upList, e1, e2, h1.1, h2.1, and_self]
    | key2 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [spreadSent, e1, e2, h1.2.1, h2.2.1, and_self]
    | key3 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [restSent, upList, e1, e2, h1.2.2, h2.2.2, and_self]
    | store => cases e; exact ⟨rfl, rfl⟩
    | @tag k' _ hk hn =>
      cases e
      by_cases c : a.party ∈ C.t.testers
      swap
      · simp only [Crowd.tagSent, upList, if_neg c, and_self]
      have hj : j ∈ C.t.testers \ G.corrupt := mem_sdiff.2 ⟨c, (mem_sdiff.1 seat).2⟩
      obtain ⟨τ, t1, t2, t3⟩ := H.test x
      have test : γ .tagTest = vanishing (land C.t) j • (M + τ - notes s C.no - mend s C Γ x) := by
        have c' : j ∈ C.t.testers := c
        simp only [γ, Pi.add_apply, Pi.sub_apply, lump_at ht c', t1 j hj, smul_add, smul_sub]; abel
      suffices h : C.entry a.transcript k' a'.own.2 = C.entry a.transcript k' a.own.2 ∧ C.entry a.transcript k' a''.own.2 = C.entry a.transcript k' a.own.2 by
        simp only [Crowd.tagSent, upList, h.1, h.2, and_self]
      rw [e1, e2]
      obtain ⟨h2, h5⟩ := mem_Icc.1 hk
      rcases h2.eq_or_lt with rfl | h3
      · have z : M = 0 := by
          refine (mask_at hC').trans ?_
          split_ifs with sh
          exacts [by rw [shut sh ⟨re.under, hn⟩ c, row_single_zero], rfl]
        rw [z, lump_zero, Pi.zero_apply, add_zero]
        refine ⟨rfl, coin_gap test ?_⟩
        rw [z, mend_none (un (by decide) c (hn ▸ (lag_bounds 2).2 4 (by decide))), zero_add, sub_zero, element_sub, t2,
          good.coin_off mem ht, sub_zero]
      · have past : C.lag 2 < C.at a.transcript := hn ▸ lag_lt (by decide) h3
        rw [opened past, zero_add, t3 (good.unstuck mem hG ht re enters past)] at test
        rw [opened past, lump_zero, Pi.zero_apply, add_zero]
        exact ⟨rfl, entry_gap enters hG good mem ht re nb (mem_Icc.2 ⟨h3, h5⟩) hn (drawn k' (mem_Icc.2 ⟨h3, h5⟩) ht ⟨re.under, hn⟩)
          (fun h => un (by decide) c (hn ▸ (lag_bounds k').2 4 (by omega))) hj hγ test⟩
    | report | fail | load2 => cases e
    | load0 m | load1 m | wave3 m | wave4 m | wave5 m | wave6 m | wave7 m | wave8 m => exact absurd (by rw [m]) ht
  · obtain ⟨-, last, -, rfl, rfl⟩ := store_of h
    have past {k} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at a.transcript := last ▸ lag_lt h1 h6
    have hj : j ∈ C.t.testers \ G.corrupt := mem_sdiff.2 ⟨(re.rows 2 (by decide) ht (past (by decide) (by decide))).1, (mem_sdiff.1 seat).2⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (good.noted.based C mem ht (good.sent mem hG ht re (k := 5) (by decide) (past (by decide) (by decide))))
    have wr : (C.writes g).committee = land C.t ∧ (C.writes g).keyNo = C.keyNo := by
      unfold Crowd.writes Crowd.keyNo
      rcases ht.cases with ⟨ρ, m⟩ | ⟨S, k, ρ, m⟩ <;> rw [m]
      exacts [⟨congrArg Task.committee m, rfl⟩, ⟨rfl, rfl⟩]
    rw [e1, e2, record_test hM, (record_gap enters hG good mem ht re (past (by decide) (by decide)) hj x hγ).1, wr.1, wr.2]
    rw [show R.recs C.keyNo = keyGap s C.keyNo (x 6) (x 7) from rfl, keyGap, Tags.first, hv]
    exact ⟨rfl, rfl⟩
end MoulinHelped.Adaptive.Tags
