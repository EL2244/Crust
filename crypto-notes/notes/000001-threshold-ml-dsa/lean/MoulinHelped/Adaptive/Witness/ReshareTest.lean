import MoulinHelped.Witness.Runs.MoreHandAll
import MoulinHelped.Witness.Runs.RestFitsLate
/-! # The tag test of a resharing when the new parties hold equal points, with coin and multiplier 1 -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Handover
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
variable {G : Setup} (g : Oracles)

section
variable (t : Task G) (key : KeyInfo) (ρ no : ℕ) (j : Party G) (hj : j ∈ t.receivers) (γ0 γ1 γ2 γ3 γ4 : Broadcast G × (Party G → Vals)) {c1 c2 c3 c4 : ℕ → Vals}
  (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) (h2 : fit G.point t.testers (t.degree true) γ2.2 = some c2)
  (h3 : fit G.point t.testers (t.degree true) γ3.2 = some c3) (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4)
include hj
theorem log1 : (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0]).1 = [] := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, PartySteps.bind_eq, PartySteps.bind, Functor.map]
  rfl
include h1
theorem log2 : (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1]).1 = [] := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, tagList, listing,
    fitted, h1, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind]
include h2
theorem log3 : (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2]).1 = [] := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap, tagList,
    listing, fitted, h1, h2, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind]
include h3
theorem log4 : (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2, γ3]).1 = [] := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap,
    testedTest, tagList, listing, fitted, h1, h2, h3, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map,
    Function.comp_apply, late_pure_bind]
include h4
theorem walk_stop (hz : wide (c4 0) ≠ 0) :
    walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2, γ3, γ4] = ([], .fail) := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap,
    testedTest, tagList, listing, storing, ask, fitted, h1, h2, h3, h4, hz, Option.elim, PartySteps.bind_eq, PartySteps.bind,
    Functor.map, Function.comp_apply, late_pure_bind, if_false]
end

/-- The points of a new party: the masks are 0, and the coin and the multiplier are 1. -/
structure Flat (U : OutputShares) : Prop where
  mask : U .keyMask = 0
  zero : ∀ k ∈ [0, 1, 2, 4, 5], element (U .tagTest) k = 0
  one : element (U .tagTest) 3 = 1 ∧ element (U .tagTest) 7 = 1
theorem test_rounds (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (own : Party G → OutputShares) (no : ℕ) (hne : G.members ρ ≠ ∅)
    (hinj : Set.InjOn G.point (G.members ρ : Set (Party G))) (hle : ∀ a ∈ G.members ρ, G.point a ≤ 128) (hf : G.f ρ + 1 ≤ #(G.members ρ))
    {U : OutputShares} (hU : Flat U) (hzero : ∀ j ∈ G.members ρ, own j = U) :
    let t : Task G := .reshare Sh key ρ; let q₀ (j) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> resharing t j key ρ no
    let d := ∑ j ∈ Sh, ((sent0 t ρ j).body (own j)).sum; let key' : KeyInfo := { key with runNo := no, committee := ρ }
    let gap := tagGap 1 (cut (5912, 2608) d)
    (lateViewS t (G.members ρ) own (lqS g t (G.members ρ) own q₀ 0)).broadcast.sum = d ∧
    ∀ j ∈ G.members ρ, (∀ n < 5, lqS g t (G.members ρ) own q₀ n j ≠ .fail ∧ (lateAtS g t (G.members ρ) own q₀ n j).1 = []) ∧
      (∃ f k, lqS g t (G.members ρ) own q₀ 4 j = .send f k ∧ f.echo = G.members ρ ∧ f.spread = false ∧ ((f.body U).entry = fun _ => narrow gap) ∧
        ∀ r l, (∀ i ∈ G.members ρ, l i = narrow gap) → if gap = 0 then ∃ k', servedLog g (k r l) = ([.store key' (heldH d)], .send { echo := t.receivers } k')
          else servedLog g (k r l) = ([], .fail)) ∧
      (gap = 0 → lqS g t (G.members ρ) own q₀ 5 j ≠ .fail ∧ (lateAtS g t (G.members ρ) own q₀ 5 j).1 = [.store key' (heldH d)] ∧
        (lateAtS g t (G.members ρ) own q₀ 6 j).1 = [.report key']) := by
  intro t q₀ d' key' gap
  have hq (j) : q₀ j = (fun _ => none) <$> resharing t j key ρ no := rfl
  have h₀ : ∀ j, EveryL Calm1H Served (q₀ j) := fun j => EveryL.map _ (everyH_handing t j key ρ no)
  have hns := not_lateSpread t g (G.members ρ) own q₀ h₀
  have hlq : ∀ n j, lqS g t (G.members ρ) own q₀ n j =
      (walkLog g (q₀ j) ((List.range n).map fun m => heardAtS g t (G.members ρ) own q₀ m j)).2 := fun n j => by
    show (lateAtS g t (G.members ρ) own q₀ n j).2 = _; rw [lateAtS_walk]
  have htS : t.testers = G.members ρ := by unfold Task.testers; exact if_neg hne
  have hfS : t.degree true + 1 ≤ #(t.testers) := by rw [htS]; exact hf
  have hinj' : Set.InjOn G.point (t.testers : Set (Party G)) := by rw [htS]; exact hinj
  have hle' : ∀ a ∈ t.testers, G.point a ≤ 128 := by rw [htS]; exact hle
  have h0 : ∀ j, ∃ k, lqS g t (G.members ρ) own q₀ 0 j = .send (sent0 t ρ j) k := fun j => by
    rw [hlq, hq]; simp only [List.range_zero, List.map_nil, walkLog, resharing, exchange, Functor.map]
    exact ⟨_, rfl⟩
  choose k0 hk0 using h0
  obtain ⟨d, hd_def⟩ : ∃ d, d = (lateViewS t (G.members ρ) own (lqS g t (G.members ρ) own q₀ 0)).broadcast.sum := ⟨_, rfl⟩
  have e : d = d' := by
    have hD : t.dealers.toFinset = Sh := sort_toFinset _ _
    simp only [hd_def, lateViewS, honest, formReply, hk0, d', ← hD]; rfl
  have hd : restH d = 0 := by
    rw [e]
    funext k
    simp only [d', restH, skip, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Pi.zero_apply]
    refine Prod.ext ?_ ?_
    · show ∑ c ∈ Sh, (((sent0 t ρ c).body (own c)).sum (5912 + k)).1 = 0
      exact Finset.sum_eq_zero fun j hj => by have hj' : j ∈ t.parties := hj; simp [sent0, if_pos hj', cut]
    · show ∑ c ∈ Sh, (((sent0 t ρ c).body (own c)).sum (2608 + k)).2 = 0
      exact Finset.sum_eq_zero fun j hj => by have hj' : j ∈ t.parties := hj; simp [sent0, if_pos hj', cut]
  have γ (j) : (heardAtS g t (G.members ρ) own q₀ 0 j).1.sum = d := hd_def.symm
  have held : heldH d U = cut (5912, 2608) d' := by rw [heldH, hU.mask, zero_add, e]
  have z0 := hU.zero 0 (by simp); have z1 := hU.zero 1 (by simp); have z2 := hU.zero 2 (by simp); have z4 := hU.zero 4 (by simp); have z5 := hU.zero 5 (by simp)
  have hlist : ∀ n j, ∀ i ∈ G.members ρ, ∀ f k, lqS g t (G.members ρ) own q₀ n i = .send f k →
      (heardAtS g t (G.members ρ) own q₀ n j).2 i = (f.body (own i)).entry i := by
    intro n j i hi f k hf
    simp only [heardAtS, lateGotS, lateViewS, if_neg (hns n)]
    rw [if_pos ⟨hi, hns n⟩, hf]
  have h1 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 1 j =
      .send (listH t j 2 key.keyNo (heldH d) (restH d) (entryCoin 7)) k := fun j hj => by
    rw [hlq, hq, ← γ j]; exact walk_h1 g t key ρ _ j hj _
  choose k1 hk1 using h1
  have hl1 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 1 j).2 i = narrow 1 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 1 j i hi _ _ (hk1 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, entryCoin, hU.one.2]
  choose c1 hc1 hc10 using fun j => fit_const_at _ _ hinj' hle' _ hfS (hl1 j)
  have h2 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 2 j =
      .send (listH t j 3 key.keyNo (heldH d) (restH d) (entryKey (heldH d) moreH (wide (c1 j 0)))) k := fun j hj => by
    rw [hlq, hq, ← γ j]; exact walk_h2 g t key ρ _ j hj _ _ (hc1 j)
  choose k2 hk2 using h2
  set v3 := entryKey (heldH d) moreH 1 U with hv3
  have hl2 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 2 j).2 i = v3 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 2 j i hi _ _ (hk2 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, hc10 i, wide_narrow]
    exact hv3.symm
  choose c2 hc2 hc20 using fun j => fit_const_at _ _ hinj' hle' _ hfS (hl2 j)
  have h3 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 3 j =
      .send (listH t j 4 key.keyNo (heldH d) (restH d) (entryGap (heldH d) (restH d) (wide (c1 j 0)) (c2 j 0))) k :=
    fun j hj => by rw [hlq, hq, ← γ j]; exact walk_h3 g t key ρ _ j hj _ _ _ (hc1 j) (hc2 j)
  choose k3 hk3 using h3
  have hl3 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 3 j).2 i = narrow gap := fun j i hi => by
    rw [htS] at hi
    rw [hlist 3 j i hi _ _ (hk3 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, hc10 i, hc20 i, wide_narrow, entryGap, hv3, entryKey_zero, entryKey_one, hd, element_zero,
      z0, z1, z2, z4, held, sub_zero, add_zero, mul_zero, gap, tagGap]
  choose c3 hc3 hc30 using fun j => fit_const_at _ _ hinj' hle' _ hfS (hl3 j)
  have h4 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 4 j =
      .send (listH t j 5 key.keyNo (heldH d) (restH d) (entryTest (restH d) (wide (c3 j 0)))) k :=
    fun j hj => by rw [hlq, hq, ← γ j]; exact walk_h4 g t key ρ _ j hj _ _ _ _ (hc1 j) (hc2 j) (hc3 j)
  choose k4 hk4 using h4
  have last (i) (hi : i ∈ G.members ρ) : ((listH t i 5 key.keyNo (heldH d) (restH d) (entryTest (restH d) (wide (c3 i 0)))).body U).entry = fun _ => narrow gap := by
    simp only [listH, htS, if_pos hi, hc30 i, wide_narrow, entryTest, hd, element_zero, hU.one.1, z5, mul_one, add_zero]
  have hl4 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 4 j).2 i = narrow gap := fun j i hi => by
    rw [htS] at hi
    rw [hlist 4 j i hi _ _ (hk4 i hi), hzero i hi, last i hi]
  choose c4 hc4 hc40 using fun j => fit_const_at _ _ hinj' hle' _ hfS (hl4 j)
  refine ⟨hd_def.symm.trans e, fun j hj => ⟨fun n hn => ?_, ⟨_, _, hk4 j hj, htS, rfl, last j hj, fun r l hl => ?_⟩, fun hz => ?_⟩⟩
  · rw [lateAtS_walk, hq]
    interval_cases n
    · exact ⟨by rw [hk0 j]; nofun, rfl⟩
    · exact ⟨by rw [hk1 j hj]; nofun, log1 g t key ρ no j hj _⟩
    · exact ⟨by rw [hk2 j hj]; nofun, log2 g t key ρ no j hj _ _ (hc1 j)⟩
    · exact ⟨by rw [hk3 j hj]; nofun, log3 g t key ρ no j hj _ _ _ (hc1 j) (hc2 j)⟩
    · exact ⟨by rw [hk4 j hj]; nofun, log4 g t key ρ no j hj _ _ _ _ (hc1 j) (hc2 j) (hc3 j)⟩
  · obtain ⟨c5, hc5, hc50⟩ := fit_const_at _ _ hinj' hle' _ hfS (l := l) fun i hi => hl i (htS ▸ hi)
    have w := walkLog_append g (q₀ j) ((List.range 4).map fun m => heardAtS g t (G.members ρ) own q₀ m j) r l
    rw [← hlq, hk4 j hj] at w
    dsimp only at w
    rw [← w, ← e, ← γ j]
    split_ifs with hz
    · exact walk_h5 g t key ρ no j hj _ _ _ _ (r, l) (hc1 j) (hc2 j) (hc3 j) hc5 (by rw [hc50, wide_narrow, hz])
    · exact walk_stop g t key ρ no j hj _ _ _ _ (r, l) (hc1 j) (hc2 j) (hc3 j) hc5 (by rwa [hc50, wide_narrow])
  · obtain ⟨k5, hk5⟩ := walk_h5 g t key ρ no j hj
      (heardAtS g t (G.members ρ) own q₀ 0 j) _ _ _ _ (hc1 j) (hc2 j) (hc3 j) (hc4 j) (by rw [hc40 j, wide_narrow, hz])
    have hw5 : lateAtS g t (G.members ρ) own q₀ 5 j = ([.store key' (heldH d')], .send { echo := t.receivers } k5) := by
      rw [lateAtS_walk, hq, ← e, ← γ j]; exact hk5
    refine ⟨by show (lateAtS g t (G.members ρ) own q₀ 5 j).2 ≠ _; rw [hw5]; nofun, by rw [hw5], ?_⟩
    rw [lateAtS_walk, hq]
    exact congrArg Prod.fst (walk_h6 g t key ρ _ j hj _ _ _ _ _ _ (hc1 j) (hc2 j) (hc3 j) (hc4 j) (by rw [hc40 j, wide_narrow, hz]))

/-- An error on one coefficient of the key leaves a gap under the tag key 1 and the coin 1. -/
theorem gap_ne {x e : Vals} (h : TrueTags x) (hk : tagKey x = 1)
    (he : (∃ k < 2816, ∃ a ≠ 0, e = ofP (Pi.single k a)) ∨ ∃ k < 1280, ∃ a ≠ 0, e = ofQ (Pi.single k a)) : tagGap 1 (x + e) ≠ 0 := by
  have past (k) (hk : 2816 ≤ k) : (e k).1 = 0 := by
    obtain ⟨i, hi, a, -, rfl⟩ | ⟨i, hi, a, -, rfl⟩ := he
    exacts [Pi.single_eq_of_ne (by omega) _, rfl]
  have past' (k) (hk : 1280 ≤ k) : (e k).2 = 0 := by
    obtain ⟨i, hi, a, -, rfl⟩ | ⟨i, hi, a, -, rfl⟩ := he
    exacts [rfl, Pi.single_eq_of_ne (by omega) _]
  have k0 : tagKey e = 0 := Prod.ext (wide_fst_zero.2 fun c _ => past (2952 + c) (by omega)) (wide_snd_zero.2 fun c _ => past' (1296 + c) (by omega))
  have t0 (b) : tagAt e b = 0 :=
    Prod.ext (wide_fst_zero.2 fun c _ => past (2960 + 369 * c + b) (by omega)) (wide_snd_zero.2 fun c _ => past' (1312 + 81 * c + b) (by omega))
  rw [h.gap_add, hk, k0]
  simp only [t0, one_mul, zero_mul, add_zero, sub_zero, combineBy, Prod.fst_one, Prod.snd_one, one_pow]
  obtain ⟨i, hi, a, ha, rfl⟩ | ⟨i, hi, a, ha, rfl⟩ := he
  · refine fun u => ha ?_
    have u := congrArg Prod.fst u
    dsimp only at u
    rw [sum_eq_single (i / 8 + 1) (fun b _ hb => ?_) (fun m => absurd (mem_range.2 (by omega)) m)] at u
    · rw [shareBlock, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel] at u
      have := wide_fst_zero.1 u (i % 8) (Nat.mod_lt _ (by decide))
      simpa [skip, cut, ofP, Nat.div_add_mod, show i < 2944 by omega] using this
    · unfold shareBlock
      split_ifs with z
      · exact wide_fst_zero.2 fun c _ => past (2944 + c) (by omega)
      · refine wide_fst_zero.2 fun c hc => ?_
        simp only [skip, cut, ofP]
        split_ifs
        exacts [Pi.single_eq_of_ne (by omega) _, rfl]
  · refine fun u => ha ?_
    have u := congrArg Prod.snd u
    dsimp only at u
    rw [sum_eq_single (i / 16 + 1) (fun b _ hb => ?_) (fun m => absurd (mem_range.2 (by omega)) m)] at u
    · rw [shareBlock, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel] at u
      have := wide_snd_zero.1 u (i % 16) (Nat.mod_lt _ (by decide))
      simpa [skip, cut, ofQ, Nat.div_add_mod, hi] using this
    · unfold shareBlock
      split_ifs with z
      · exact wide_snd_zero.2 fun c _ => past' (1280 + c) (by omega)
      · refine wide_snd_zero.2 fun c hc => ?_
        simp only [skip, cut, ofQ]
        split_ifs
        exacts [Pi.single_eq_of_ne (by omega) _, rfl]
end MoulinHelped.Witness.Handover
