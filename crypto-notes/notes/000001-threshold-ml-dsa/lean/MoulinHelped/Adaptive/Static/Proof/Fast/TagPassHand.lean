-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassHand`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassHandLaw
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {s : State G} {Γ : Ghost G} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

theorem table_of {S : Finset (Party G)} (hS : Disjoint S G.corrupt) (ne : S.Nonempty) (P : Party G → Prop) (v : Party G → Vals)
    (h : (∃ i ∈ S, P i) ∨ ∑ i ∈ S, v i = 0) : ∃ c : Table G, (∀ i j, ¬ (i ∈ S ∧ j ∈ S) → c i j = 0) ∧
      ∀ j ∈ S, ¬ P j → padOn S c j = cut (2 ^ 21, 2 ^ 21) (v j) := by
  have z (c : Table G) : 0 + c = c := funext₂ fun _ _ => zero_add _
  rcases h with ⟨i, hi, p⟩ | h
  · obtain ⟨c, h0, H⟩ := padOn_shift hS hi v
    refine ⟨c, h0, fun j hj np => ?_⟩
    have := H 0 j hj
    rwa [z, padOn_none, zero_add, if_neg fun e : j = i => np (e ▸ p)] at this
  · obtain ⟨c, h0, H⟩ := padOn_zero hS ne v h
    exact ⟨c, h0, fun j hj _ => by have := H 0 j hj; rwa [z, padOn_none, zero_add] at this⟩
theorem padOn_apart {S S' : Finset (Party G)} (h : Disjoint S S') {c c' : Table G} (h0 : ∀ i j, ¬ (i ∈ S' ∧ j ∈ S') → c' i j = 0) (j : Party G) :
    padOn S (c + c') j = padOn S c j ∧ padOn S (c' + c) j = padOn S c j := by
  have z {i j} (hi : i ∈ S) : c' i j = 0 := h0 _ _ fun x => disjoint_left.1 h hi x.1
  constructor <;> exact padOn_congr fun hj i hi => by simp only [Pi.add_apply, z hj, z hi, add_zero, zero_add, and_self]
theorem handSum_old {t : Task G} {j : Party G} (hj : j ∈ t.parties) {o γ : OutputShares} {K R τ : Vals} (p : Prop) [Decidable p] (hk : γ .key = K)
    (hp : γ .pad = cut (5912, 2608) (cut (2 ^ 21, 2 ^ 21) ((if p then R else 0) - weightIn t.parties j • K) - if p then cat (5912, 2608) R τ else 0)) :
    handSum t j ρ (o + γ) = handSum t j ρ o := by
  have e : cut (5912, 2608) (if p then cat (5912, 2608) R τ else 0) = cut (5912, 2608) (if p then R else 0) := by
    split_ifs
    exacts [cut_cat .., rfl]
  simp only [handSum, if_pos hj, Pi.add_apply, hk, hp, smul_add]
  rw [add_add_add_comm, cut_plus, cut_plus (x := _ • K), cut_cut, min_self, min_self, ← cutL_apply _ (_ - _), map_sub, cutL_apply, cutL_apply, e,
    cut_big (by decide) (by decide), ← cutL_apply _ (_ - _), map_sub, cutL_apply, cutL_apply, sub_sub_cancel_left, add_neg_cancel, add_zero]
theorem handSum_new {t : Task G} {j : Party G} (hj : j ∉ t.parties) {o γ : OutputShares} {α z τ} (h : ∀ k ∈ [0, 1, 3, 4], element (o .tagTest) k = α k)
    (ht : γ .tagTest = z • τ) (hp : γ .pad = cut (2 ^ 21, 2 ^ 21)
      (-(weightIn ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset j • pairGap α z τ))) : handSum t j ρ (o + γ) = handSum t j ρ o := by
  simp only [handSum, if_neg hj, Pi.add_apply, triples_gap h ht, hp, smul_add]
  rw [add_add_add_comm, cut_plus, cut_plus (x := _ • pairGap α z τ), cut_big (by decide) (by decide), ← cut_plus (x := _ • pairGap α z τ),
    add_neg_cancel, show cut (16, 32) (0 : Vals) = 0 from map_zero (cutL _), add_zero]
theorem maskGap_fit (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hc : #D = 2 * G.f ρ + 1) {E : Party G → OutputShares} {α : Party G → ℕ → Elt}
    (hα : ∀ j ∈ G.members ρ \ G.corrupt, ∀ k ∈ [0, 1, 3, 4], element (E j .tagTest) k = α j k) {c : ℕ → Vals}
    (fit : ∀ j ∈ G.members ρ \ G.corrupt, cut (48, 96) (E j .tagTest) = curve (G.f ρ) c (G.point j)) (h0 : ∀ k ∈ [0, 1, 3, 4], element (c 0) k = 0) (a b : Elt) :
    maskGap D ρ α 0 1 a b = a * b ∧ maskGap D ρ α 3 4 a b = a * b := by
  have sub := sdiff_subset_sdiff hD (subset_refl G.corrupt)
  have h := triples_sum hG hD hc E c (fun j hj => fit j (sub hj)) (rowOf [a, b, 0, a, b])
  rw [sum_congr rfl fun j hj => by rw [triples_gap (hα j (sub hj)) (z := vanishing ρ j) (τ := rowOf [a, b, 0, a, b]) (by simp), add_sub_cancel_left],
    sum_subset sub fun j hj hn => by rw [weightIn, if_neg fun c => hn (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩), zero_smul], sum_pairGap,
    Pi.single_add, triples_gap (α := 0) (z := 1) (τ := rowOf [a, b, 0, a, b]) (by simpa using h0) (by simp), add_sub_cancel_left, pairGap] at h
  have h1 := congrArg (element · 0) h
  have h2 := congrArg (element · (0 + 1)) h
  simp only [element_cat_zero] at h1
  simp only [element_cat_succ] at h2
  rw [element_at_zero, element_at_zero, wide_narrow, wide_narrow] at h2
  simpa [rowOf, element_row, prodGap] using And.intro h1 h2
theorem couples_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (nz : notes s w.committed.length = 0)
    (hr : (w.due a κ s).base.sid = a.transcript.sid) (based : (drew s key.keyNo 0).isSome) : Couples s Γ w a κ (w.ideal a κ) := by
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have ne : (G.members ρ).Nonempty := by rw [ht] at ok; exact ok.2.2.2.2.2
  have dj : Disjoint S (G.members ρ) := by have := disjoint_old_new ok; rwa [old, new] at this
  generalize hd : (w.due a κ s).base = d at hr
  have dt : d.task = a.transcript.task := hd ▸ rfl
  have mate (j) : w.peerRun d j = w.peerRun a.transcript j := by rw [World.peerRun, hr]; rfl
  let D := (((G.members ρ).sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset
  have hD : D ⊆ G.members ρ := fun _ h => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
  have card : #D = 2 * G.f ρ + 1 := by
    have := roster_bounds hG ne
    rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]; omega
  let T (y : OutputShares) (j : Party G) := skip (5912, 2608) ((w.due a κ s).raw j .keyMask + vanishing ρ j • (a.transcript.task.untagged y .keyMask - w.secrets a κ .keyMask))
  let α (j : Party G) := element (T 0 j)
  have um (y : OutputShares) : skip (5912, 2608) (a.transcript.task.untagged y .keyMask) = testMasks (skip (5912, 2608) (y .keyMask)) := by
    rw [ht]; simp only [Task.untagged, update_self, skip_cat]
  have hα (y j) : ∀ k ∈ [0, 1, 3, 4], element (T y j) k = α j k := fun k hk => by
    simp only [α, T, ← skipL_apply, map_add, map_smul, map_sub]
    simp only [skipL_apply, um, element_add, element_smul, element_sub, element_masks_zero _ k hk]
  let st := ∃ j ∈ G.members ρ \ G.corrupt, Barred d w j
  have doom (h : w.Doomed a.transcript) : st ∧ ∃ i ∈ S \ G.corrupt, Barred d w i := by
    obtain ⟨i, hi, j, hj, b, hb, ap⟩ := h
    have ij : i ≠ j := fun e => disjoint_left.1 dj (old ▸ (mem_sdiff.1 hi).1) (e ▸ new ▸ (mem_sdiff.1 hj).1)
    have p : w.Parted d i j := ⟨b, (mate i).trans hb, ap⟩
    have n0 : d.task.receivers ≠ ∅ := by rw [dt, new]; exact ne.ne_empty
    exact ⟨⟨j, new ▸ hj, n0, i, mem_erase.2 ⟨ij, dt ▸ sdiff_subset_sdiff subset_union_left subset_rfl hi⟩, .inr p⟩,
      i, old ▸ hi, n0, j, mem_erase.2 ⟨ij.symm, dt ▸ sdiff_subset_sdiff subset_union_right subset_rfl hj⟩, .inl p⟩
  let R (x : Loc) := keyGap s key.keyNo (x 6) (x 7)
  let R' (x : Loc) := if w.Doomed a.transcript then 0 else R x
  let τ (y : OutputShares) (x : Loc) := if st then spare y else handRow (maskGap D ρ α 0 1) (maskGap D ρ α 3 4) x
  let B (y : OutputShares) (x : Loc) : OutputShares := Pi.single .keyMask (cat (5912, 2608) (R' x) (τ y x))
  choose co co0 hco using fun x : Loc => table_of (S := S \ G.corrupt) sdiff_disjoint (old ▸ honest_nonempty hG ok) (Barred d w)
    (fun j => (if a.transcript.task.IsLeader j then R' x else 0) - weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • R x) (by
      by_cases h : w.Doomed a.transcript
      · exact .inl (doom h).2
      · simpa only [R', if_neg h, one_smul, old] using Or.inr (split_sum hG ok subset_rfl (f_lt hG ok).2 1 (R x)))
  choose cn cn0 hcn using fun (y : OutputShares) (x : Loc) => table_of (S := G.members ρ \ G.corrupt) sdiff_disjoint
    (card_pos.1 (Nat.zero_lt_of_lt (honest_on hG ne))) (Barred d w) (fun j => -(weightIn D j • pairGap (α j) (vanishing ρ j) (τ y x))) (by
      by_cases h : st
      · exact .inl h
      · refine .inr ?_
        rw [sum_neg_distrib, sum_pairGap, weights_Z hG hD (by omega), map_one]
        simp [τ, h, handRow, rowOf, element_row, narrow_zero, cat_zero])
  refine ⟨st, fun y x => gained w a.transcript (B y x) (co x + cn y x), fun _ => maskGap D ρ α 0 1, fun _ => maskGap D ρ α 3 4,
    coupling_of B (fun y x => co x + cn y x) (fun z F => ?_) fun e F => ?_, fun y _ π => ?_⟩
  · have mk : ¬ ∃ ρ, a.transcript.task = .keygen ρ := by rw [ht]; nofun
    have rz (x) : R (trim (a.transcript.task.receivers = ∅) (mix (∃ ρ, a.transcript.task = .keygen ρ) z x)) = R z := by simp [R, trim, mix, mk]
    by_cases h : st
    · simp only [coinRow, if_pos h, B, τ, R', rz]
      simp only [ht, coinAim, cat_zero, Pi.single_zero, add_zero, spare_gain, Up.mean_const]
      split_ifs with dm
      · simp only [cat_zero, Pi.single_zero, add_zero]
      · exact hand_shift (ht ▸ rfl : a.transcript.task = .reshare S key ρ) (by simpa only [ht] using dm) (cut_tail _ _ (map_zero (cutL _))) F
    · have nd : ¬ w.Doomed a.transcript := fun c => h (doom c).1
      refine (hand_real ht nd (maskGap D ρ α 0 1) (maskGap D ρ α 3 4) (R z) F).trans ?_
      simp only [coinRow, if_neg h, B, τ, R', rz, if_neg nd]
      simp [ht, handRow, trim, mix, Task.receivers, ne.ne_empty]
  · by_cases h : st
    · simp only [coinRow, if_pos h, ht, coinAim, cat_zero, Pi.single_zero, add_zero]
    · refine (hand_ideal ht (fun c => h (doom c).1) e F).trans ?_
      simp only [coinRow, if_neg h, ht]
  intro C
  have ct : C.t = a.transcript.task := by rw [fresh_t, ht]; rfl
  have cb : C.base = d := by rw [← hd]; exact Transcript.after_plain (Task.plain_of_new (by rw [due_t, new]; exact ne.ne_empty))
  have cn' : C.t.receivers ≠ ∅ := by rw [ct, new]; exact ne.ne_empty
  have te : C.t.testers = G.members ρ := by rw [Task.testers, if_neg cn', ct, new]
  have dg : C.t.degree true = G.f ρ := by rw [ct, ht]; rfl
  have ld : land C.t = ρ := by rw [ct, ht]; rfl
  have out {j} (hj : j ∈ G.members ρ \ G.corrupt) : j ∉ S := fun c => disjoint_left.1 dj c (mem_sdiff.1 hj).1
  have ce (j) (hj : j ∈ G.members ρ \ G.corrupt) : C.E j .tagTest = T y j := by
    show fill C.t j _ _ .tagTest = _
    rw [ct, ht]
    simp only [fill, out hj, decide_false, World.added, T, ht, shiftTo, Pi.add_apply, Pi.single_eq_of_ne (show Output.keyMask ≠ .pad from nofun), add_zero]
  have tt : C.totT .tagTest = testMasks (skip (5912, 2608) (y .keyMask)) := by
    have h1 : w.secrets a κ .keyMask = secretOf (G.members ρ) (G.f ρ) (w.due a κ s).raw .keyMask := by
      rw [total_raw (x := .keyMask) nofun]; exact (if_pos ⟨rfl, new ▸ ne.ne_empty⟩).trans (by rw [ht]; rfl)
    rw [Crowd.totT, te, dg, total_map (skipL (5912, 2608)) (E' := (w.due a κ s).raw + fun j => vanishing ρ j • (a.transcript.task.untagged y - w.secrets a κ)) (x' := .keyMask) ce,
      total_add, Pi.add_apply, total_Z hG subset_rfl (honest_on hG ne), Pi.sub_apply, h1, add_sub_cancel, skipL_apply, um]
  set Γ' := Γ.put w.committed.length (fun x => gained w a.transcript (B y x) (co x + cn y x)) (maskGap D ρ α 0 1) (maskGap D ρ α 3 4) st with hΓ
  have g : Γ'.pre C.no = (fun x => gained w a.transcript (B y x) (co x + cn y x)) ∧ Γ'.ρ₁ C.no = maskGap D ρ α 0 1 ∧ Γ'.ρ₂ C.no = maskGap D ρ α 3 4 ∧
    Γ'.stuck C.no = st := ⟨update_self .., update_self .., update_self .., update_self ..⟩
  have kn : C.keyNo = key.keyNo := by rw [Crowd.keyNo, ct, ht]
  have fn (x j) (hj : j ∈ G.members ρ \ G.corrupt) : filled s C Γ' x j .keyMask = vanishing ρ j • cut (5912, 2608) (R' x) ∧ filled s C Γ' x j .tagTest = vanishing ρ j • τ y x ∧
      filled s C Γ' x j .pad = padOn (w.pads a.transcript j) (co x + cn y x) j := by
    rw [filled, g.1, ct]
    simp only [gained, B, ht, fill, out hj, decide_false, shiftTo, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, add_zero, sub_zero, Pi.zero_apply, smul_zero, zero_add, ← cat_smul, cut_cat, skip_cat, and_true]
    exact map_smul (cutL _) ..
  have fo (x j) (hj : j ∈ S) : filled s C Γ' x j .key = vanishing a.transcript.task.committee j • R x ∧ filled s C Γ' x j .pad =
      cut (5912, 2608) (padOn (w.pads a.transcript j) (co x + cn y x) j - if a.transcript.task.IsLeader j then cat (5912, 2608) (R' x) (τ y x) else 0) := by
    rw [filled, g.1, ct, kn]
    simp only [gained, B, ht, fill, hj, decide_true, shiftTo, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, add_zero, sub_zero, Pi.zero_apply, smul_zero, zero_add, R, and_self]
  refine ⟨fun _ => ⟨tt ▸ element_masks_zero _, fun h => absurd h cn'⟩, (if_pos (by rw [Tests, ct, ht]; exact Bool.false_ne_true)).mpr
    ⟨fun x j hj nb o ho ho' => ?_, fun h => absurd h cn', fun _ => ⟨kn ▸ based, fun h x j hj => ?_⟩, fun x => ⟨τ y x, fun j hj => ?_, ?_, fun h => ?_⟩,
      fun _ fit a b => ?_, fun h => ?_⟩⟩
  · rw [cb] at nb
    rw [firstSum, if_neg cn', ld, ct]
    rw [ct, old, new] at hj
    by_cases c : j ∈ S
    · refine handSum_old (R := R' x) (τ := τ y x) (old ▸ c) (a.transcript.task.IsLeader j) (fo x j c).1 ((fo x j c).2.trans ?_)
      rw [World.pads_old _ (new ▸ disjoint_left.1 dj c), show a.transcript.task.holders = S by rw [ht]; rfl,
        (padOn_apart (dj.mono sdiff_subset sdiff_subset) (cn0 y x) j).1, hco x j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩) nb]
    · have hj' : j ∈ G.members ρ \ G.corrupt := mem_sdiff.2 ⟨(mem_union.1 (mem_sdiff.1 hj).1).resolve_left c, (mem_sdiff.1 hj).2⟩
      have pads : w.pads a.transcript j = G.members ρ \ G.corrupt := by
        rw [World.pads, Task.side_new (new ▸ (mem_sdiff.1 hj').1), new]
        refine filter_true_of_mem fun i hi _ => or_iff_not_imp_left.2 fun e b hb => not_not.1 fun nm => nb ⟨dt ▸ ct ▸ cn', i,
          mem_erase.2 ⟨e, ?_⟩, .inl ⟨b, (mate j).trans hb, .inl nm⟩⟩
        rw [dt, new]; exact sdiff_subset_sdiff subset_union_right subset_rfl hi
      rw [show notes s C.no = 0 from nz, lump_zero, Pi.zero_apply, sub_zero, ce j hj'] at ho'
      refine handSum_new (old ▸ c) (α := α j) (fun k hk => ?_) (fn x j hj').2.1 ((fn x j hj').2.2.trans ?_)
      · have : 8 * (k + 1) ≤ 48 ∧ 16 * (k + 1) ≤ 96 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
        rw [← element_cut (n := (48, 96)) this, ho', element_cut this, hα y j k hk]
      · rw [pads, (padOn_apart (dj.symm.mono sdiff_subset sdiff_subset) (co0 x) j).2, hcn y x j hj' nb, new]
  · rw [g.2.2.2] at h
    rw [(fn x j (by rwa [ct, new] at hj)).1, ld, kn]
    simp only [R', if_neg fun c => h (doom c).1]
    exact congrArg _ (cut_recGap ..).2
  · rw [(fn x j (te ▸ hj)).2.1, ld]
  · rw [show C.coinAt = 7 by rw [Crowd.coinAt, ct, ht]]
    simp only [τ]
    split_ifs
    · exact spare_coin y
    · rw [handRow, rowOf, element_row _ (by decide)]; rfl
  · rw [g.2.2.2] at h
    simp only [τ, if_neg h]
    rw [handRow, rowOf]
    refine row_congr fun k hk => ?_
    interval_cases k <;> simp [testRow, cn', g.2.1, g.2.2.1]
  · obtain ⟨c, hc⟩ := fit.resolve_left cn'
    rw [te, dg] at hc
    have fit (j) (hj : j ∈ G.members ρ \ G.corrupt) : cut (48, 96) (C.E j .tagTest) = curve (G.f ρ) (fun k => skip (5912, 2608) (c k)) (G.point j) := by
      have := congrArg (skipL (5912, 2608)) (hc j hj)
      rwa [map_curve', dealt, cut_over (m := (48, 96)) (by decide), skipL_apply, skip_cat] at this
    have c0 : cut (48, 96) (C.totT .tagTest) = skip (5912, 2608) (c 0) := by
      rw [Crowd.totT, te, dg, ← cutL_apply, ← total_map (cutL (48, 96)) (E := fun j _ => cut (48, 96) (C.E j .tagTest)) (x := .tagTest) fun _ _ => rfl]
      exact total_on hG ne (E := fun j _ => cut (48, 96) (C.E j .tagTest)) (x := .tagTest) fit
    rw [g.2.1, g.2.2.1]
    refine maskGap_fit hG hD card (fun j hj => ce j hj ▸ hα y j) fit (fun k hk => ?_) a b
    have : 8 * (k + 1) ≤ 48 ∧ 16 * (k + 1) ≤ 96 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    rw [← c0, element_cut this, tt, element_masks_zero _ k hk]
  · rw [g.2.2.2] at h
    rw [te, cb]; exact h
end MoulinHelped.Adaptive.Tags
