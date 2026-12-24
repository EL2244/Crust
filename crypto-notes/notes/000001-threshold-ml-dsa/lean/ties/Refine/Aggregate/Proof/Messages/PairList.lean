import Refine.Aggregate.Proof.Check.Address
import Refine.Aggregate.Proof.Messages.Listed
import Refine.Aggregate.Proof.Messages.MathPairList
open Refine.Aggregate.Address aggregate_verify.api.message aggregate_verify.header aggregate_verify.pair_list

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate.Codes aggregate_verify

abbrev indexNats (l : List U32) : List ℕ := l.map (·.val)

theorem indexNats_getD (l : List U32) (i : ℕ) (h : i < l.length) : (indexNats l).getD i 0 = l[i].val := by
  simp [List.getD_eq_getElem?_getD, h]

@[step] theorem indices_spec (s : PairList) :
    PairList.indices s ⦃ r => r.val = s.val.indices.val ⦄ := by
  simp [PairList.indices, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref]

@[step] theorem messages_spec (s : PairList) :
    PairList.messages s ⦃ r => r = s.val.messages ⦄ := by
  simp [PairList.messages, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]

@[step] theorem rising_spec (s : Slice U32) :
    rising s ⦃ b => b = true ↔ (indexNats s.val).Pairwise (· < ·) ⦄ := by
  unfold rising rising_loop
  refine range_scan _ _ (fun k => 1 ≤ k ∧ ∀ i, 1 ≤ i → i < k → i < s.val.length →
    (indexNats s.val).getD (i - 1) 0 < (indexNats s.val).getD i 0) _ ?_ ?_ _ ⟨by simp, fun i h1 h2 => by simp at h2; omega⟩
  · rintro i it it' hi ⟨h1, h⟩ e
    simp only [rising_loop.body, e, bind_tc_ok]
    have hi' : i.val < s.val.length := by simpa using hi
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : (indexNats s.val).getD (i.val - 1) 0 = a.val := by rw [← hi1, indexNats_getD _ _ (by omega), ha]
    have eb : (indexNats s.val).getD i.val 0 = b.val := by rw [indexNats_getD _ _ hi', hb]
    split
    · refine (WP.spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun c => ?_⟩)
      have := (rising_iff _).2 c i.val h1 (by simpa using hi')
      scalar_tac
    · refine (WP.spec_ok _).2 (.inl ⟨rfl, by omega, fun j a1 a2 a3 => ?_⟩)
      by_cases c : j = i.val
      · rw [c, ea, eb]; scalar_tac
      · exact h j a1 (by omega) a3
  · rintro it it' k hk ⟨_, h⟩ e
    simp only [rising_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, iff_of_true rfl ((rising_iff _).1 fun i a1 a2 => ?_)⟩
    have : i < s.val.length := by simpa using a2
    exact h i a1 (by simp at hk; omega) this

@[step] theorem count_below_spec (all : Slice U32) (index : U32) (h : (indexNats all.val).Pairwise (· < ·)) :
    count_below all index ⦃ r => Under (indexNats all.val) r.val index.val ⦄ := by
  unfold count_below count_below_loop
  apply loop.spec_decr_nat (fun q => q.2.val - q.1.val)
    (fun q => q.2.val ≤ all.val.length ∧ Under (indexNats all.val) q.1.val index.val)
  · rintro ⟨lo, hi⟩ ⟨h1, h2⟩
    simp only at h1 h2
    simp only [count_below_loop.body]
    split
    · step as ⟨i, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨mid, hmid⟩
      step as ⟨x, hx⟩
      have hm : mid.val < all.val.length := by scalar_tac
      split
      · step as ⟨lo1, hlo⟩
        refine ⟨h1, ?_, by scalar_tac⟩
        rw [hlo]
        exact under_succ h (by simpa using hm) (by rw [indexNats_getD _ _ hm, ← hx]; scalar_tac)
      · exact (WP.spec_ok _).2 ⟨hm.le, h2, by scalar_tac⟩
    · exact (WP.spec_ok _).2 h2
  · exact ⟨by simp, under_zero _ _⟩

@[step] theorem reached_spec (all : Slice U32) (p : Usize) (index : U32) :
    reached all p index ⦃ r => Reached (indexNats all.val) p.val index.val (r.map (·.val)) ⦄ := by
  unfold reached reached_loop
  apply loop.spec_decr_nat (fun q => all.val.length - q.val)
    (fun q => p.val ≤ q.val ∧ ∀ j, p.val ≤ j → j < q.val → (indexNats all.val).getD j 0 < index.val)
  · rintro q ⟨h1, h2⟩
    simp only [reached_loop.body]
    split
    · have hq : q.val < all.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have ex : (indexNats all.val).getD q.val 0 = x.val := by rw [indexNats_getD _ _ hq, hx]
      split
      · exact (WP.spec_ok _).2 ⟨h1, by simpa using hq, by rw [ex]; scalar_tac, h2⟩
      · step as ⟨q1, hq1⟩
        refine ⟨by omega, fun j a1 a2 => ?_, by omega⟩
        by_cases c : j = q.val
        · rw [c, ex]; scalar_tac
        · exact h2 j a1 (by omega)
    · refine (WP.spec_ok _).2 fun j a1 a2 => h2 j a1 ?_
      simp at a2
      scalar_tac
  · exact ⟨le_rfl, fun j a b => by omega⟩

theorem places_loop_spec (wanted all : Slice U32) (p : Usize) (out : alloc.vec.Vec Usize) (ho : out.val = [])
    (ha : (indexNats all.val).Pairwise (· < ·)) (hw : (indexNats wanted.val).Pairwise (· < ·))
    (hp : ∀ w ∈ indexNats wanted.val, Under (indexNats all.val) p.val w) :
    PairList.places_loop ⟨0#usize, wanted.len⟩ wanted all p out
    ⦃ r => r.map (fun v => nats v.val) = placesOf (indexNats all.val) (indexNats wanted.val) ⦄ := by
  unfold PairList.places_loop
  refine range_loop _ _ (fun k (q : Usize × alloc.vec.Vec Usize) => k ≤ wanted.val.length ∧
    (∀ w ∈ (indexNats wanted.val).take k, w ∈ indexNats all.val) ∧
    nats q.2.val = ((indexNats wanted.val).take k).map (fun w => (indexNats all.val).idxOf w) ∧
    ∀ j, k ≤ j → j < wanted.val.length → Under (indexNats all.val) q.1.val ((indexNats wanted.val).getD j 0))
    _ ?_ ?_ _ (p, out) ⟨by simp, by simp, by simp [ho, nats], fun j _ hj => hp _ ?_⟩
  · rintro i it it' ⟨a, v⟩ hi ⟨_, h1, h2, h3⟩ e
    simp only at h2 h3
    simp only [PairList.places_loop.body, e, bind_tc_ok]
    have hi' : i.val < wanted.val.length := by simpa using hi
    have hl : v.val.length = i.val := by
      have := congrArg List.length h2
      simp at this
      omega
    step as ⟨w, hw'⟩
    have ew : (indexNats wanted.val).getD i.val 0 = w.val := by rw [indexNats_getD _ _ hi', hw']
    have mw : w.val ∈ indexNats wanted.val := List.mem_map.2 ⟨_, List.getElem_mem hi', by rw [hw']⟩
    have hu := h3 i.val le_rfl hi'
    rw [ew] at hu
    step as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inr ⟨_, rfl, (placesOf_none mw (ho.none_not_mem hu)).symm⟩)
    | some b =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      have hb : b.val < all.val.length := by simpa using ho.2.1
      step as ⟨x, hx⟩
      step as ⟨w', hw''⟩
      have ex : (indexNats all.val).getD b.val 0 = x.val := by rw [indexNats_getD _ _ hb, hx]
      rw [show w' = w by rw [hw', hw'']]
      by_cases c : x = w
      · simp only [c, bne_self_eq_false, Bool.false_eq_true, if_false, bind_tc_ok]
        step as ⟨v1, hv1⟩
        obtain ⟨k1, k2, k3⟩ := Reached.hit hu ho (by rw [ex, c])
        have et : (indexNats wanted.val).take (i.val + 1) = (indexNats wanted.val).take i.val ++ [w.val] := by
          rw [List.take_add_one, ← ew, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi')]
          rfl
        refine .inl ⟨_, rfl, by omega, ?_, ?_, fun j a1 a2 => k3 _ ?_⟩
        · rw [et]
          intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact h1 y hy
          · rw [List.mem_singleton.1 hy]; exact k1
        · simp only [et, hv1, nats, List.map_append] at h2 ⊢
          rw [h2]
          simp [k2]
        · rw [← ew]
          exact pairwise_getD hw (by omega) (by simpa using a2)
      · simp only [show (x != w) = true from bne_iff_ne.2 c, if_true]
        refine (WP.spec_ok _).2 (.inr ⟨_, rfl, (placesOf_none mw (Reached.ne_not_mem ha hu ho ?_)).symm⟩)
        rw [ex]
        exact fun d => c (by scalar_tac)
  · rintro it it' ⟨a, v⟩ k hk ⟨h0, h1, h2, _⟩ e
    simp only [PairList.places_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simpa using hk)] at h1 h2
    exact (WP.spec_ok _).2 ⟨_, rfl, by rw [placesOf_some h1, ← h2]; rfl⟩
  · rw [indexNats_getD _ _ hj]
    exact List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩

@[step] theorem places_spec (s : PairList) (wanted : Slice U32) (h : PairListOk s)
    (hw : (wanted.val.map (·.val)).Pairwise (· < ·)) : PairList.places s wanted
    ⦃ r => r.map (fun v => nats v.val) = placesOf (indicesIn s) (wanted.val.map (·.val)) ⦄ := by
  unfold PairList.places
  step as ⟨all, hall⟩
  have ha : (indexNats all.val).Pairwise (· < ·) := by rw [hall]; exact h.rising
  rw [show indicesIn s = indexNats all.val by rw [hall]; rfl]
  step as ⟨b, hb⟩
  refine WP.spec_bind (Pₘ := fun p => ∀ w ∈ indexNats wanted.val, Under (indexNats all.val) p.val w) ?_ fun p hp =>
    places_loop_spec wanted all p _ rfl ha hw hp
  split
  · exact (WP.spec_ok _).2 fun w _ => under_zero _ _
  · have h0 : 0 < wanted.val.length := by
      rename_i c
      rcases e : wanted.val with _ | _
      · simp [hb, e] at c
      · simp
    step as ⟨w, hw0⟩
    step as ⟨p, hp⟩
    rename_i y hy
    intro j a1 a2
    refine lt_of_lt_of_le (hp j a1 a2) ?_
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
    have e0 : w.val = (indexNats wanted.val).getD 0 0 := by rw [indexNats_getD _ _ h0, hw0]
    rw [e0, ← List.getD_eq_getElem _ 0 hn]
    rcases n with _ | n
    · exact le_rfl
    · exact (pairwise_getD hw (by omega) hn).le

def IndicesOk (indices : List ℕ) : Prop := indices ≠ [] ∧ indices.Pairwise (· < ·) ∧ ∀ x ∈ indices, x < 16320

theorem wide_indices_spec : RING_KEYS ⦃ r => r.val = 16320 ⦄ := by
  unfold RING_KEYS keys_a_shard LARGE_LN
  simp only [wide_each, spare_each, bind_tc_ok, if_true]
  rw [if_pos (by scalar_tac)]
  step*

theorem taken_spec : TAKEN ⦃ r => r.val = 16321 ⦄ := by
  unfold TAKEN
  step with wide_indices_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : i1.val = 16320 := by
    rw [hi1, UScalar.cast_val_eq, hi]
    exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*])
  step as ⟨r, hr⟩
  omega

theorem filled_loop_spec {M I : Type} (ar : core.convert.AsRef M Message)
    (it : core.iter.traits.iterator.Iterator I (U32 × M)) (pairs : I) (room : Usize)
    (l : List (U32 × Message)) (hl : Hands ar it 16321 pairs l) (hm : ∀ x ∈ l, MessageOk x.2)
    (hr : room.val ≤ 16321) (indices : alloc.vec.Vec U32) (hs : indices.val = []) (ms : messages.MessageList)
    (h0 : packedOf ms = emptyM) : PairList.filled_loop ar it pairs room indices ms
    ⦃ r => r.1.val = l.map (·.1) ∧ Building (packedOf r.2) (l.map fun x => msgOf x.2) ⦄ := by
  unfold PairList.filled_loop
  apply loop.spec_decr_nat (fun q => 16321 - q.2.1.val.length)
    (fun q => ∃ n pre rest, n + pre.length = 16321 ∧ l = pre ++ rest ∧ Hands ar it n q.1 rest ∧
      q.2.1.val = pre.map (·.1) ∧ Building (packedOf q.2.2) (pre.map fun x => msgOf x.2))
  · rintro ⟨p, v, m⟩ ⟨n, pre, rest, h1, h2, h3, h4, h5⟩
    simp only at h3 h4 h5
    simp only [PairList.filled_loop.body]
    step with taken_spec as ⟨t, ht⟩
    have hv : v.val.length = pre.length := by simp [h4]
    cases h3 with
    | stop =>
      rw [if_neg (by scalar_tac)]
      exact (WP.spec_ok _).2 (by simpa [h2] using ⟨h4, h5⟩)
    | ended e =>
      rw [if_pos (by scalar_tac), e]
      simp only [bind_tc_ok]
      exact (WP.spec_ok _).2 (by simpa [h2] using ⟨h4, h5⟩)
    | @item n _ p' s x f tl e1 e2 hy =>
      rw [if_pos (by scalar_tac), e1]
      simp only [bind_tc_ok]
      step as ⟨v1, hv1⟩
      rw [e2]
      simp only [bind_tc_ok]
      step with add_spec m f room _ h5 (by simp; omega) (hm (s, f) (by simp [h2])) (by omega) as ⟨m1, hm1⟩
      refine ⟨⟨n, pre ++ [(s, f)], tl, by simp; omega, by simp [h2], hy, by simp [hv1, h4], by simpa using hm1⟩, ?_⟩
      simp [hv1]
      omega
  · exact ⟨16321, [], l, rfl, rfl, hl, hs, h0 ▸ building_empty⟩

theorem filled_spec {M I : Type} (ar : core.convert.AsRef M Message)
    (it : core.iter.traits.iterator.Iterator I (U32 × M)) (pairs : I) (room : Usize)
    (l : List (U32 × Message)) (hl : Hands ar it 16321 pairs l) (hm : ∀ x ∈ l, MessageOk x.2)
    (hr : room.val ≤ 16321) : PairList.filled ar it pairs room ⦃ r =>
      match r with
      | .Ok s => IndicesOk (l.map (·.1.val)) ∧ PairListOk s ∧ pairsOf s = l.map fun x => (x.1.val, msgOf x.2)
      | .Err _ => ¬ IndicesOk (l.map (·.1.val)) ⦄ := by
  unfold PairList.filled
  step as ⟨ms, h0⟩
  step with filled_loop_spec ar it pairs room l hl hm hr (alloc.vec.Vec.with_capacity U32 room) rfl ms h0 as ⟨v, m, hv, hb⟩
  step as ⟨b, hr⟩
  have es : indexNats v.val = l.map (·.1.val) := by rw [hv]; simp
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref], es] at hr
  rw [base.demand_eq]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 fun c => absurd (hr.2 c.2.1) (by simp)
  | true =>
    have hp := hr.1 rfl
    simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.is_empty]
    split
    · rename_i c
      exact (WP.spec_ok _).2 fun d => d.1 (by rw [← es]; simpa using c)
    rename_i c
    have hne : l.map (·.1.val) ≠ [] := by rw [← es]; simpa using c
    have hlen : 0 < v.val.length := List.length_pos_iff.2 (by simpa using c)
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    have hy : (core.convert.num.FromU64U32.from x).val = x.val := by simp
    generalize core.convert.num.FromU64U32.from x = y at hy ⊢
    step with wide_indices_spec as ⟨w, hw⟩
    have ex : (l.map (·.1.val)).getD ((l.map (·.1.val)).length - 1) 0 = y.val := by
      rw [← es, indexNats_getD _ _ (by simp; omega), hy, hx]
      simp [hi1]
    have hlast := last_lt_iff (n := 16320) hp hne
    rw [ex] at hlast
    split
    · exact (WP.spec_ok _).2 fun d => by have := hlast.2 d.2.2; scalar_tac
    have hu := hlast.1 (by scalar_tac)
    step as ⟨e, he⟩
    obtain ⟨k1, k2⟩ := listedOk_of (he ▸ hb.ended)
    simp only [alloc.sync.Arc.new, bind_tc_ok]
    have hc : e.count.val = l.length := by rw [← listOf_length, k2, List.length_map]
    have es' : indicesIn ⟨⟨v, e⟩⟩ = l.map (·.1.val) := es
    refine (WP.spec_ok _).2 ⟨⟨hne, hp, hu⟩, ⟨k1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hc.trans (by simp [indicesIn, hv])
    · exact es' ▸ hne
    · exact es' ▸ hp
    · exact es' ▸ hu
    · show (indexNats v.val).zip (messagesOf e) = _
      rw [es, k2, List.zip_map']

end Refine.Aggregate.Messages
