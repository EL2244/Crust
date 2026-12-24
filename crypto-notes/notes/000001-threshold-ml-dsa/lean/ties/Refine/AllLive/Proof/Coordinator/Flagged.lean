import Refine.AllLive.Proof.Coordinator.Ready
import Refine.AllLive.Proof.Party.Wanted
/-! # Session::flagged: the attempts that all accept, and the request -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

theorem keep_spec (bits all : Slice U8) (h : all.val.length ≤ bits.val.length) : coordinator.keep bits all ⦃ y =>
    y.val.length = all.val.length ∧ ∀ k < all.val.length, (y.val[k]!).val = (all.val[k]!).val &&& (bits.val[k]!).val ⦄ := by
  unfold coordinator.keep coordinator.keep_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u.val = (all.val[j]!).val &&& (bits.val[j]!).val) _ _ all (by simp)
    (by simp) ?_ ?_) fun y h => ⟨h.1, fun k hk => h.2.1 k (Nat.zero_le _) (by simpa using hk)⟩
  · intro i it it' s _ hi e hl _ h2
    unfold coordinator.keep_loop.body
    simp only [e, bind_tc_ok, Std.lift, uncurry_apply_pair]
    have hi' : i.val < all.val.length := by simpa using hi
    refine spec_bind (slice_index bits i (by omega)) fun a ha => spec_bind (slice_index s i (by omega)) fun b hb => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, b &&& a, by rw [UScalar.val_and, ha, hb, h2 _ (.inr le_rfl)], by rw [hs']; simp, rfl⟩
  · intro it it' s e
    simp [coordinator.keep_loop.body, e]
/-- Attempt k is accepted in each of the first n values. -/
def allOf (K : ℕ) (vs : List Bytes) (n : ℕ) : Fin K → Bool := fun k => (List.range n).all fun j => bitsOf K (vs.getD j []) k
theorem common_spec (vs : Slice (alloc.vec.Vec U8)) (count : Usize) {K : ℕ} (hK : count.val = K) (h : vs.val.length ≤ 25) :
    coordinator.common vs count ⦃ all first => first.val = (firstBadBits (owned vs.val) K).elim 0 (· + 1) ∧
      (first.val = 0 → IsBits all.val (allOf K (owned vs.val) vs.val.length)) ⦄ := by
  unfold coordinator.common coordinator.common_loop firstBadBits
  rw [owned_length]
  step as ⟨ones, hones⟩
  refine index_loop _ (fun n (s : alloc.vec.Vec U8 × U16) => s.1.val.length = K ∧
    s.2.val = firstAt (fun j => ¬ ∃ f : Fin K → Bool, (owned vs.val).getD j [] = bitsBytes f) n ∧
    (s.2.val = 0 → IsBits s.1.val (allOf K (owned vs.val) n))) _ _ _ _ (by simp)
    ⟨by rw [hones]; simp [hK], rfl, fun _ => ⟨by rw [hones]; simp [hK], fun k => ?_⟩⟩ ?_ ?_
  · show (ones.val[k.val]!).val = _
    rw [hones, getElem!_pos (List.replicate _ _) k.val (by rw [List.length_replicate, hK]; exact k.isLt), List.getElem_replicate]; rfl
  · rintro j it it' ⟨all, first⟩ hj e ⟨l, f, b⟩
    have hj : j.val < vs.val.length := by simpa using hj
    dsimp only at l f b
    unfold coordinator.common_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨v, hv⟩
    have ev : bytes v.deref.val = (owned vs.val).getD j.val [] := by rw [deref_val, owned_at _ hj, hv]
    refine spec_bind (take_bits_spec v.deref count) fun o ho => ?_
    replace ho := ho K hK
    rw [ev] at ho
    cases o with
    | none =>
      refine note_spec first j (by omega) (fun f => cont (it', all, f)) fun y hy => ⟨_, rfl, l, ?_, fun z => ?_⟩
      · rw [firstAt_succ, ← f, if_pos (decide_eq_true ho)]; exact hy
      · exact absurd z (by show y.val ≠ 0; rw [hy]; split <;> omega)
    | some bits =>
      refine spec_bind (keep_spec _ _ (by rw [deref_val]; exact (l.trans ho.1.1.symm).le)) fun y ⟨y1, y2⟩ =>
        (spec_ok _).2 ⟨_, rfl, y1.trans l, ?_, fun z => ⟨y1.trans l, fun k => ?_⟩⟩
      · rw [firstAt_succ, ← f, decide_eq_false (not_not.2 ⟨_, ho.2⟩)]
        show first.val = if _ then 0 else _; split <;> omega
      · refine (y2 k.val (k.isLt.trans_eq l.symm)).trans ?_
        show (all.val[k.val]!).val &&& _ = _
        rw [(b z).2 k, deref_val, ho.1.2 k, allOf, allOf, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        generalize List.all _ _ = s; generalize bitsOf _ _ _ = t
        cases s <;> cases t <;> rfl
  · rintro it it' ⟨all, first⟩ e ⟨_, f, b⟩
    unfold coordinator.common_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [firstAt] using f, by simpa using b⟩
omit X in
theorem narrow16 (j : Usize) (h : j.val < 65535) : (UScalar.cast .U16 j).val = j.val := by scalar_tac
omit X in
theorem finRange_take_succ {K n : ℕ} (h : n < K) : (List.finRange K).take (n + 1) = (List.finRange K).take n ++ [⟨n, h⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.getElem_finRange]; rfl

theorem desk_flagged_claim (hX : Computes φ O) : ∀ r ∈ rows, ∀ s rec d g, IsDesk φ O r s rec d → (links φ O r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.flagged s g vs ⦃ y =>
    if d.stage ≠ 3 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d else
    match firstBadBits (owned vs.val) r.K with
    | some j => Refuses y.1 (.party (j + 1)) ∧ IsDesk φ O r y.2 rec d
    | none =>
      let all : Fin r.K → Bool := fun k => (List.range r.N).all fun j => bitsOf r.K ((owned vs.val).getD j []) k
      let asked := askedOf φ O rec d all
      Gives y.1 (fun out => out.map (fun v => bytes v.val) = if asked = [] then none else some (wantBytesList asked)) ∧
        IsDesk φ O r y.2 rec (flaggedDesk d asked all) ⦄ := by
  intro r hr s rec d g hs hg vs
  have hg : IsGroup φ O g rec := hg
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have ⟨_, k805⟩ := (tame hr).K
  have hid := (tame hr).hid
  have big := usize_big
  unfold coordinator.Session.flagged coordinator.Session.flagged_loop
  refine spec_bind (ready_own hs hg _ _) fun y hy => ?_
  by_cases c : d.stage ≠ 3 ∨ vs.length ≠ r.N
  · rw [if_pos (by simpa using c)] at hy
    simp only [if_pos c, hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  rw [if_neg (by simpa using c)] at hy
  have lv : vs.val.length = r.N := not_not.1 (not_or.1 c).2
  have st : d.stage = 3 := not_not.1 (not_or.1 c).1
  simp only [if_neg c, hy, try_ok, bind_tc_ok]
  refine spec_bind (common_spec vs _ hg.row.attempts (by omega)) ?_
  rintro ⟨all, j⟩ ⟨hj, hall⟩
  simp only [uncurry_apply_pair]
  cases off : firstBadBits (owned vs.val) r.K with
  | some n =>
    rw [off] at hj
    simp only [require_some hj, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨blames hj, hs⟩
  | none =>
  rw [off] at hj
  replace hall := hall hj
  rw [lv] at hall
  simp only [require_zero hj, try_ok, bind_tc_ok]
  show _ ⦃ (y : Res (Option (alloc.vec.Vec U8)) × coordinator.Session) => Gives y.1 (fun out => out.map (fun v => bytes v.val) =
    if askedOf φ O rec d (allOf r.K (owned vs.val) r.N) = [] then none
    else some (wantBytesList (askedOf φ O rec d (allOf r.K (owned vs.val) r.N)))) ∧ IsDesk φ O r y.2 rec
      (flaggedDesk d (askedOf φ O rec d (allOf r.K (owned vs.val) r.N)) (allOf r.K (owned vs.val) r.N)) ⦄
  generalize allOf r.K (owned vs.val) r.N = acc at hall
  obtain ⟨e1, e2⟩ := hs.early (by omega)
  have p0 : s.picks.val = [] := List.forall₂_nil_right_iff.1 (e1 ▸ hs.picks)
  let good (k : Fin r.K) := acc k && (pickOf φ O rec d k).isSome
  let asked (n : ℕ) := (((List.finRange r.K).take n).filter good).take 2
  let I (n : ℕ) (x : coordinator.Session × alloc.vec.Vec U8) := x.1 = { s with picks := x.1.picks, passed := x.1.passed } ∧
    List.Forall₂ (fun x k => ∃ p, pickOf φ O rec d k = some p ∧ IsPick x p) x.1.picks.val (asked n) ∧
    x.1.passed.val = (((List.finRange r.K).take n).filter fun k => acc k).length ∧ bytes x.2.val = wantBytesList (asked n)
  refine spec_bind (index_loop _ I (I r.K) _ _ _ (by simp) ⟨rfl, by rw [p0]; exact .nil, hs.passed.trans e2, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨x, req⟩ hk e ⟨i1, i2, i3, i4⟩
    have hk : k.val < r.K := by simpa [hall.1] using hk
    dsimp only at i1 i2 i3 i4
    have bit := hall.2 ⟨k.val, hk⟩
    have lp := i2.length_eq
    have two : (asked k.val).length ≤ 2 := List.length_take_le ..
    have few : x.passed.val ≤ k.val := i3 ▸ (List.length_filter_le ..).trans (List.length_take_le ..)
    have lr : req.val.length ≤ 4 := by
      rw [← bytes_length, i4, wantBytesList, List.length_flatMap]
      simp only [le16, le_length, List.map_const', List.sum_replicate, smul_eq_mul]; omega
    have same (h : good ⟨k.val, hk⟩ = false ∨ (asked k.val).length = 2) : asked (k.val + 1) = asked k.val := by
      simp only [asked, finRange_take_succ hk, List.filter_append] at h ⊢
      rcases h with h | h
      · simp [h]
      · exact List.take_append_of_le_length (by rw [List.length_take] at h; omega)
    unfold coordinator.Session.flagged_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) all k ⦃ b => b.val = (acc ⟨k.val, hk⟩).toNat ⦄ :=
      spec_mono (vec_index all k (hk.trans_eq hall.1.symm)) fun b hb => hb ▸ bit
    refine spec_bind idx fun b hb => ?_
    have wide : (core.convert.num.FromU64U8.from b).val = b.val := by simp
    have b1 : b.val ≤ 1 := hb ▸ Bool.toNat_le _
    refine spec_bind (U64.add_spec (by rw [wide]; simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega)) fun n hn =>
      spec_bind idx fun b' hb' => ?_
    have cnt : n.val = (((List.finRange r.K).take (k.val + 1)).filter fun k => acc k).length := by
      rw [hn, wide, hb, i3, finRange_take_succ hk, List.filter_append, List.length_append]
      cases h : acc ⟨k.val, hk⟩ <;> simp [h]
    have skip (h : good ⟨k.val, hk⟩ = false ∨ (asked k.val).length = 2) :
        ∃ s', (cont (it', { x with passed := n }, req) : ControlFlow _ (coordinator.Session × alloc.vec.Vec U8)) = cont (it', s') ∧
          I (k.val + 1) s' := ⟨_, rfl, by rw [i1], same h ▸ i2, cnt, same h ▸ i4⟩
    split
    swap
    · rename_i no
      refine (spec_ok _).2 (skip (.inl ?_))
      cases h : acc ⟨k.val, hk⟩
      · simp [good, h]
      · exact absurd (UScalar.eq_of_val_eq (by rw [hb', h]; rfl)) no
    rename_i yes
    have ha : acc ⟨k.val, hk⟩ = true := by
      rw [yes] at hb'
      cases h : acc ⟨k.val, hk⟩
      · rw [h] at hb'; cases hb'
      · rfl
    have ans : params.ANSWERS.val = 2 := by unfold params.ANSWERS; rfl
    split
    swap
    · rename_i full
      have : ¬ x.picks.len.val < params.ANSWERS.val := full
      rw [vec_len_val, ans, lp] at this
      exact (spec_ok _).2 (skip (.inr (by omega)))
    rename_i room
    replace room : x.picks.len.val < params.ANSWERS.val := room
    rw [vec_len_val, ans, lp] at room
    have xs : x.sum = s.sum := by rw [i1]
    have xd : x.seeds = s.seeds := by rw [i1]
    have xm : x.mu = s.mu := by rw [i1]
    refine spec_bind (open_spec hX hr hg _ _ ((congrArg bytes (deref_val _)).trans (xs ▸ hs.sum)) ((congrArg bytes (deref_val _)).trans (xd ▸ hs.seeds st.ge))
      k 1#usize hk) fun w ⟨w1, w2, w3⟩ => ?_
    have w3 := w3 ⟨k.val, hk⟩ 0 Nat.one_pos rfl
    rw [mul_zero, List.drop_zero, hg.gid, ← hs.gid.2] at w3
    refine spec_bind (steer_spec hX _ _ _ _ hg.steer hg.row.hidden (by omega) (by rw [deref_val]; exact w1)
      (by rw [deref_val]; exact w2)) fun o ho => ?_
    rw [deref_val, w3, xm, hs.mu] at ho
    replace ho : Option.Rel IsPick o (pickOf φ O rec d ⟨k.val, hk⟩) := ho
    generalize hp : pickOf φ O rec d ⟨k.val, hk⟩ = t at ho
    cases ho with
    | none => exact (spec_ok _).2 (skip (.inl (by simp [good, hp])))
    | some pick =>
      have grow : asked (k.val + 1) = asked k.val ++ [⟨k.val, hk⟩] := by
        have short : (((List.finRange r.K).take k.val).filter good).length < 2 := by
          have := room; simp only [asked, List.length_take] at this; omega
        simp only [asked, finRange_take_succ hk, List.filter_append]
        rw [List.filter_cons_of_pos (by simp [good, ha, hp]), List.filter_nil, List.take_of_length_le short.le,
          List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]
      have cast := narrow16 k (by omega)
      step as ⟨v, hv⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun req' hreq => (spec_ok _).2 ⟨_, rfl, by rw [i1], ?_, cnt, ?_⟩
      · show List.Forall₂ _ v.val _
        rw [hv, grow]; exact List.rel_append i2 (.cons ⟨_, hp, pick⟩ .nil)
      · show bytes req'.val = _
        rw [hreq, bytes_append, i4, grow, to_slice_val, u16_to_le, cast]; simp [wantBytesList, le16]
  · rintro it it' ⟨x, req⟩ e h
    unfold coordinator.Session.flagged_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hall.1] using h⟩
  rintro ⟨x, req⟩ ⟨i1, i2, i3, i4⟩
  have whole : (List.finRange r.K).take r.K = List.finRange r.K := List.take_of_length_le (by simp)
  have ea : asked r.K = askedOf φ O rec d acc := by simp only [asked, whole]; rfl
  dsimp only at i1 i2 i3 i4
  rw [ea] at i2 i4
  rw [whole] at i3
  have desk : IsDesk φ O r { x with stage := 4#u8 } rec (flaggedDesk d (askedOf φ O rec d acc) acc) := by
    rw [i1]
    exact ⟨hs.gid, rfl, hs.digests, hs.sum, hs.mu, fun _ => hs.seeds st.ge, i2, fun h => absurd h (by show ¬ 4 ≤ 3; omega),
      List.length_take_le .., by show _ = d.passed + _; rw [e2, Nat.zero_add]; exact i3⟩
  have empty : req.val = [] ↔ askedOf φ O rec d acc = [] := by
    rw [← bytes_inj, i4]
    cases askedOf φ O rec d acc <;> simp [wantBytesList, le16_eq]
  simp only [uncurry_apply_pair]
  step as ⟨b, hb⟩
  split <;> rename_i c' <;> rw [spec_ok]
  · exact ⟨⟨_, rfl, by rw [if_pos (empty.1 (by simpa [hb] using c'))]; rfl⟩, desk⟩
  · exact ⟨⟨_, rfl, by rw [if_neg (fun h => c' (by simpa [hb] using empty.2 h)), ← i4]; rfl⟩, desk⟩
end AllLive.Tie
