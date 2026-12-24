import Refine.Graupel.Proof.Offsets
/-! # The ranking of the offsets, and the pick -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
namespace Picking

theorem sorted_ranks {n : ℕ} [NeZero n] (rank : Fin n → ℕ) (hinj : Function.Injective rank) (le : Fin n → Fin n → Bool)
    (hle : ∀ a b, le a b = true ↔ rank a ≤ rank b) :
    (∀ i j, i < j → j < n → rank (((List.finRange n).mergeSort le).getD i 0) < rank (((List.finRange n).mergeSort le).getD j 0)) ∧
    ∀ k, ∃ i < n, ((List.finRange n).mergeSort le).getD i 0 = k := by
  have hp := List.mergeSort_perm (List.finRange n) le
  have hs := List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => (hle _ _).2 (((hle _ _).1 h1).trans ((hle _ _).1 h2)))
    (fun a b => by rw [Bool.or_eq_true, hle, hle]; exact le_total _ _) (List.finRange n)
  have hn := hp.nodup_iff.2 (List.nodup_finRange n)
  generalize (List.finRange n).mergeSort le = L at hp hs hn
  have hl : L.length = n := by rw [hp.length_eq, List.length_finRange]
  refine ⟨fun i j hij hj => ?_, fun k => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    refine lt_of_le_of_ne ((hle _ _).1 (List.pairwise_iff_getElem.1 hs i j (by omega) (by omega) hij)) fun e => ?_
    exact List.pairwise_iff_getElem.1 hn i j (by omega) (by omega) hij (hinj e)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hp.mem_iff.2 (List.mem_finRange k))
    exact ⟨i, hl ▸ hi, by rw [List.getD_eq_getElem _ _ hi, e]⟩

/-- The rank of offset k: its score, and then k. -/
def rankOf (l : List U32) (k : ℕ) : ℕ := l[k]!.val * 8192 + k

theorem next_rank_spec (l : Slice U32) (floor : U64) (hl : l.length = 8192) :
    pick.next_rank l floor ⦃ r => (∀ k < 8192, floor.val ≤ rankOf l.val k → r.val ≤ rankOf l.val k) ∧
      (r.val = 2 ^ 64 - 1 ∨ ∃ k < 8192, r.val = rankOf l.val k ∧ floor.val ≤ r.val) ⦄ := by
  unfold pick.next_rank pick.next_rank_loop
  refine index_loop _ (fun n (r : U64) => (∀ k < n, floor.val ≤ rankOf l.val k → r.val ≤ rankOf l.val k) ∧
      (r.val = 2 ^ 64 - 1 ∨ ∃ k < 8192, r.val = rankOf l.val k ∧ floor.val ≤ r.val)) _ _ _ _ (by simp)
      ⟨by simp, .inl rfl⟩ ?_ ?_
  · rintro k it it' r hk en ⟨h1, h2⟩
    have hk : k.val < 8192 := by scalar_tac
    simp only [pick.next_rank_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩; step as ⟨x', hx'⟩; step as ⟨o, ho⟩; step as ⟨o', ho'⟩
    have e1 : x'.val = l.val[k.val]!.val := by rw [← get_bang _ _ (by scalar_tac), ← hx]; scalar_tac
    have e2 : o'.val = 8192 := by scalar_tac
    have b1 : x'.val < 2 ^ 32 := by scalar_tac
    step as ⟨p, hp⟩
    rw [e2] at hp
    step as ⟨k', hk'⟩
    have e3 : k'.val = k.val := by scalar_tac
    step as ⟨q, hq⟩
    have e : q.val = rankOf l.val k.val := by rw [hq, hp, e1, e3, rankOf]
    split_ifs with c1 c2
    · refine ⟨q, rfl, fun j hj hf => ?_, .inr ⟨k.val, hk, e, by scalar_tac⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · have := h1 j h hf; scalar_tac
      · exact e.le
    · refine ⟨r, rfl, fun j hj hf => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact h1 j h hf
      · scalar_tac
    · refine ⟨r, rfl, fun j hj hf => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact h1 j h hf
      · scalar_tac
  · rintro it it' r en h
    simp only [pick.next_rank_loop.body, en, bind_tc_ok]
    exact ⟨r, rfl, by rwa [show (Slice.len l).val = 8192 by scalar_tac] at h⟩

/-- The challenge at place j. -/
def _root_.Refine.Graupel.Setting.candidate (μ : Bytes) (w : Rounded) (j : Fin 16) : Challenge :=
  sampleInBall (C.O (.H (take 48 (C.O (.H (rankedPoints C.p.table.A μ w j))))))

theorem try_offset_spec (o : pick.Offsets) (μ : Str 64#usize) (w : Slice U16) (n : Usize) (v : Rounded) (j : Fin 16)
    (ho : C.HoldsOffsets o) (hw : Low w.val v) (hn : n.val = (bestOffset C.p.table.A v j).val) :
    @pick.try_offset C.X o μ w n ⦃ r => match r with
      | some x => GoodChallenge (C.candidate (bytes μ.val) v j) ∧ C.HoldsPick x (bytes μ.val) v j
      | none => ¬ GoodChallenge (C.candidate (bytes μ.val) v j) ⦄ := by
  unfold pick.try_offset
  step with moved_spec C o w n v _ ho hw hn as ⟨m, hm⟩
  step with high_bits_spec _ _ (show Low m.deref.val _ by rwa [Rust.deref_val]) as ⟨w1, hw1⟩
  step with commitment_hash_spec C μ _ _ (show IntsAre w1.deref.val _ by rwa [Rust.deref_val]) as ⟨ct, hct⟩
  step with challenge_spec C ct as ⟨c, hc⟩
  step with admissible_holds c _ hc as ⟨b, hb⟩
  have e : sampleInBall (C.O (.H (bytes ct.val))) = C.candidate (bytes μ.val) v j := by rw [hct]; rfl
  split_ifs with h
  · exact ⟨e ▸ hb.1 h, hn, hw1, hct, hc⟩
  · simp only [WP.spec_ok]; exact fun g => h (hb.2 (e ▸ g))

theorem firstGood_some {c : Fin 16 → Challenge} {j : Fin 16} (h : GoodChallenge (c j)) (h' : ∀ i < j, ¬ GoodChallenge (c i)) :
    firstGood c = some j := by
  refine List.find?_eq_some_iff_getElem.2 ⟨by simpa using h, j.val, by simp, by simp, fun i hi => ?_⟩
  simpa using h' ⟨i, by omega⟩ hi
theorem firstGood_none {c : Fin 16 → Challenge} (h : ∀ i, ¬ GoodChallenge (c i)) : firstGood c = none :=
  List.find?_eq_none.2 fun i _ => by simpa using h i

theorem pick_holds (offsets : pick.Offsets) (μ : Str 64#usize) (w : Slice U16) (w' : Rounded)
    (ho : C.HoldsOffsets offsets) (hw : (nats w.val).map (· % 2 ^ 14) = vals w') :
    @pick.pick C.X offsets μ w ⦃ r => match r, chosen C.O C.p.table.A (bytes μ.val) w' with
      | some x, some j => C.HoldsPick x (bytes μ.val) w' j
      | none, none => True
      | _, _ => False ⦄ := by
  have hw := low_of hw
  unfold pick.pick
  step with scores_spec C offsets w w' ho hw as ⟨l, hl⟩
  obtain ⟨hl, hs⟩ := hl
  obtain ⟨L, hbest, hmono, hall⟩ : ∃ L : ℕ → Fin 8192, (∀ j : Fin 16, bestOffset C.p.table.A w' j = L j) ∧
      (∀ i j, i < j → j < 8192 → rankOf l.val (L i) < rankOf l.val (L j)) ∧ ∀ k, ∃ i < 8192, L i = k := by
    refine ⟨_, fun _ => by simp only [bestOffset]; rfl, sorted_ranks (fun k : Fin 8192 => rankOf l.val k) (fun a b e => Fin.ext ?_) _ fun a b => ?_⟩
    · simp only [rankOf] at e; omega
    · rw [decide_eq_true_eq, ← hs a a.isLt, ← hs b b.isLt, Fin.le_def]; simp only [rankOf]; omega
  have hT : pick.TRIED = 16#usize := by unfold pick.TRIED; rfl
  have hchosen : chosen C.O C.p.table.A (bytes μ.val) w' = firstGood (C.candidate (bytes μ.val) w') := rfl
  rw [hchosen]
  unfold pick.pick_loop
  refine loop.spec_decr_nat (fun x : U64 × Usize × Option pick.Pick => 16 - x.2.1.val)
    (fun x => x.2.1.val ≤ 16 ∧ (∀ i < x.2.1.val, rankOf l.val (L i) < x.1.val) ∧ x.1.val ≤ rankOf l.val (L x.2.1.val) ∧
      match x.2.2 with
      | some y => ∃ j, firstGood (C.candidate (bytes μ.val) w') = some j ∧ C.HoldsPick y (bytes μ.val) w' j
      | none => ∀ i : Fin 16, i.val < x.2.1.val → ¬ GoodChallenge (C.candidate (bytes μ.val) w' i)) _ _ _ ?_
    ⟨by decide, by simp, by simp, by simp⟩
  rintro ⟨floor, t, picked⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [pick.pick_loop.body, hT]
  rcases picked with _ | y
  swap
  · obtain ⟨j, e, hj⟩ := h4
    rw [e]
    split_ifs with c1 c2
    · simp at c2
    · simp only [WP.spec_ok]; exact hj
    · simp only [WP.spec_ok]; exact hj
  split_ifs with c1 c2
  · have ht : t.val < 16 := by scalar_tac
    step with next_rank_spec l.deref floor (by rw [Slice.length, Rust.deref_val]; exact hl) as ⟨r, r1, r2⟩
    rw [Rust.deref_val] at r1 r2
    have hb : rankOf l.val (L t.val) < 2 ^ 46 := by
      have : l.val[(L t.val).val]!.val < 2 ^ 32 := by scalar_tac
      rw [rankOf]; omega
    have er : r.val = rankOf l.val (L t.val) := by
      have le := r1 _ (L t.val).isLt h3
      rcases r2 with e | ⟨k, hk, e, hf⟩
      · omega
      · obtain ⟨i, hi, ei⟩ := hall ⟨k, hk⟩
        have ek : k = (L i).val := by rw [ei]
        rw [ek] at e
        rcases lt_trichotomy i t.val with h | h | h
        · have := h2 i h; omega
        · rw [e, h]
        · have := hmono _ _ h hi; omega
    step as ⟨o, ho1⟩; step as ⟨o', ho'⟩
    have e2 : o'.val = 8192 := by scalar_tac
    step as ⟨k, hk⟩; step as ⟨n, hn⟩
    have en : n.val = (bestOffset C.p.table.A w' ⟨t.val, ht⟩).val := by
      have : k.val = (L t.val).val := by rw [hk, er, e2, rankOf]; omega
      have b : k.val < 8192 := this ▸ (L _).isLt
      rw [hbest, ← this, hn, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (b.trans_le (by rcases System.Platform.numBits_eq with h | h <;> simp [h]))
    step with try_offset_spec C offsets μ w n w' ⟨t.val, ht⟩ ho hw en as ⟨p, hp⟩
    step as ⟨f', hf'⟩; step as ⟨t', ht'⟩
    refine ⟨by omega, fun i hi => ?_, ?_, ?_, by omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (ht' ▸ hi) with h | rfl
      · have := hmono _ _ h (by omega); omega
      · omega
    · have := hmono t.val (t.val + 1) (by omega) (by omega); rw [ht']; omega
    · rcases p with _ | x
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 (ht' ▸ hi) with h | h
        · exact h4 i h
        · rwa [show i = ⟨t.val, ht⟩ from Fin.ext h]
      · exact ⟨_, firstGood_some hp.1 fun i hi => h4 i hi, hp.2⟩
  · simp at c2
  · rw [firstGood_none fun i => h4 i (by scalar_tac)]; simp only [WP.spec_ok]

theorem shift_holds (x : pick.Pick) (k : Fin 8192) (h : x.offset.val = k.val) :
    pick.Pick.shift x ⦃ y => IntsAre y.val (shift k) ⦄ := by
  unfold pick.Pick.shift
  rw [N_eq]
  have hk := k.isLt
  step as ⟨n, hn⟩; step as ⟨y, hy⟩; step as ⟨i1, h1⟩
  have hs : (if i1 < 256#usize then Result.ok 1#i64 else Result.ok (-1)#i64) ⦃ s =>
      s.val = if k.val % 512 < 256 then 1 else -1 ⦄ := by
    split_ifs with a b b <;> simp only [WP.spec_ok] <;> scalar_tac
  step with hs as ⟨s, hs⟩
  have hl : y.val.length = 1280 := by rw [hy, List.length_replicate, hn]
  step as ⟨i3, h3⟩
  step as ⟨u, back, hu, hback⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have hl' : (back s).val.length = 1280 := by rw [hback, alloc.vec.Vec.set_val_eq, List.length_set, hl]
  step as ⟨u', back', hu', hback'⟩
  rw [hback', alloc.vec.Vec.set_val_eq]
  refine ints_of_get (by rw [List.length_set, hl']) fun i hi => ?_
  rw [hback, alloc.vec.Vec.set_val_eq, shift]
  dsimp only
  by_cases e1 : i = i3.val
  · rw [get_set_ne _ _ (by omega), if_pos (by omega), e1, get_set_eq _ _ _ (by omega), hs]
  · rw [if_neg (by omega)]
    by_cases e2 : i = i5.val
    · rw [if_pos (by omega), e2, get_set_eq _ _ _ (by rw [List.length_set]; omega)]; rfl
    · rw [get_set_ne _ _ e2, get_set_ne _ _ e1, if_neg (by omega), hy, ← get_bang _ _ (by rw [List.length_replicate]; omega),
        List.getElem_replicate]; rfl

end Picking
end Refine.Graupel
