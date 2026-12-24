import Refine.MoulinMajority.Proof.Decode.Decode
import Refine.MoulinMajority.Proof.Decode.Fit
open MoulinMajority
/-! # The parties off a polynomial -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

theorem values_at_spec (values : Slice F) (places : Slice Usize) (hv : A.Good values.val)
    (hp : ∀ p ∈ places.val, p.val < values.val.length) : decode.values_at I values places ⦃ r =>
      A.Has r.val places.val.length fun k => A.get values.val ((places.val.map (·.val)).getD k 0) ⦄ := by
  unfold decode.values_at decode.values_at_loop
  refine span_loop _ (fun i s => A.Has s.val i fun k => A.get values.val ((places.val.map (·.val)).getD k 0)) _ _ _ _ (by simp)
    (Arith.has_nil _) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.values_at_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < places.val.length := by simpa using hi
    have := hs.2.1
    step as ⟨p, ep⟩
    have hp' : p.val < values.val.length := ep ▸ hp _ (List.getElem_mem hi')
    step as ⟨t, ht⟩
    step as ⟨v, ev⟩
    rw [ev]; exact hs.snoc (ht ▸ hv.at hp') (by rw [ht, ← Arith.get_of_lt hp', ep]; simp [hi'])
  · intro it s e hs
    simp only [decode.values_at_loop.body, nextOf] at e ⊢
    rw [e]; simpa using hs
theorem off_loop_spec (listed : Slice U8) (points : Slice F) (a : alloc.vec.Vec F) (nd : (nums listed.val).Nodup)
    (hy : A.Good points.val) (hl : points.val.length = listed.val.length) (ha : A.Good a.val) :
    decode.off_at_loop I ⟨0#usize, Slice.len listed⟩ listed points (alloc.vec.Vec.new U8) a ⦃ r =>
      nums r.val = offK (A.poly a.val) (A.col listed.val points.val) (nums listed.val) ⦄ := by
  unfold decode.off_at_loop
  refine span_loop _ (fun i s => nums s.val = offK (A.poly a.val) (A.col listed.val points.val) ((nums listed.val).take i))
    _ _ _ _ (by simp) (by simp [offK]) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.off_at_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < listed.val.length := by simpa using hi
    have hi'' : i.val < points.val.length := by omega
    have hle : s.val.length ≤ i.val := by
      have := congrArg List.length hs
      have h2 := List.length_filter_le (fun s : ℕ => decide ((A.poly a.val).eval (s : K) ≠ A.col listed.val points.val s))
        ((nums listed.val).take i.val)
      simp only [List.length_map, offK, List.length_take] at this h2; omega
    step as ⟨u, eu⟩
    step with point_spec A u as ⟨t, ht, ht'⟩
    step with evaluate_spec (alloc.vec.Vec.deref a) t (by rw [deref_val]; exact ha) ht as ⟨w, hw, hw'⟩
    step as ⟨t2, ht2⟩
    step with A.ne_spec hw (ht2 ▸ hy.at hi'') as ⟨b, hb⟩
    have hc : A.col listed.val points.val u.val = A.val t2 := by
      have := nd.idxOf_getElem i.val (by simpa using hi')
      rw [List.getElem_map, ← eu] at this
      rw [Arith.col, this, ht2]; exact Arith.get_of_lt hi''
    rw [hw', ht', deref_val, ← hc] at hb
    have ht : (nums listed.val).take (i.val + 1) = (nums listed.val).take i.val ++ [u.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi'), List.getElem_map, eu]; rfl
    rw [ht, offK, List.filter_append, ← offK, ← hs]
    split_ifs with c
    · step as ⟨u2, eu2⟩
      step as ⟨v, ev⟩
      rw [ev, eu2, ← eu]; simp [hb.1 c]
    · have : (A.poly a.val).eval (u.val : K) = A.col listed.val points.val u.val := by by_contra h; exact c (hb.2 h)
      simp [this]
  · intro it s e hs
    simp only [decode.off_at_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 (hs.trans ?_)
    rw [List.take_of_length_le (by simp)]
theorem off_at_spec (listed : Slice U8) (points : Slice F) (places : Slice Usize) (f need : Usize) (hs : Rising listed.val)
    (hy : A.Good points.val) (hl : points.val.length = listed.val.length) (hp : Within listed.val.length places.val) :
    decode.off_at I listed points places f need ⦃ r =>
      nums r.val = offOf f.val need.val (A.col listed.val points.val) (nums listed.val) (placed listed.val places.val) ⦄ := by
  unfold decode.off_at
  dsimp only
  set Y := placed listed.val places.val with hY
  set v := A.col listed.val points.val
  have hYl : Y.length = places.val.length := by simp [hY, placed]
  split_ifs with c0
  · refine (spec_ok _).2 ?_
    rw [offOf, decodeK, dif_neg fun h => absurd h.1 (by scalar_tac)]; rfl
  have hf : f.val < Y.length := by scalar_tac
  have nd : (nums listed.val).Nodup := (List.pairwise_cons.1 hs).2.imp ne_of_lt
  have hidx : ∀ p (h : p < listed.val.length), (nums listed.val).idxOf listed.val[p].val = p := fun p h => by
    have := nd.idxOf_getElem p (by simpa using h); simpa using this
  have hseat : ∀ p ∈ places.val, ∃ h : p.val < listed.val.length, (nums listed.val).getD p.val 0 = listed.val[p.val].val :=
    fun p h => ⟨hp.2 p h, by simp [hp.2 p h]⟩
  have hYn : Y.Nodup := hp.1.map_on fun p h p' h' e => by
    obtain ⟨a, ea⟩ := hseat p h
    obtain ⟨b, eb⟩ := hseat p' h'
    rw [ea, eb] at e
    exact UScalar.eq_of_val_eq (by rw [← hidx _ a, e, hidx])
  have hY255 : ∀ s ∈ Y, s ≤ 255 := fun s h => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 h
    obtain ⟨a, ea⟩ := hseat p hp'
    rw [ea]; scalar_tac
  have hlen : Y.length ≤ 256 := by
    simpa using (List.subperm_of_subset hYn fun s h => List.mem_range.2 (Nat.lt_succ_of_le (hY255 s h))).length_le
  have hcast : (Y.map (Nat.cast : ℕ → K)).Nodup := hYn.map_on fun s h s' h' => A.apart (hY255 s h) (hY255 s' h')
  step with points_at_spec A listed places hp.2 as ⟨xs, gx, ex⟩
  step with values_at_spec A points places hy (hl ▸ hp.2) as ⟨ys, hys⟩
  have ey : ys.val.map A.val = Y.map v := List.ext_getElem (by simp [hys.2.1, hYl]) fun i a b => by
    have hi : i < places.val.length := by simpa [hYl] using b
    obtain ⟨c, ec⟩ := hseat _ (List.getElem_mem hi)
    rw [List.getElem_map, (hys.at (by simpa using a)).2]
    simp only [hY, placed, List.getElem_map, v, Arith.col, ec, hidx]
    simp [Arith.get, hi]
  have hxl : xs.val.length = Y.length := by simpa using congrArg List.length ex
  have hpts : A.pts xs.val ys.val = Y.map fun s : ℕ => ((s : K), v s) := by rw [Arith.pts, ex, ey, List.zip_map']
  have hmiss (a : K[X]) : Judge.misses a (A.pts xs.val ys.val) = (offK a v Y).length := by
    rw [hpts, Judge.misses, List.filter_map, List.length_map, offK]; rfl
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨e, ee⟩
  have he : e.val = (Y.length - f.val - 1) / 2 := by scalar_tac
  step with decode_spec A (alloc.vec.Vec.deref xs) (alloc.vec.Vec.deref ys) f e (by rw [deref_val]; exact gx)
    (by rw [deref_val]; exact hys.1) (by rw [deref_val, ex]; exact hcast) (by scalar_tac) as ⟨o, ho⟩
  simp only [deref_val, hmiss] at ho
  rcases o with _ | a
  · refine (spec_ok _).2 ?_
    rw [offOf, decodeK, dif_neg]; · rfl
    rintro ⟨-, a, ha, hm⟩
    rcases ho with h | h | h
    · exact h (by rw [hys.2.1, hxl, hYl])
    · omega
    · have := h a ha; omega
  obtain ⟨ga, la, -, -, hm⟩ := ho
  have hdeg : (A.poly a.val).natDegree ≤ f.val := by rw [ga.has.poly, la]; exact pol_natDegree _ _
  have hd : decodeK f.val v Y = some (A.poly a.val) := by
    have h : f.val < Y.length ∧ ∃ a : K[X], a.natDegree ≤ f.val ∧ (offK a v Y).length ≤ (Y.length - f.val - 1) / 2 :=
      ⟨hf, _, hdeg, he ▸ hm⟩
    rw [decodeK, dif_pos h]
    have hp' : (A.pts xs.val ys.val).length = Y.length := by simp [hpts]
    exact congrArg some (Judge.within_unique (pts := A.pts xs.val ys.val) (by rw [hpts, List.map_map]; exact hcast) (by omega)
      h.2.choose_spec.1 hdeg (by rw [hmiss, hp']; exact h.2.choose_spec.2) (by rw [hmiss, hp', ← he]; exact hm))
  have hX := gx.has
  rw [hxl, hYl] at hX
  step with meets_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref xs) (alloc.vec.Vec.deref ys) (by rw [deref_val]; exact ga)
    (by rw [deref_val]; exact hX) (by rw [deref_val]; exact hys) as ⟨k, hk⟩
  have hk' : k.val + (offK (A.poly a.val) v Y).length = Y.length := by
    rw [← hmiss, misses_pts hX hys, hk, deref_val, hYl]
    convert card_filter_add_card_filter_not (s := range places.val.length) _
    simp
  rw [offOf, hd, Option.elim]
  split_ifs with c1 c2 c2
  · exact (spec_ok _).2 rfl
  · exact absurd (by scalar_tac) c2
  · exact absurd (by scalar_tac) c1
  · exact off_loop_spec A listed points a nd hy hl ga
end Refine.Moulin.Plan
