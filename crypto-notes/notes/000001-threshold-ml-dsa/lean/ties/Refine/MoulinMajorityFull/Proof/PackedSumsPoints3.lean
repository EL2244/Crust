import Refine.MoulinMajorityFull.Proof.PackedSumsPoints2
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def preS (wd ct : ℕ) (O : List ℕ) (k : ℕ) : ℕ := ((O.take k).map (servedN wd ct)).sum

theorem served_iff {wd ct g n : ℕ} (hw : 0 < wd) (hn : n < ct) :
    (wd * g ≤ n ∧ n < wd * g + servedN wd ct g) ↔ n / wd = g := by
  constructor
  · rintro ⟨a, b⟩
    have hs := servedN_le wd ct g
    apply le_antisymm
    · have : n < (g + 1) * wd := by rw [Nat.succ_mul, Nat.mul_comm]; omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw).2 this)
    · exact (Nat.le_div_iff_mul_le hw).2 (by rw [Nat.mul_comm]; exact a)
  · intro e
    subst e
    have h1 := Nat.div_add_mod n wd
    have h2 := Nat.mod_lt n hw
    generalize n / wd = q at h1 ⊢
    generalize hX : wd * q = X at h1 ⊢
    unfold servedN
    rw [Nat.mul_comm q wd, hX]
    split_ifs <;> omega

variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem take_succ_mem {l : List ℕ} {k x : ℕ} (hk : k < l.length) : x ∈ l.take (k + 1) ↔ x ∈ l.take k ∨ x = l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.mem_append]
  simp only [Option.toList_some, List.mem_singleton]

theorem pts_open_spec (L : Laws I m) (h : SumsIs lay ds ss dg wd ct) (hw : 0 < wd) (hsm : wd ≤ 128 ∧ ct ≤ 2 ^ 26)
    (sums : Slice F) (hsg : Goods L sums.val)
    (o : alloc.vec.Vec Usize) (O : List ℕ) (hO : o.val.map (·.val) = O) (hOp : O.Pairwise (· < ·))
    (hOD : ∀ g ∈ O, g < dealingsN wd ct) (hsl : (O.map (servedN wd ct)).sum ≤ sums.val.length)
    (base : ℕ → ZMod m) (out : secret.Secret (alloc.vec.Vec F)) (ho1 : Goods L (show alloc.vec.Vec F from out).val)
    (ho2 : (show alloc.vec.Vec F from out).val.map L.val = (List.range ct).map base) :
    packed.sums.Layout.points_loop1 I { start := 0#usize, «end» := alloc.vec.Vec.len o } lay.dealers lay.parties lay.degree
      lay.width lay.count lay.telling lay.starts sums out o 0#usize ⦃ res =>
      Goods L (show alloc.vec.Vec F from res).val ∧
      (show alloc.vec.Vec F from res).val.map L.val = (List.range ct).map (fun n => base n +
        if n / wd ∈ O then (sums.val.map L.val).getD (preS wd ct O (O.idxOf (n / wd)) + n % wd) 0 else 0) ⦄ := by
  have hOl : o.val.length = O.length := by rw [← hO, List.length_map]
  have hnd : O.Nodup := hOp.imp (fun h => Nat.ne_of_lt h)
  unfold packed.sums.Layout.points_loop1
  refine span_loop _ (fun p (st : secret.Secret (alloc.vec.Vec F) × Usize) =>
    Goods L (show alloc.vec.Vec F from st.1).val ∧
    (show alloc.vec.Vec F from st.1).val.map L.val = (List.range ct).map (fun n => base n +
      if n / wd ∈ O.take p then (sums.val.map L.val).getD (preS wd ct O (O.idxOf (n / wd)) + n % wd) 0 else 0) ∧
    st.2.val = preS wd ct O p) _ _ _ _ (by simp) ⟨ho1, by rw [ho2]; simp, by simp [preS]⟩ ?_ ?_
  · rintro k it it' ⟨ot, nx⟩ hk en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.points_loop1.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3
    have hk' : k.val < O.length := by rw [← hOl]; simpa using hk
    step as ⟨g, hg⟩
    have hgv : g.val = O[k.val] := by simp only [hg, ← hO, List.getElem_map]
    have hgD : g.val < dealingsN wd ct := by rw [hgv]; exact hOD _ (List.getElem_mem hk')
    have hwg : wd * g.val < ct := by
      have hD : dealingsN wd ct * wd ≤ ct + wd - 1 := by
        unfold dealingsN; simp only [show wd ≠ 0 by omega, if_false, MoulinMajority.Check.ceilDiv]
        exact Nat.div_mul_le_self _ _
      have : g.val * wd + wd ≤ dealingsN wd ct * wd := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgD
      rw [Nat.mul_comm]; omega
    have hgmax : g.val * wd ≤ Usize.max := by have := pkUsizeBig; rw [Nat.mul_comm]; omega
    have hpre : preS wd ct O (k.val + 1) = preS wd ct O k.val + servedN wd ct g.val := by
      unfold preS
      rw [List.take_add_one, List.getElem?_eq_getElem hk', List.map_append, List.sum_append, hgv]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hpre_le : preS wd ct O (k.val + 1) ≤ (O.map (servedN wd ct)).sum := by
      unfold preS; exact ((List.take_sublist _ O).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hcomm : g.val * wd = wd * g.val := Nat.mul_comm _ _
    step with layout_served_spec h g hgmax as ⟨sv, hsv⟩
    step with pts_add_spec L lay.width g sums hsg ct _ ot nx sv (by rw [h.width, hsv]; unfold servedN; split_ifs <;> omega)
      (by rw [j3, hsv]; omega) j1 j2 as ⟨res, nxt, r1, r2, r3⟩
    refine ⟨_, rfl, r1, ?_, by rw [r3, j3, hsv, hpre]⟩
    rw [r2]
    apply List.map_congr_left
    intro n hn
    rw [List.mem_range] at hn
    rw [h.width, hsv]
    have hnot : O[k.val] ∉ O.take k.val := by
      intro hm
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hm
      have := (hnd.getElem_inj_iff (i := j) (j := k.val) (hi := by omega) (hj := hk')).1 (by simpa using e)
      omega
    by_cases hq : n / wd = g.val
    · rw [if_pos ((served_iff hw hn).2 hq)]
      have hmem : n / wd ∈ O.take (k.val + 1) := (take_succ_mem hk').2 (Or.inr (by rw [hq, hgv]))
      have hnt : n / wd ∉ O.take k.val := by rw [hq, hgv]; exact hnot
      have hidx : O.idxOf (n / wd) = k.val := by
        rw [hq, hgv]; have := List.get_idxOf hnd ⟨k.val, hk'⟩; simpa [List.get_eq_getElem] using this
      have hsub : n - wd * g.val = n % wd := by
        have := Nat.div_add_mod n wd; rw [hq] at this; omega
      rw [if_neg hnt, if_pos hmem, hidx, ← j3, hsub, add_zero]
    · have hw' : ¬ (wd * g.val ≤ n ∧ n < wd * g.val + servedN wd ct g.val) := fun x => hq ((served_iff hw hn).1 x)
      rw [if_neg hw']
      have e : n / wd ∈ O.take (k.val + 1) ↔ n / wd ∈ O.take k.val := by
        rw [take_succ_mem hk']; constructor
        · rintro (x | x)
          · exact x
          · exact absurd (x.trans hgv.symm) hq
        · exact Or.inl
      simp only [e]
  · rintro it it' ⟨ot, nx⟩ en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.points_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, j1, ?_⟩
    rw [j2]
    have : O.take (alloc.vec.Vec.len o).val = O := List.take_of_length_le (by simp [hOl])
    rw [this]
end Refine.MoulinMajorityFull.Packed
