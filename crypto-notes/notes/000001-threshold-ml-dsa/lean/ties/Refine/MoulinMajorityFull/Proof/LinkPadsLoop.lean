import Refine.MoulinMajorityFull.Proof.LinkMath
import Refine.MoulinMajorityFull.Proof.StreamDraws
import Rust.MoulinMajorityFull.Funs.Link
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset Refine.MoulinMajorityFull.LinkMath
variable [X : MoulinMajority.Rust.Ext]

theorem add_pads_inner_spec (x : link.Link) (label : Str) (pad : link.Pad) (others : Slice Usize) (st : ℕ → MoulinMajority.Stream)
    (hst : ∀ q ∈ others.val, x.pad_stream label pad q ⦃ s => Opens s (st q.val) ⦄)
    (first last : Usize) (hl : last.val ≤ others.val.length)
    (streams : alloc.vec.Vec hash.Stream) (adds : alloc.vec.Vec Bool) (k : Usize) (hk : first.val ≤ k.val ∧ k.val ≤ last.val)
    (hs : streams.val.length = k.val - first.val) (ha : adds.val.length = k.val - first.val)
    (ho : ∀ l (h : l < streams.val.length), Opens streams.val[l] (st others.val[first.val + l]!.val))
    (hd : ∀ l < adds.val.length, adds.val[l]! = decide (x.place.val < others.val[first.val + l]!.val)) :
    link.Link.add_pads_loop0_loop0 x label pad others last streams adds k ⦃ r =>
      r.1 = x ∧ r.2.1.val.length = last.val - first.val ∧ r.2.2.val.length = last.val - first.val ∧
      (∀ l (h : l < r.2.1.val.length), Opens r.2.1.val[l] (st others.val[first.val + l]!.val)) ∧
      ∀ l < r.2.2.val.length, r.2.2.val[l]! = decide (x.place.val < others.val[first.val + l]!.val) ⦄ := by
  unfold link.Link.add_pads_loop0_loop0
  refine loop.spec_decr_nat (fun y => last.val - y.2.2.val) (fun y => first.val ≤ y.2.2.val ∧ y.2.2.val ≤ last.val ∧
    y.1.val.length = y.2.2.val - first.val ∧ y.2.1.val.length = y.2.2.val - first.val ∧
    (∀ l (h : l < y.1.val.length), Opens y.1.val[l] (st others.val[first.val + l]!.val)) ∧
    (∀ l < y.2.1.val.length, y.2.1.val[l]! = decide (x.place.val < others.val[first.val + l]!.val))) _ _ _ ?_
    ⟨hk.1, hk.2, hs, ha, ho, hd⟩
  rintro ⟨ss, ad, j⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  unfold link.Link.add_pads_loop0_loop0.body
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
  dsimp only at *
  split
  · rename_i lt
    have jl : j.val < others.val.length := by scalar_tac
    step as ⟨q, hq⟩
    have hmem : q ∈ others.val := by rw [hq]; exact List.getElem_mem _
    step with hst q hmem as ⟨s, hs'⟩
    step as ⟨ss', hss⟩
    step as ⟨q', hq'⟩
    step as ⟨ad', had⟩
    step as ⟨j', hj⟩
    have lenss : ss'.val.length = ss.val.length + 1 := by rw [hss]; simp
    have lenad : ad'.val.length = ad.val.length + 1 := by rw [had]; simp
    refine ⟨by scalar_tac, by scalar_tac, by rw [lenss, a3]; scalar_tac, by rw [lenad, a4]; scalar_tac, ?_, ?_, by scalar_tac⟩
    · intro l hl
      by_cases e : l < ss.val.length
      · have := a5 l e
        simp only [hss, List.getElem_append_left e]
        exact this
      · have el : l = ss.val.length := by rw [lenss] at hl; omega
        have ej : first.val + l = j.val := by rw [el, a3]; omega
        simp only [hss, el, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [← el, ej, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem jl]
        simp only [Option.getD_some]
        rw [← hq]
        exact hs'
    · intro l hl
      by_cases e : l < ad.val.length
      · rw [had, List.getElem!_eq_getElem?_getD, List.getElem?_append_left e, ← List.getElem!_eq_getElem?_getD]
        exact a6 l e
      · have el : l = ad.val.length := by rw [lenad] at hl; omega
        have ej : first.val + l = j.val := by rw [el, a4]; omega
        rw [had, el, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self, ← el, ej, hq']
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem jl]
  · rename_i ge
    simp only [spec_ok]
    have e : j.val = last.val := by scalar_tac
    refine ⟨by simp, by rw [a3, e], by rw [a4, e], a5, a6⟩

def padAt (m : ℕ) (st : ℕ → MoulinMajority.Stream) (k : ℕ) (p : ℕ) : ZMod m := ((st p).draw m k : ZMod m)

omit X in
theorem pads_vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

omit X in
theorem group_sum {m : ℕ} (place : ℕ) (Lst : List ℕ) (st : ℕ → MoulinMajority.Stream) (g : ℕ → MoulinMajority.Stream) (fi n count k : ℕ) (hk : k < count)
    (hg : ∀ l < n, g l = st Lst[fi + l]!) (starts : ℕ → ℕ) (hs : ∀ l < n, starts l = 0) (adds : ℕ → Bool)
    (ha : ∀ l < n, adds l = decide (place < Lst[fi + l]!)) :
    drawnAt m n count g starts adds k = ∑ j ∈ Ico fi (fi + n), padTerm place Lst (padAt m st k) (padAt m st k) j := by
  rw [Finset.sum_Ico_eq_sum_range, show fi + n - fi = n by omega, drawnAt]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  rw [hs l hl', if_pos ⟨Nat.zero_le _, by omega⟩, ha l hl', Nat.sub_zero, hg l hl']
  unfold padTerm padAt
  by_cases h : place < Lst[fi + l]! <;> simp only [h, decide_true, decide_false, if_true, if_false, one_mul, neg_one_mul,
    Bool.false_eq_true]

omit X in
theorem getElem!_map_val (l : List Usize) (i : ℕ) (h : i < l.length) : (l.map (·.val))[i]! = l[i]!.val := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]

theorem add_pads_outer_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
    (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (x : link.Link) (label : Str) (pad : link.Pad) (others : Slice Usize) (st : ℕ → MoulinMajority.Stream)
    (hst : ∀ q ∈ others.val, x.pad_stream label pad q ⦃ s => Opens s (st q.val) ⦄)
    (v0 : Slice F) (hc : v0.val.length ≤ 2 ^ 21)
    (hu : ∀ q ∈ others.val, (st q.val).Unspent' m 0 v0.val.length)
    (values : Slice F) (first : Usize) (hf : first.val ≤ others.val.length)
    (hlen : values.val.length = v0.val.length) (hg : ∀ v ∈ values.val, L.good v)
    (hv : ∀ k < v0.val.length, (values.val.map L.val).getD k 0 = (v0.val.map L.val).getD k 0 +
      ∑ j ∈ range first.val, padTerm x.place.val (others.val.map (·.val)) (padAt m st k) (padAt m st k) j) :
    link.Link.add_pads_loop0 I x values label pad others first ⦃ r => r.val.length = v0.val.length ∧
      (∀ v ∈ r.val, L.good v) ∧ ∀ k < v0.val.length, (r.val.map L.val).getD k 0 = (v0.val.map L.val).getD k 0 +
        ∑ j ∈ range others.val.length, padTerm x.place.val (others.val.map (·.val)) (padAt m st k) (padAt m st k) j ⦄ := by
  unfold link.Link.add_pads_loop0
  refine loop.spec_decr_nat (fun y => others.val.length - y.2.2.val) (fun y => y.1 = x ∧ y.2.2.val ≤ others.val.length ∧
    y.2.1.val.length = v0.val.length ∧ (∀ v ∈ y.2.1.val, L.good v) ∧
    ∀ k < v0.val.length, (y.2.1.val.map L.val).getD k 0 = (v0.val.map L.val).getD k 0 +
      ∑ j ∈ range y.2.2.val, padTerm x.place.val (others.val.map (·.val)) (padAt m st k) (padAt m st k) j) _ _ _ ?_
    ⟨rfl, hf, hlen, hg, hv⟩
  rintro ⟨y, vs, fi⟩ ⟨a0, a1, a2, a3, a4⟩
  subst a0
  unfold link.Link.add_pads_loop0.body
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  dsimp only at *
  split
  · rename_i lt
    step as ⟨i2, hi2⟩
    obtain ⟨last, hl1, hl2⟩ : ∃ last : Usize, (if i2 < 4#usize then ok (Slice.len others) else fi + 4#usize) = ok last ∧
        last.val = min others.val.length (fi.val + 4) := by
      split
      · exact ⟨_, rfl, by simp only [Slice.len_val]; scalar_tac⟩
      · obtain ⟨z, hz, hzv⟩ := spec_imp_exists (UScalar.add_spec (x := fi) (y := 4#usize) (by scalar_tac))
        exact ⟨z, hz, by scalar_tac⟩
    simp only [hl1, bind_tc_ok]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have ew : (alloc.vec.Vec.with_capacity hash.Stream i3).val = [] := by simp [alloc.vec.Vec.with_capacity]
    have eb : (alloc.vec.Vec.with_capacity Bool i4).val = [] := by simp [alloc.vec.Vec.with_capacity]
    step with add_pads_inner_spec y label pad others st hst fi last (by scalar_tac) (alloc.vec.Vec.with_capacity hash.Stream i3)
      (alloc.vec.Vec.with_capacity Bool i4) fi ⟨le_rfl, by scalar_tac⟩ (by simp [ew]) (by simp [eb]) (by simp [ew])
      (by simp [eb]) as ⟨y1, ss, ad, e1, h1, h2, h3, h4⟩
    subst e1
    step as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    have key : ∀ z ∈ s.val, z = 0#usize := by
      intro z hz
      rw [hs] at hz
      unfold List.slice at hz
      have h2 := List.mem_of_mem_drop (List.mem_of_mem_take hz)
      simpa [Array.repeat, Array.to_slice] using h2
    have hz : ∀ l < s.val.length, s.val[l]!.val = 0 := by
      intro l hl
      have hm : s.val[l]! ∈ s.val := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem _
      rw [key _ hm]; rfl
    have hlast : last.val - fi.val ≤ 4 := by rw [hl2]; omega
    have hmem : ∀ l < ss.val.length, others.val[fi.val + l]! ∈ others.val := by
      intro l hl
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h1] at hl; omega)]
      exact List.getElem_mem _
    step with draws_into_spec L hw ss vs.len vs s ad.deref (fun l => st (others.val[fi.val + l]!.val))
      (by rw [h1]; exact hlast) (by show vs.val.length ≤ _; rw [a2]; exact hc) h3
      (fun l hl => by show (st _).Unspent' m 0 vs.val.length; rw [a2]; exact hu _ (hmem l hl)) a3
      (by rw [h1]; scalar_tac) (by rw [h1, pads_vec_deref_val, h2])
      (fun l hl => by rw [hz l (by rw [h1] at hl; scalar_tac)]; show 0 + vs.val.length ≤ vs.val.length; omega)
      as ⟨vs', v1, v2, v3⟩
    have lt' : fi.val < others.val.length := by scalar_tac
    refine ⟨by rw [hl2]; omega, by rw [v1, a2], v2, fun k hk => ?_, by rw [hl2]; omega⟩
    have hk' : k < vs.len.val := by show k < vs.val.length; rw [a2]; exact hk
    rw [v3 k (by rw [a2]; exact hk), a4 k hk, add_assoc, group_sum (m := m) y1.place.val (others.val.map (·.val)) st
      (fun l => st (others.val[fi.val + l]!).val) fi.val ss.val.length vs.len.val k hk'
      (fun l hl => by rw [getElem!_map_val _ _ (by rw [h1] at hl; omega)]) (fun x => (s.val[x]!).val)
      (fun l hl => hz l (by scalar_tac)) (fun x => (ad.deref.val)[x]!)
      (fun l hl => by
        rw [pads_vec_deref_val, h4 l (by rw [h2, ← h1]; exact hl), getElem!_map_val _ _ (by rw [h1] at hl; omega)])]
    rw [h1, show fi.val + (last.val - fi.val) = last.val by omega, Finset.sum_range_add_sum_Ico _ (by omega)]
  · rename_i ge
    simp only [spec_ok]
    have e : fi.val = others.val.length := by scalar_tac
    refine ⟨a2, a3, fun k hk => by rw [a4 k hk, e]⟩
end Refine.MoulinMajorityFull
