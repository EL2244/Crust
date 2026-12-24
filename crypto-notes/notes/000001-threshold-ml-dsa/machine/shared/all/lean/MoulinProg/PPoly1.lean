import MoulinProg.PWordsB
/-! The packed deal: positions and weights of a dealing. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {p : Nat} [FermatPrime p] (hp : Md p) {R : Par} {i : Place} {hd : Vec} (hh : Params R i hd) (hn : R.places.Nodup)
  (hl : R.places.length ≤ 128) (h128 : ∀ j ∈ R.places, j.val < 128)
def corL (n dg t me : Nat) : List Nat := (List.range n).filter (· ∈ Index.corrected n (n - dg - 1) t me)
noncomputable def rowPt (R : Par) (i : Place) (U : List Nat) (r : Nat) : Zp p :=
  if r < U.length then ptZ p R.places[U[r]!]! else if r = U.length then ptZ p i else nat (Index.sl (r - U.length - 1))
include hp hh hn hl h128
theorem prows_spec {n dg t ne : Nat} (w u x : Vec) (h1 : n ≤ R.places.length) (h2 : dg + 2 ≤ n) (h3 : dg ≤ 63) (h6 : n - dg + ne ≤ 128) (h7 : ne ≤ 63)
    (ht : t < n) (sw : w.size = 8192) (su : u.size = 128) (zx : x.size = 128) :
    j_prows.Does O [n, dg, t, ne, p] [w, u, x, hd] fun r out => r = (corL n dg t (R.places.idxOf i)).length ∧ r + dg + 1 ≤ n ∧
      Lists (out 1) (corL n dg t (R.places.idxOf i)) id ∧ Lists (out 2) (Index.fixing n (n - dg - 1) t (R.places.idxOf i)) id ∧
      Wts (out 0) 64 (ptZ p) ((Index.fixing n (n - dg - 1) t (R.places.idxOf i)).map (R.places[·]!))
        (rowPt R i (corL n dg t (R.places.idxOf i))) (r + 1 + ne) := by
  have sh := hh.size
  have bh := hh.bnd
  have p10 := hh.par.2.2.2.2.2.2.2.2
  have p2 := hh.par.2.1
  have pp := md_pos hp
  have pa : ∀ k, k < n → rd hd (16 + k) % 128 + 1 = (ptZ p R.places[k]!).val := fun k hk => by rw [place_at hh (by omega), pt_val hp]
  have fl := Index.fixing_length t (R.places.idxOf i) h2
  have dG : Distinct (ptZ p) ((Index.fixing n (n - dg - 1) t (R.places.idxOf i)).map (R.places[·]!)) := by
    refine (distinct_pt hp hn (.inl h128)).subset (nodup_map_of_injOn _ (Index.fixing_nodup ..) fun a ha b hb e => ?_) fun z hz => ?_
    · have ha := List.mem_range.1 (List.mem_filter.1 ha).1
      have hb := List.mem_range.1 (List.mem_filter.1 hb).1
      have m : R.places[b]! ∈ R.places := by rw [getElem!_pos R.places b (by omega)]; exact List.getElem_mem _
      exact ((pos_eq hn m (by omega)).1 e).trans ((pos_eq hn m (by omega)).1 rfl).symm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      have ha := List.mem_range.1 (List.mem_filter.1 ha).1
      rw [getElem!_pos R.places a (by omega)]; exact List.getElem_mem _
  unfold corL at *
  unfold Index.fixing at *
  rw [← p10] at fl dG ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = Index.corrected n (n - dg - 1) t (rd hd 10) := ⟨_, rfl⟩
  rw [← hC] at fl dG ⊢
  vc_start
  vc
  vc_for nu = ((List.range j).filter (· ∈ C)).length ∧ nf = ((List.range j).filter fun a => a ∉ C ∧ a ≠ rd hd 10).length ∧ nu + nf ≤ j ∧
    Lists u ((List.range j).filter (· ∈ C)) id ∧ Lists x ((List.range j).filter fun a => a ∉ C ∧ a ≠ rd hd 10) id ∧
    Lists y ((List.range j).filter fun a => a ∉ C ∧ a ≠ rd hd 10) fun a => (ptZ p R.places[a]!).val
  · exact ⟨rfl, rfl, by omega, nofun, nofun, nofun⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    vc_step
    rw [← hC] at h_j_pcor
    vc
    · have m : j ∈ C := bit_eq_one.1 (by omega)
      simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, m, decide_true, not_true, false_and, decide_false,
        if_true, List.append_nil, List.length_append, List.length_singleton, Bool.false_eq_true, if_false]
      exact ⟨by omega, i2, by omega, i4.push i1 (by omega) rfl, i5, i6⟩
    · have m : j ∉ C := fun m => by have := bit_pos m; omega
      have m' : j ≠ rd hd 10 := by assumption
      simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, m, eq_true m', decide_true, not_false_eq_true, true_and, decide_false,
        if_true, List.append_nil, List.length_append, List.length_singleton, Bool.false_eq_true, if_false]
      exact ⟨i1, by omega, by omega, i4, i5.push i2 (by omega) rfl, i6.push i2 (by omega) (pa j hi_j)⟩
    · have m : j ∉ C := fun m => by have := bit_pos m; omega
      have m' : j = rd hd 10 := by omega
      simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, m, decide_true, not_false_eq_true, true_and, decide_false,
        if_true, List.append_nil, Bool.false_eq_true, if_false, show ¬ j ≠ rd hd 10 by omega]
      exact ⟨i1, i2, by omega, i4, i5, i6⟩
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
  have uU : ∀ r, r < nu → rd u r < n ∧ rd u r = ((List.range n).filter (· ∈ C))[r]! := fun r hr =>
    ⟨by rw [i4 r (by omega)]; exact List.mem_range.1 (List.mem_filter.1 (at_mem (by omega))).1, i4 r (by omega)⟩
  generalize (List.range n).filter (· ∈ C) = U at *
  generalize ((List.range n).filter fun a => a ∉ C ∧ a ≠ rd hd 10) = X at *
  have lG : (X.map (R.places[·]!)).length = dg + 1 := by rw [List.length_map, fl]
  have hx : IsPts (slice y 0 (dg + 1)) (ptZ p) (X.map (R.places[·]!)) := ⟨by rw [lG]; exact size_slice (by omega), fun k hk => by
    rw [lG] at hk
    rw [rd_slice_lt hk, Nat.zero_add, i6 k (by omega)]
    exact congrArg (fun z => (ptZ p z).val) (map_at (R.places[·]!) (by omega)).symm⟩
  generalize X.map (R.places[·]!) = G at *
  vc_call (fun d t hd ht => dens_spec O hp (d := d) (t := t) hx dG hd ht (by omega))
  · have hD := h_j_dens.1
    have sD : slice (splice (Lang.zeros 64) 0 d') 0 (dg + 1) = d' := slice_splice_same sz_d' (by simp; omega)
    vc_for Wts w 64 (ptZ p) G (rowPt R i U) r
    · exact nofun
    · have := (uU r hi_r).1
      vc_call (numsN O hp dG (by omega) (rowPt R i U r))
      · vc
        exact inv.push (by omega) (by omega) h_j_nums
      all_goals first
        | omega
        | exact hx
        | exact hD
        | (rw [sD]; exact hD)
        | (rw [size_slice (by omega)]; omega)
        | (rw [pa _ this, (uU r hi_r).2, rowPt, if_pos (by omega)])
    · vc_call (numsN O hp dG (by omega) (rowPt R i U nu))
      · have W1 := inv.push (by omega) (by omega) h_j_nums
        vc_for Wts w 64 (ptZ p) G (rowPt R i U) (nu + 1 + h)
        · exact W1
        · vc_call (numsN O hp dG (by omega) (rowPt R i U (nu + 1 + h)))
          · vc
            exact inv.push (by omega) (by omega) h_j_nums
          all_goals first
            | omega
            | exact hx
            | exact hD
            | (rw [sD]; exact hD)
            | (rw [size_slice (by omega)]; omega)
            | (rw [rowPt, if_neg (show ¬ nu + 1 + h < U.length by omega), if_neg (show ¬ nu + 1 + h = U.length by omega), show nu + 1 + h - U.length - 1 = h by omega,
                val_nat (by unfold Index.sl; split <;> omega)]; rfl)
        · vc
          exact ⟨i1, by omega, i4, i5, inv⟩
      all_goals first
        | omega
        | exact hx
        | exact hD
        | (rw [sD]; exact hD)
        | (rw [size_slice (by omega)]; omega)
        | (rw [rowPt, if_neg (by omega), if_pos (by omega), p2, pt_val hp])
  all_goals first | omega | (rw [size_slice (by simp; omega)]; omega)
end Threshold.JPf.Pk
