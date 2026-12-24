import MoulinProg.LPolyC
/-! Contracts for weights, Fit, long openings and symbols. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
open MM.Share (sym groups)
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (hp : Md p) {R : Par} {i : Place} {r v inp ix hd a : Vec} {base o m lo c s1 s2 own len : Nat} {e : Place → List (Zp p)}
  (hh : Params R i hd) (hm : o + m ≤ R.places.length) (hl : R.places.length ≤ 256) (hb : base + 256 ≤ 1288) (hi : ix.size = 1288)
  (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (he : Rows i ((R.places.drop o).take m) e len v inp ix base c s1 s2 own)
include hp hh hm hl hb hi bi si he
theorem rows_spec {n : Nat} (ha : a.size = m * n) (hlo : lo % 2 = 0) (hn : lo + n ≤ len) (hn' : len < 2 ^ 30) :
    j_rows.Does O [base, o, m, lo, n, c, s1, s2, own, p] [a, v, inp, ix, hd] fun _ out =>
      IsV (out 0) (m * n) fun z => (e ((R.places.drop o).take m)[z / n]!).getD (lo + z % n) 0 := by
  have sh := hh.size
  have bh := hh.bnd
  have me := hh.par.2.1
  have ln : ((R.places.drop o).take m).length = m := by simp; omega
  have sm : m * n ≤ 256 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
  generalize hG : (R.places.drop o).take m = G at he ln ⊢
  obtain ⟨E, hE⟩ : ∃ E : Nat → Zp p, E = fun z => (e G[z / n]!).getD (lo + z % n) 0 := ⟨_, rfl⟩
  rw [← hE]
  vc_start
  vc_for Fill a a₀ (fun z => (E z).val) (n * k)
  · exact Fill.start
  · have l1 : n * k + n ≤ m * n := by have := Nat.mul_le_mul_left n (show k + 1 ≤ m from hi_k); rw [Nat.mul_comm m]; rw [Nat.mul_add] at this; omega
    have hk := he k (by omega)
    rw [← getElem!_pos G k (by omega)] at hk
    have pj : rd hd (16 + o + k) = G[k]!.val := by rw [Nat.add_assoc, hh.lp_place (by omega), ← hG, lp_pos_sub hi_k hm]
    have ev : ∀ t, t < n → E (n * k + t) = (e G[k]!).getD (lo + t) 0 := fun t ht => by rw [hE]; dsimp only; rw [(lp_row_div ht).1, (lp_row_div ht).2]
    vc_step 1
    by_cases cs : own = 1 ∧ G[k]! = i
    · rw [if_pos cs] at hk
      have := hk.2.1
      have c2 : j = rd hd 2 := by rw [hj, pj, me, cs.2]
      have := cs.1
      vc_split
      · vc
        refine inv.row (size_slice (by omega)) (by omega) fun t ht => ?_
        rw [rd_slice_lt ht, hk.2.2 _ (by omega), ev t ht, cs.2]
      · omega
    · rw [if_neg cs] at hk
      have ch := hk.2.chunk hlo (m := n) (by omega)
      rw [← pj, ← hj] at ch
      have c1 := ch.1
      vc_split
      · exact absurd ⟨hc.1, Fin.ext (by rw [← pj, ← hj, ← me]; exact hc.2)⟩ cs
      · vc_step 2
        rw [← h_j_bytes.1, ← h_j_bytes_0.1] at ch c1
        vc_call fun (b s : Vec) (h1 : b.size = n) (h2 : s.size = lenZ p n) (h3 : s.toList <+: encZ ((e G[k]!).drop lo)) =>
          unpack_spec O hp h1 h2 (by rw [List.length_drop]; omega) h3 (by omega)
        · vc
          refine inv.row h_j_unpack.size (by omega) fun t ht => ?_
          rw [h_j_unpack.get ht, ev t ht]; simp [List.getD_eq_getElem?_getD]
        all_goals first | exact ch.2 | (rw [size_slice (by omega)]; omega)
  · vc
    exact (inv.cast (Nat.mul_comm ..)).is (by omega)
theorem fits_spec {g : Nat} {y : Zp p} (hG : Distinct (ptZ p) ((R.places.drop o).take m)) (hlo : lo % 2 = 0) (hn : lo + r.size ≤ len)
    (hn' : len < 2 ^ 30) (hg : g < m) (hm' : m ≤ 128) :
    j_fits.Does O [base, o, m, lo, c, s1, s2, own, g, y.val, p] [r, v, inp, ix, hd] fun b out =>
      b = bit (FitAll (ptZ p) g ((R.places.drop o).take m) e lo (lo + r.size)) ∧ (out 0).size = r.size ∧ Bnd (out 0) p ∧
      (b = 1 → IsV (out 0) r.size fun t => interp (ptZ p) ((R.places.drop o).take m) (fun j => (e j).getD (lo + t) 0) y) := by
  have sh := hh.size
  have ln : ((R.places.drop o).take m).length = m := by simp; omega
  have rows := fun (a : Vec) (lo n : Nat) (h1 : a.size = m * n) (h2 : lo % 2 = 0) (h3 : lo + n ≤ len) =>
    rows_spec O hp hh hm hl hb hi bi si he h1 h2 h3 hn'
  have pts := fun (x : Vec) (h : x.size = m) => points_spec O hp (x := x) (o := o) hh (by omega) hl
  have := hp.lp_rng
  obtain ⟨I, hI⟩ : ∃ I : List Place → Nat → Zp p, I = fun G t => interp (ptZ p) G (fun j => (e j).getD (lo + t) 0) y := ⟨_, rfl⟩
  generalize hG' : (R.places.drop o).take m = G at *
  have lt : (G.take (g + 1)).length = g + 1 := by simp; omega
  vc_start
  vc_step 1
  vc_call pts
  have X : IsPts x' (ptZ p) G := by rw [size_zeros, hG'] at h_j_points; exact h_j_points
  have X1 := X.lp_take (m := g + 1) (by omega)
  vc_call fun (w : Vec) (a : w.size = (G.take (g + 1)).length) => lag_spec O (y := y) hp X1 (hG.take _) a (by omega)
  have Wv := h_j_lag
  rw [lt] at Wv
  vc_for ok = bit (∀ t, t < r₀.size → t < 64 * b → Cons (ptZ p) g G fun j => (e j).getD (lo + t) 0) ∧
    ∀ t, t < r₀.size → t < 64 * b → rd r t = (I (G.take (g + 1)) t).val
  · exact ⟨by rw [bit_pos fun t _ h => by omega], fun t _ h => by omega⟩
  · vc_step 1
    have n1 : 0 < n ∧ n ≤ 64 ∧ 64 * b + n ≤ r_0.size ∧ (n = 64 ∨ 64 * b + n = r_0.size) := by split at hn <;> omega
    have sm : m * n ≤ 128 * 64 := Nat.mul_le_mul hm' n1.2.1
    have s2' : n * (g + 1) ≤ m * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
    have := bit_le (p := ∀ t, t < r_0.size → t < 64 * b → Cons (ptZ p) g G fun j => (e j).getD (lo + t) 0)
    have i1 := inv.1
    vc_call rows
    have A := h_j_rows
    vc_call fit_spec O (n := n) (e := fun j t => (e j).getD (lo + 64 * b + t) 0) hp X hG (ln ▸ A) (by omega) (by omega) (by omega) (by omega)
    have := h_j_fit ▸ bit_le
    vc_step 1
    vc_call fun (r : Vec) (h : r.size = n) => comb_spec O hp Wv A h s2' (by omega) (by omega)
    vc
    refine ⟨?_, fun t h1 h2 => ?_⟩
    · rw [hok, i1, h_j_fit]; unfold bit
      split <;> split <;> split <;> first | rfl | skip
      all_goals exfalso; rename_i c1 c2 c3
      · exact c3 fun t a b' => if q : t < 64 * b then c1 t a q else by have := c2 (t - 64 * b) (by omega); rwa [show lo + 64 * b + (t - 64 * b) = lo + t by omega] at this
      · exact c2 fun t a => by rw [Nat.add_assoc]; exact c3 _ (by omega) (by omega)
      · exact c1 fun t a b' => c3 t a (by omega)
      · exact c1 fun t a b' => c3 t a (by omega)
    · have sz := h_j_comb.size
      by_cases q : t < 64 * b
      · rw [rd_splice_out (by omega), inv.2 t h1 q]
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_j_comb.get (by omega), hI]; dsimp only
        rw [← lsum_lag, lt]
        exact congrArg _ (lsum_congr fun u hu => by
          rw [(lp_row_div (by omega)).1, (lp_row_div (by omega)).2, lp_pos_take (G := G) (List.mem_range.1 hu) (by omega),
            show lo + 64 * b + (t - 64 * b) = lo + t by omega])
  · vc
    have e1 : (∀ t, t < r_0.size → t < 64 * ((r_0.size + 63) / 2 ^ 6) → Cons (ptZ p) g G fun j => (e j).getD (lo + t) 0) ↔
        FitAll (ptZ p) g G e lo (lo + r_0.size) :=
      ⟨fun h n a b => by have := h (n - lo) (by omega) (by omega); rwa [show lo + (n - lo) = n by omega] at this, fun h t a _ => h _ (by omega) (by omega)⟩
    refine ⟨by rw [inv.1]; simp only [e1], sz_r, Bnd.of_lt (by omega) fun t ht => by rw [inv.2 t (by omega) (by omega)]; exact val_lt _, fun h => ⟨sz_r, fun t ht => ?_⟩⟩
    rw [inv.1, bit_eq_one] at h
    rw [inv.2 t ht (by omega), hI]; dsimp only
    rw [lp_cons_take hG (by omega) (h t ht (by omega))]
end
theorem long_spec (hp : Md p) {R : Par} {i : Place} {r v inp ix hd : Vec} {o m g : Nat} {e : Place → List (Zp p)} (hh : Params R i hd)
    (hm : o + m ≤ R.places.length) (hl : R.places.length ≤ 256) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    (he : Rows i ((R.places.drop o).take m) e (groups g r.size) v inp ix 8 0 0 0 0) (hG : Distinct (ptZ p) ((R.places.drop o).take m))
    (hg : g < m) (hg' : g < 64) (hr : r.size < 2 ^ 30) : j_long.Does O [o, g, p] [r, inp, ix, hd] fun _ out => (out 0).size = r.size ∧ Bnd (out 0) p ∧
      (FitAll (ptZ p) g ((R.places.drop o).take m) e 0 (groups g r.size) →
        IsV (out 0) r.size ((readLong (ptZ p) g ((R.places.drop o).take m) e r.size).getD · 0)) := by
  have sh := hh.size
  have ln : ((R.places.drop o).take m).length = m := by simp; omega
  have tk : ((R.places.drop o).take m).take (g + 1) = (R.places.drop o).take (g + 1) := by rw [List.take_take]; congr 1; omega
  have gr : groups g r.size ≤ r.size ∧ r.size ≤ (g + 1) * groups g r.size := by
    have a := Nat.div_add_mod (r.size + g) (g + 1)
    have b := Nat.mod_lt (r.size + g) (show 0 < g + 1 by omega)
    refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_), by unfold groups; omega⟩
    rw [Nat.succ_mul, Nat.mul_add]; omega
  have rows := fun (a x : Vec) (lo n : Nat) (h1 : a.size = (g + 1) * n) (h2 : lo % 2 = 0) (h3 : lo + n ≤ groups g r.size) =>
    rows_spec O (v := x) (c := 0) (s1 := 0) (s2 := 0) (own := 0) (e := e) hp hh (m := g + 1) (o := o) (by omega) hl (base := 8) (by omega) hi bi si
      (fun k hk => by
        have := he k (by rw [← tk] at hk; simp at hk ⊢; omega)
        simp only [List.getElem_take, Nat.zero_ne_one, false_and, if_false] at this ⊢
        exact this) h1 h2 h3 (by omega)
  have pts := fun (x : Vec) (h : x.size = g + 1) => points_spec O hp (x := x) (o := o) hh (by omega) hl
  have := hp.lp_rng
  rw [← tk] at rows
  generalize hG' : (R.places.drop o).take m = G at *
  have lt : (G.take (g + 1)).length = g + 1 := by simp; omega
  have sq : (g + 1) * (g + 1) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have hgm : g < G.length := by omega
  clear hm ln hg hG'
  vc_start
  vc_step 1
  have hm' : m = groups g r.size := by assumption
  vc_call pts
  have X : IsPts x' (ptZ p) (G.take (g + 1)) := by rw [size_zeros, ← tk] at h_j_points; exact h_j_points
  vc_call fun (c : Vec) (a : c.size = (g + 1) * (g + 1)) => coefs_spec O (c := c) hp X (hG.take _) (by rw [lt]; exact a) (by omega) (by omega)
  obtain ⟨U, C, hU⟩ := h_j_coefs
  rw [lt] at C hU
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → Zp p, Z = fun z => lsum (List.range (g + 1)) fun k =>
    U ((g + 1) * (z % (g + 1)) + k) * (e (G.take (g + 1))[k]!).getD (z / (g + 1)) 0 := ⟨_, rfl⟩
  vc_for Bnd a p ∧ ∀ z, z < r₀.size → z < (g + 1) * (64 * b) → rd r z = (Z z).val
  · exact ⟨Bnd.zeros (by omega), fun z _ h => by omega⟩
  · vc_step 1
    have n1 : 0 < n ∧ n ≤ 64 ∧ 64 * b + n ≤ m ∧ (n = 64 ∨ 64 * b + n = m) := by split at hn <;> omega
    have sm : (g + 1) * n ≤ 64 * 64 := Nat.mul_le_mul (by omega) n1.2.1
    vc_call rows
    have bA : Bnd (splice a 0 a') p := inv.1.splice h_j_rows.bnd
    have A := IsV.of_bnd (n := 4096) (by rw [size_splice]; omega) bA
    vc_for ∀ z, z < r₀.size → z < (g + 1) * (64 * b + t) → rd r z = (Z z).val
    · exact fun z h => inv.2 z (by omega)
    · have s3 : (g + 1) * (64 * b + t) ≤ 64 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
      vc_for ∀ z, z < r₀.size → z < (g + 1) * (64 * b + t) + u → rd r z = (Z z).val
      · exact fun z h => inv z (by omega)
      · have s4 : (g + 1) * u + (g + 1) ≤ (g + 1) * (g + 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi_u
        have s5 := lp_row_lt (k := g) (m := g + 1) hi_t (by omega)
        vc_step 1
        vc_split
        · vc_call dot1_spec O (o := t) (s := n) (u := fun k => U ((g + 1) * u + k)) hp (C.slice s4) A (by omega) (.inr (by rw [Nat.add_sub_cancel]; omega)) (by omega)
          vc
          intro y h1 h2
          rw [rd_wr]; split
          · rename_i q
            rw [h_j_dot1, q.1, hZ, hz]; dsimp only
            rw [(lp_row_div hi_u).1, (lp_row_div hi_u).2]
            refine congrArg _ (lsum_congr fun k hk => ?_)
            have l := lp_row_lt hi_t (List.mem_range.1 hk)
            have sz := h_j_rows.size
            rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, Nat.add_comm t, h_j_rows.lp_at l, (lp_row_div hi_t).1, (lp_row_div hi_t).2]
          · exact inv y (by omega) (by omega)
        · vc
          exact fun y h1 h2 => inv y (by omega) (by omega)
      · vc
        intro z h1 h2
        exact inv z (by omega) (by rw [← Nat.add_assoc, Nat.mul_add _ _ 1] at h2; omega)
    · vc
      refine ⟨bA, fun z h1 h2 => inv z (by omega) ?_⟩
      rcases n1.2.2.2 with q | q
      · rw [q]; rwa [Nat.mul_add 64] at h2
      · rw [q, hm']; omega
  · vc
    have all : ∀ z, z < r_0.size → rd r z = (Z z).val := fun z h => inv.2 z h (Nat.lt_of_lt_of_le h (Nat.le_trans gr.2 (Nat.mul_le_mul_left _ (by omega))))
    refine ⟨sz_r, Bnd.of_lt (by omega) fun t ht => by rw [all t (by omega)]; exact val_lt _, fun h => ⟨sz_r, fun z hz => ?_⟩⟩
    have lz : z / (g + 1) < groups g r_0.size := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega)
    rw [all z hz, hZ]; dsimp only
    rw [lp_coefs_eq hG hgm (h _ (Nat.zero_le _) lz) hU _ (Nat.mod_lt _ (by omega)), readLong, tab]
    simp [List.getD_eq_getElem?_getD, hz]
end Threshold.JPf
