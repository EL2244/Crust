import MoulinProg.PPoly1
/-! The packed deal: the polynomials of the dealer. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {p : Nat} [FermatPrime p] (hp : Md p) {R : Par} {i : Place} {hd sx : Vec} (hh : Params R i hd) (hn : R.places.Nodup)
  (hl : R.places.length ≤ 128) (h128 : ∀ j ∈ R.places, j.val < 128) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40)
include hp hh hn hl h128 bs ss
theorem ppoly_spec {v ow tg n dg nd ne lim : Nat} {st : Place → Place → Nat → Zp p} (h1 : n ≤ R.places.length) (h2 : dg + 2 ≤ n) (h3 : dg ≤ 63)
    (h4 : nd ≤ 2 ^ 20) (h5 : lim ≤ nd) (h6 : n - dg + ne ≤ 128) (h7 : ne ≤ 63)
    (hv : Wd 8 sx v (nd * n) fun x => if R.places[x % n]! = i then 0 else st i R.places[x % n]! (x / n))
    (h8 : ow + 8 * nd ≤ tg) (h9 : tg + 8 * (ne * lim) ≤ v) :
    j_ppoly.Does O [v, ow, tg, n, dg, nd, ne, lim, p] [sx, hd] fun _ out =>
      But (fun x => Ico v (v + 8 * (nd * n)) x ∨ Ico ow (ow + 8 * nd) x ∨ Ico tg (tg + 8 * (ne * lim)) x) sx (out 0) ∧
      (∃ g, Wd 8 (out 0) v (nd * n) g ∧ ∀ d k, d < nd → k < n → R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i →
        g (n * d + k) = dcorr (R.places.take n) dg st i d R.places[k]!) ∧
      Wd 8 (out 0) ow nd (fun d => dpoly (R.places.take n) dg st i d (ptZ p i)) ∧
      Wd 8 (out 0) tg (ne * lim) fun x => dpoly (R.places.take n) dg st i (x / ne) (nat (Index.sl (x % ne))) := by
  have len : (R.places.take n).length = n := by rw [List.length_take]; omega
  have nG : (R.places.take n).Nodup := hn.sublist (List.take_sublist ..)
  have sp := side_pos (l := R.places) (i := i) n
  have mc : ∀ k d, k < n → (R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i ↔
      k ∈ Index.corrected n (n - dg - 1) (d % n) (R.places.idxOf i)) := fun k d hk => by
    have := mem_corr (dg := dg) (d := d) (k := k) (i := i) nG (by omega) sp
    rwa [len, take_at hk h1] at this
  have dp : ∀ d y, lsum (List.range (dg + 1)) (fun k => lag (ptZ p) ((Index.fixing n (n - dg - 1) (d % n) (R.places.idxOf i)).map (R.places[·]!))
      ((Index.fixing n (n - dg - 1) (d % n) (R.places.idxOf i)).map (R.places[·]!))[k]! y *
      st i ((Index.fixing n (n - dg - 1) (d % n) (R.places.idxOf i)).map (R.places[·]!))[k]! d) = dpoly (R.places.take n) dg st i d y := fun d y => by
    have e := fix_eq (dg := dg) (d := d) nG sp
    rw [len] at e
    replace e := e.trans (List.map_congr_left (g := (R.places[·]!)) fun a ha => take_at (List.mem_range.1 (List.mem_filter.1 ha).1) h1)
    rw [dpoly, dealPoly, e, ← lsum_lag, List.length_map, Index.fixing_length _ _ h2]
  have pe : ∀ k, k < n → k ≠ R.places.idxOf i → R.places[k]! ≠ i := fun k hk c e => c ((pos_eq hn hh.me (by omega)).1 e)
  have pr := fun t w u x => prows_spec O hp hh hn hl h128 (t := t) w u x h1 h2 h3 h6 h7
  have pp := md_pos hp
  have sv := hv.1
  have sh := hh.size
  obtain ⟨D, hD⟩ : ∃ D : Nat → Nat → Nat → Prop, D = fun t s d => d % n < t ∨ d % n = t ∧ d / n < s := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Nat → Nat → Nat → Zp p, V = fun t s x => if D t s (x / n) ∧ x % n ∈ Index.corrected n (n - dg - 1) (x / n % n) (R.places.idxOf i)
    then dcorr (R.places.take n) dg st i (x / n) R.places[x % n]! else if R.places[x % n]! = i then 0 else st i R.places[x % n]! (x / n) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Nat → Prop, q = fun x => Ico v (v + 8 * (nd * n)) x ∨ Ico ow (ow + 8 * nd) x ∨ Ico tg (tg + 8 * (ne * lim)) x := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat → Nat, A = fun d => (dpoly (R.places.take n) dg st i d (ptZ p i)).val := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat → Nat, B = fun x => (dpoly (R.places.take n) dg st i (x / ne) (nat (Index.sl (x % ne)))).val := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Vec → Nat → Nat → Prop, I = fun a t s => But q sx a ∧ Wd 8 a v (nd * n) (V t s) ∧ Cells a ow A (fun d => d < nd ∧ D t s d) ∧
    Cells a tg B fun x => x < ne * lim ∧ D t s (x / ne) := ⟨_, rfl⟩
  have up : ∀ {a t s t' s'}, I a t s → (∀ d, d < nd → (D t' s' d ↔ D t s d)) → I a t' s' := by
    subst hI
    refine fun h e => ⟨h.1, h.2.1.congr fun x hx => ?_, h.2.2.1.mono fun d hd => ⟨hd.1, (e d hd.1).1 hd.2⟩, h.2.2.2.mono fun x hx =>
      ⟨hx.1, (e _ (Nat.lt_of_lt_of_le (Index.div_lt_of_lt_mul' hx.1) h5)).1 hx.2⟩⟩
    simp only [hV, e _ (Index.div_lt_of_lt_mul' (Nat.mul_comm nd n ▸ hx))]
  rw [← hq]
  generalize R.places.idxOf i = me at *
  vc_start
  vc_for I sx t 0 ∧ Bnd row p ∧ Bnd y p
  · subst hI
    refine ⟨⟨but_refl bs, hv.congr fun x _ => ?_, fun d h => ?_, fun d h => ?_⟩, Bnd.zeros (by omega), Bnd.zeros (by omega)⟩
    · simp [hV, hD]
    · simp [hD] at h
    · simp [hD] at h
  · vc_call (pr t)
    · obtain ⟨e1, e2, e3, e4, e5⟩ := h_j_prows
      have fl := Index.fixing_length t me h2
      unfold Wts at e5
      rw [List.length_map, fl] at e5
      have nU : (corL n dg t me).Nodup := List.nodup_range.filter _
      have mU : ∀ j, j ∈ corL n dg t me ↔ j < n ∧ j ∈ Index.corrected n (n - dg - 1) t me := fun j => by simp [corL]
      have mX : ∀ k, k < dg + 1 → rd x k < n ∧ rd x k ≠ me ∧ R.places[rd x k]! = ((Index.fixing n (n - dg - 1) t me).map (R.places[·]!))[k]! := fun k hk => by
        have m := List.mem_filter.1 (at_mem (l := Index.fixing n (n - dg - 1) t me) (k := k) (by omega))
        rw [e4 k (by omega), map_at _ (by omega)]
        exact ⟨List.mem_range.1 m.1, (of_decide_eq_true m.2).2, rfl⟩
      vc_for I sx t s ∧ Bnd row p ∧ Bnd y p
      · exact inv
      · have b1 : n * s + t < nd := by
          have := (Nat.le_div_iff_mul_le (show 0 < n by omega)).1 (show s + 1 ≤ _ from hi_s)
          rw [Nat.succ_mul, Nat.mul_comm] at this; omega
        have d1 := Index.divmod_div (D := n) s hi_t
        have d2 := Index.divmod_mod (D := n) s hi_t
        subst hI
        obtain ⟨⟨i1, i2, i3, i4⟩, i5, i6⟩ := inv
        have bb := i1.bnd
        vc_step
        rw [← hd] at b1 d1 d2
        have rl := row_le (n := n) b1
        have dd := dp d
        rw [d2] at dd
        vc_call (fun a z ha e => ldN O hp (V t s) n v (nd * n) (n * d) sx a z ha i2 bb rl e (by omega))
        · have r0 : ∀ j, j < n → rd (splice row 0 row') j = (if R.places[j]! = i then 0 else st i R.places[j]! d).val := fun j hj => by
            rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, h_j_ld.get hj]
            simp only [hV, hD, Index.divmod_div _ hj, Index.divmod_mod _ hj]
            rw [if_neg (by omega)]
          have br := i5.splice (o := 0) h_j_ld.bnd
          vc_for Bnd y p ∧ ∀ k', k' < k → rd y k' = (st i ((Index.fixing n (n - dg - 1) t me).map (R.places[·]!))[k']! d).val
          · exact ⟨i6, nofun⟩
          · obtain ⟨m1, m2, m3⟩ := mX k hi_k
            have e := r0 _ m1
            rw [if_neg (pe _ m1 m2), m3] at e
            vc
            refine ⟨inv.1.wr (by first | exact br _ | exact h_j_ld.bnd _), fun k' hk => ?_⟩
            by_cases c : k' = k
            · subst c; rw [rd_wr_same (by omega), ← e]
              first | done | rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero]
            · rw [rd_wr_ne c]; exact inv.2 k' (by omega)
          obtain ⟨y1, y2⟩ := inv
          have dt := fun r (hr : r < nu + 1 + ne) => dotN O hp (dg + 1) _ _ _ y (e5 r hr) y1 (by omega) (by omega) y2 (by omega)
          simp only [dd] at dt
          vc_for Bnd row p ∧ ∀ j, j < n → rd row j = (if j ∈ corL n dg t me ∧ (corL n dg t me).idxOf j < r then
            dcorr (R.places.take n) dg st i d R.places[j]! else if R.places[j]! = i then 0 else st i R.places[j]! d).val
          · exact ⟨br, fun j hj => by rw [if_neg (by omega)]; exact r0 j hj⟩
          · have u1 : rd u r = (corL n dg t me)[r]'(by omega) := by rw [e3 r (by omega), getElem!_pos _ r (by omega)]; rfl
            have u2 : rd u r ∈ corL n dg t me := u1 ▸ List.getElem_mem _
            have u3 : (corL n dg t me).idxOf (rd u r) = r := u1 ▸ nU.idxOf_getElem r _
            have u4 := ((mU _).1 u2).1
            have u5 := ((Index.mem_corrected t me _ (by omega)).1 ((mU _).1 u2).2).2.2.1
            have u6 := inv.2 _ u4
            rw [if_neg (by omega), if_neg (pe _ u4 u5)] at u6
            vc_call (dt r (by omega))
            rw [rowPt, if_pos (by omega), ← show rd u r = (corL n dg t me)[r]! from e3 r (by omega)] at h_j_dot1
            vc_call (fun a b ha hb => j_sub.spec O a b hp ha hb)
            · vc
              refine ⟨inv.1.wr h_j_sub.1, fun j hj => ?_⟩
              by_cases c : j = rd u r
              · rw [c, rd_wr_same (by omega), if_pos ⟨u2, by omega⟩, dcorr_eq, ← val_nat h_j_sub.1, h_j_sub.2, h_j_dot1, u6, nat_val, nat_val]
              · rw [rd_wr_ne c, inv.2 j hj]
                congr 2
                refine propext (and_congr_right fun m => ⟨by omega, fun h => Nat.lt_of_le_of_ne (by omega) fun e => c ?_⟩)
                rw [u1]; subst e; exact (List.getElem_idxOf _).symm
            all_goals first | exact inv.1 _ | (rw [h_j_dot1]; exact val_lt _)
          have rw1 : IsV (slice row 0 n) n fun j => V t (s + 1) (n * d + j) := ⟨size_slice (by omega), fun j hj => by
            rw [rd_slice_lt hj, Nat.zero_add, inv.2 j hj]
            simp only [hV, hD, Index.divmod_div _ hj, Index.divmod_mod _ hj, d1, d2]
            congr 2
            refine propext ⟨fun h => ⟨by simp, ((mU j).1 h.1).2⟩, fun h => ?_⟩
            have := (mU j).2 ⟨hj, h.2⟩
            exact ⟨this, e1 ▸ List.idxOf_lt_length_of_mem this⟩⟩
          have b5 := inv.1
          vc_call (fun s hs => st_spec O hp (s := s) rw1 hs (by omega))
          · have k1 := but_splice (o := v + 8 * (n * d)) bb h_j_st.2.1 (by omega)
            rw [sz_sx'] at k1
            have k2 : Wd 8 (splice sx (v + 8 * (n * d)) sx') v (nd * n) (V t (s + 1)) :=
              (wd_row i2 rl sz_sx' h_j_st.2.2).congr fun x hx => by
                split
                · congr 1; omega
                · next c =>
                  have a1 := Nat.div_add_mod x n
                  have := Nat.mod_lt x (show 0 < n by omega)
                  have a2 : x / n ≠ d := fun e => c (by rw [e] at a1; omega)
                  have a3 := Nat.div_add_mod (x / n) n
                  have : ¬ (x / n % n = t ∧ x / n / n = s) := fun e => by rw [e.1, e.2] at a3; exact a2 (a3.symm.trans hd.symm)
                  simp only [hV, hD]
                  congr 2; exact propext (by omega)
            have k0 : But q sx_0 (splice sx (v + 8 * (n * d)) sx') := but_trans i1 k1 fun x hx => hx.elim id fun c => by
              rw [hq]; left; unfold Ico at *; omega
            have k3 := i3.but k1 fun x k a b => by have := a.1; unfold Ico; omega
            have k4 := i4.but k1 fun x k a b => by have := a.1; unfold Ico; omega
            generalize splice sx (v + 8 * (n * d)) sx' = s1 at *
            have z1 := k0.size
            have bb := k0.bnd
            have nx : ∀ d', D t (s + 1) d' → D t s d' ∨ d' = d := fun d' h => by
              have := Nat.div_add_mod d' n
              by_cases c : d' % n = t ∧ d' / n = s
              · right; rw [c.1, c.2] at this; omega
              · left; simp only [hD] at *; omega
            vc_call (dt nu (by omega))
            rw [rowPt, if_neg (by omega), if_pos (by omega)] at h_j_dot1
            have := md_lt hp (dpoly (R.places.take n) dg st i d (ptZ p i))
            vc_step
            have k5 := but_splice (o := ow + 8 * d) bb h_j_st8.2.1 (by omega)
            rw [sz_sx'] at k5
            have l0 := but_st8 k0 sz_sx' h_j_st8.2.1 (y := ow + 8 * d) (by omega) fun x a b => by rw [hq]; right; left; unfold Ico; omega
            have l2 := wd_but k2 k5 fun x a b => by unfold Ico; omega
            have l3 : Cells _ ow A fun d' => d' < nd ∧ D t (s + 1) d' := k3.put sz_sx' (by omega) (by rw [h_j_st8.2.2, h_j_dot1, hA])
              fun x hx => (nx x hx.2).imp (⟨hx.1, ·⟩) id
            have l4 := k4.but k5 fun x k a b => by unfold Ico; omega
            generalize splice s1 (ow + 8 * d) sx' = s2 at *
            have z2 := l0.size
            vc_split
            · have cl := row_le (n := ne) hc
              rw [Nat.mul_comm lim ne] at cl
              vc_for But q sx_0 sx ∧ Wd 8 sx v (nd * n) (V t (s + 1)) ∧ Cells sx ow A (fun d' => d' < nd ∧ D t (s + 1) d') ∧
                Cells sx tg B fun x => x < ne * lim ∧ (D t s (x / ne) ∨ x / ne = d ∧ x % ne < h)
              · exact ⟨l0, l2, l3, l4.mono fun x hx => ⟨hx.1, hx.2.resolve_right (by omega)⟩⟩
              · obtain ⟨j0, j2, j3, j4⟩ := inv
                have bb := j0.bnd
                vc_call (dt (nu + 1 + h) (by omega))
                rw [rowPt, if_neg (by omega), if_neg (by omega), show nu + 1 + h - (corL n dg t me).length - 1 = h by omega] at h_j_dot1
                have := md_lt hp (dpoly (R.places.take n) dg st i d (nat (Index.sl h)))
                vc
                have k5 := but_splice (o := tg + 8 * (ne * d + h)) bb h_j_st8.2.1 (by omega)
                rw [sz_sx'] at k5
                refine ⟨but_st8 j0 sz_sx' h_j_st8.2.1 (by omega) fun x a b => by rw [hq]; right; right; unfold Ico; omega,
                  wd_but j2 k5 fun x a b => by unfold Ico; omega, j3.but k5 fun x k a b => by have := a.1; unfold Ico; omega,
                  j4.put sz_sx' (by omega) ?_ fun x hx => ?_⟩
                · rw [h_j_st8.2.2, h_j_dot1, hB]; simp only [Index.divmod_div _ hi_h, Index.divmod_mod _ hi_h]
                · have := Nat.div_add_mod x ne
                  by_cases c : x / ne = d ∧ x % ne = h
                  · right; rw [c.1, c.2] at this; omega
                  · left; exact ⟨hx.1, hx.2.imp id (by omega)⟩
              · vc
                refine ⟨⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.mono fun x hx => ⟨hx.1, (nx _ hx.2).imp id fun e => ⟨e, Nat.mod_lt _ ?_⟩⟩⟩, b5, y1⟩
                exact Nat.pos_of_ne_zero fun z => by have := hx.1; rw [z] at this; omega
            · vc
              refine ⟨⟨l0, l2, l3, l4.mono fun x hx => ⟨hx.1, (nx _ hx.2).resolve_right fun e => ?_⟩⟩, b5, y1⟩
              have := Index.div_lt_of_lt_mul' hx.1
              omega
          all_goals first | omega | exact size_slice (by omega)
        all_goals first | omega | rfl | exact size_slice (by omega)
      · vc
        refine ⟨up inv.1 fun d hd => ?_, inv.2⟩
        have := Nat.div_add_mod d n
        have : d % n = t → d / n < (nd + n - 1 - t) / n := fun e =>
          (Nat.le_div_iff_mul_le (show 0 < n by omega)).2 (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
        have := Nat.zero_le (d / n)
        simp only [hD]; omega
      · exact Nat.zero_le _
    all_goals omega
  · vc
    subst hI
    obtain ⟨⟨i1, i2, i3, i4⟩, -⟩ := inv
    have z := i1.size
    have dn : ∀ d, D n 0 d := fun d => by simp only [hD]; exact .inl (Nat.mod_lt _ (by omega))
    refine ⟨i1, ⟨_, i2, fun d k a b c => ?_⟩, ⟨by omega, fun d h => by rw [i3 d ⟨h, dn d⟩, hA]⟩, by omega, fun x h => by rw [i4 x ⟨h, dn _⟩, hB]⟩
    simp only [hV, Index.divmod_div _ b, Index.divmod_mod _ b]
    rw [if_pos ⟨dn d, (mc k d b).1 c⟩]
end Threshold.JPf.Pk
