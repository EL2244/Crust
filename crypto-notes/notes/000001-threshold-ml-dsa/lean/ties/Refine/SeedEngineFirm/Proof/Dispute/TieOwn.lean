import Refine.SeedEngineFirm.Proof.Dispute.TieEnds
/-! # The sums by holder in step 5 of the search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
variable {P : Plan}

theorem sum_grid (n m : ℕ) (H : ℕ → R) : ∑ q ∈ range (n * m), H q = ∑ a ∈ range m, ∑ b ∈ range n, H (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem owned_spec (h : OnTest C I u v) (ha : Idle C a v W) (p : Slice (Usize × Usize)) (hp : p.val.map (fun a => (a.1.val, a.2.val)) = gaps v.P C.whole)
    {k : Slice T} {c} (hk : C.Are k.val c) (lc : (gaps v.P C.whole).length ≤ c.length) {cl : Slice (alloc.vec.Vec (sums.Value T))} {z}
    (hz : AreClaims C (.replicate c.length True) cl.val z) (hr : ByRank v.P z) : walk.ties.Walk.owned I a v.P.terms.n p k cl ⦃ r =>
      Tally C.good C.el r.val v.P.terms.n.val fun j => (((gaps v.P C.whole).zipIdx.filter (·.1.1 = j)).map fun a =>
        valueAt C v (column z a.2) a.1.2 + c.getD a.2 0).sum ⦄ := by
  have L := h.laws
  obtain ⟨e0, hz0, zero⟩ := L.whole.zero
  have lp : p.val.length = (gaps v.P C.whole).length := by simp [← hp]
  have lk := Are.length hk
  unfold walk.ties.Walk.owned walk.ties.Walk.owned_loop
  simp only [hz0, bind_tc_ok]
  refine spec_bind (fromElem_spec _ e0 (L.whole.clone e0) _) fun out eo => index_loop _ (fun i (t : alloc.vec.Vec T) =>
    Tally C.good C.el t.val v.P.terms.n.val fun j => ((((gaps v.P C.whole).zipIdx.take i).filter (·.1.1 = j)).map fun a =>
      valueAt C v (column z a.2) a.1.2 + c.getD a.2 0).sum) _ _ _ _ (by simp)
    ⟨by simp [eo], eo ▸ (are_replicate zero _).1, fun m hm => by simp [eo, zero.2]⟩ ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < p.val.length := by simpa using hi
    have eg : (gaps v.P C.whole)[i.val] = (p.val[i.val].1.val, p.val[i.val].2.val) := by simp [← hp]
    obtain ⟨g1, g2⟩ := gaps_within (List.getElem_mem (lp ▸ hi : i.val < (gaps v.P C.whole).length))
    rw [eg] at g1 g2
    have lt := ht.1
    simp only [walk.ties.Walk.owned_loop.body, e, bind_tc_ok]
    refine spec_bind (column_spec hz i (by simp; omega)) fun w hw => ?_
    step as ⟨_, s, e1⟩
    obtain rfl : s = p.val[i.val].2 := congrArg Prod.snd e1
    refine spec_bind (curve_value L h.valid ha.1.2.1 h.staffed (x := w.deref) (by simpa using hw) (by rw [column_length]; exact hr) _ g2) fun t0 h0 =>
      spec_bind (slice_is hk i (by omega)) fun t1 h1 => spec_bind (L.whole.plus' h0 h1) fun t2 h2 => ?_
    step as ⟨s, _, e1⟩
    obtain rfl : s = p.val[i.val].1 := congrArg Prod.fst e1
    step as ⟨t3, e3⟩
    refine spec_bind (L.whole.plus' (e3 ▸ ht.get (i := p.val[i.val].1.val) (by omega)) h2) fun t4 h4 => ?_
    step as ⟨s, _, e1⟩
    obtain rfl : s = p.val[i.val].1 := congrArg Prod.fst e1
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine (ht.set h4).congr fun j _ => ?_
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.filter_append, List.map_append, List.sum_append, List.getElem_zipIdx, eg]
    by_cases c : p.val[i.val].1.val = j <;> simp [c, valueAt]
  · intro it it' t e ht
    simp only [walk.ties.Walk.owned_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lp])] at ht⟩
theorem less_sums_spec (h : OnTest C I d.v v) (hl : Full v.P ⟨d.log⟩) (ha : Idle C a v W) (s : Slice Summed) (hs : s.val = if C.whole = .F then summed v.P else [])
    {w} (hw : AllAre C w (s.val.zipIdx.map (weightsOf C v))) {k} {cl : Slice (alloc.vec.Vec (sums.Value T))} {z} (hz : AreClaims C (.replicate k True) cl.val z)
    (hr : ByRank v.P z) (first : Usize) (hf : first.val + s.val.length ≤ k) (hk : k < 2 ^ 40) {own : Slice T} {g}
    (ho : Tally C.good C.el own.val v.P.terms.n.val g) : walk.ties.Walk.less_sums I a d (s, w.deref) (cl, first) own ⦃ t r => t = true ∧
      Tally C.good C.el r.val v.P.terms.n.val fun j => g j - ((s.val.zipIdx.filter fun a => j ∈ listed (preparers v.P) ∧ Sends (step v.P a.1.place.val) j).map
        fun a => sentAt C v (logOf ⟨d.log⟩) j a (cell z (rank v.P j) (first.val + a.2))).sum ⦄ := by
  have um := umax h.words
  have few := h.few
  have l32 := listed_le (preparers v.P)
  have la : (alloc.vec.Vec.len a.all).val = (listed (preparers v.P)).length := by rw [← ha.all]; simp
  have n0 : 0 < (listed (preparers v.P)).length := by have := h.staffed.2.2.2.2; omega
  have lw := hw.length_eq
  have lz := hz.length_eq
  unfold ByRank at hr
  simp only [List.length_map, List.length_zipIdx] at lw
  set N := (listed (preparers v.P)).length with eN
  let G (j i : ℕ) : R := if (listed (preparers v.P))[i % N]! = j ∧ Sends (step v.P s.val[i / N]!.place.val) j then
    sentAt C v (logOf ⟨d.log⟩) j (s.val[i / N]!, i / N) (cell z (i % N) (first.val + i / N)) else 0
  unfold walk.ties.Walk.less_sums walk.ties.Walk.less_sums_loop
  simp only [uncurry_apply_pair]
  have := Nat.mul_le_mul (show s.val.length ≤ 2 ^ 40 by omega) l32
  refine spec_bind (mul_ok h.words _ _ (by rw [la]; simp; omega)) fun m em => index_loop _ (fun i (t : Slice T) =>
    Tally C.good C.el t.val v.P.terms.n.val fun j => g j - ∑ q ∈ range i, G j q) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro i it it' t hi e ht
    rw [em, la, Slice.len_val] at hi
    have lq : i.val / N < s.val.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have lj : i.val % N < N := Nat.mod_lt _ n0
    have hF : C.whole = .F := by by_contra c; simp [hs, c] at lq
    simp only [walk.ties.Walk.less_sums_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    step as ⟨j, ej⟩
    rw [la] at eq ej
    refine spec_bind (listed_at ha.all j (by omega)) fun me eme => ?_
    have mn : me.val < v.P.terms.n.val := eme ▸ h.member (List.getElem_mem _)
    obtain ⟨c1, -, c2⟩ := hz.at (j := j.val) (by omega)
    rw [List.length_replicate] at c1
    step as ⟨r, er⟩
    subst er
    step as ⟨i4, e4⟩
    step as ⟨y, ey⟩
    step as ⟨b, eb⟩
    refine spec_bind (Slice.index_usize_spec w.deref q (by simp; omega)) fun u eu => ?_
    refine spec_bind (ht.read me mn) fun t0 h0 => spec_bind (less_sent_spec h.toOn hl hF (a := (b, q.val)) (by
      rw [← show s.val = summed v.P by rw [hs, if_pos hF], eb]; exact List.mem_zipIdx_iff_getElem?.2 (by simp)) me j (by omega) eme (w := u.deref)
      (by
        have := (List.forall₂_iff_get.1 hw).2 q.val (by omega) (by simp; omega)
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, zero_add] at this
        simp only [eu, eb, deref_val]; exact this) (ey ▸ (c2 _ _).1) h0) ?_
    rintro _ ⟨t1, rfl, h1⟩
    have lt := ht.1
    have a1 : (listed (preparers v.P))[i.val % N]! = me.val := by rw [getElem!_pos (listed (preparers v.P)) _ lj, eme]; simp only [ej]
    have a2 : s.val[i.val / N]! = b := by rw [getElem!_pos s.val _ lq, eb]; simp only [eq]
    step as ⟨t', et⟩
    refine ⟨_, rfl, ?_⟩
    rw [et, Slice.set_val_eq]
    refine (ht.set (z := -G me.val i.val) ?_).congr fun l _ => ?_
    · rw [← sub_eq_add_neg, show G me.val i.val = _ by simp only [G, a1, a2, true_and]; rw [← eq, ← ej, ← e4]]
      exact h1
    · rw [sum_range_succ, ← sub_sub, sub_eq_add_neg _ (G l i.val)]
      split
      · next c => rw [c]
      · next c => simp only [G, a1, c, false_and, if_false, neg_zero]
  · intro it it' t e ht
    simp only [walk.ties.Walk.less_sums_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ht.congr fun j _ => congrArg _ ?_⟩
    rw [em, la, Slice.len_val, Slice.length, Nat.mul_comm, sum_grid, List.sum_map_filter', zipIdx_eq, List.map_map, List.sum_range_eq_sum']
    refine sum_congr rfl fun q _ => ?_
    simp only [G, Function.comp]
    rw [sum_congr rfl (g := fun i => if (listed (preparers v.P))[i]! = j ∧ Sends (step v.P s.val[q]!.place.val) j then
      sentAt C v (logOf ⟨d.log⟩) j (s.val[q]!, q) (cell z i (first.val + q)) else 0) fun i m => by
        have := mem_range.1 m
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div n0, Nat.div_eq_of_lt this, add_zero]]
    by_cases m : j ∈ listed (preparers v.P)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      rw [sum_eq_single i (fun l hl ne => if_neg fun c => ne ((List.Nodup.getElem_inj_iff (listed_nodup _)).1
        ((getElem!_pos (listed (preparers v.P)) _ (mem_range.1 hl)).symm.trans c.1))) (by simp [hi]), rank_at _ hi, getElem!_pos (listed (preparers v.P)) _ hi]
      simp [m]
    · rw [sum_eq_zero fun l hl => if_neg fun c => m (by rw [← c.1, getElem!_pos (listed (preparers v.P)) _ (mem_range.1 hl)]; exact List.getElem_mem _)]
      simp [m]
theorem listed_full {n : ℕ} (h : n ≤ 32) : listed (2 ^ n - 1) = List.range n := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h
  rw [listed, e, List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]
theorem off_spec (W64 : Words64) (L : Laws C P I) {n} (h0 : 0 < n) (hn : n ≤ 31) {own : Slice T} {g} (ho : Tally C.good C.el own.val n g)
    {l : Slice (alloc.vec.Vec (Option T))} {f} (h : PadRows C n l.val f) : walk.ties.off I own l ⦃ bad _ =>
      bad.val = names (2 ^ n - 1) fun j => g j + ∑ i ∈ range n, (if j < i then 1 else -1) * (f j i).getD 0 ≠ 0 ⦄ := by
  have ll : (Slice.len own).val = n := by simpa using ho.1
  have := Nat.mul_le_mul hn hn
  let G (j i : ℕ) : R := if i / n = j then (if j < i % n then 1 else -1) * (f j (i % n)).getD 0 else 0
  unfold walk.ties.off walk.ties.off_loop0 walk.ties.off_loop1
  refine spec_bind (mul_ok W64 _ _ (by rw [ll]; omega)) fun m em => spec_bind (index_loop _ (fun i (t : Slice T) =>
    Tally C.good C.el t.val n fun j => g j + ∑ q ∈ range i, G j q) (fun t => Tally C.good C.el t.val n fun j =>
      g j + ∑ i ∈ range n, (if j < i then 1 else -1) * (f j i).getD 0) _ _ _ (by simp) (by simpa using ho) ?_ ?_) fun t ht => ?_
  · intro i it it' t hi e ht
    rw [em, ll] at hi
    have la : i.val / n < n := Nat.div_lt_of_lt_mul hi
    have lb : i.val % n < n := Nat.mod_lt _ h0
    have lt := ht.1
    simp only [walk.ties.off_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    rw [ll] at ea
    refine spec_bind (ht.read a (by omega)) fun t0 h1 => ?_
    step as ⟨a1, ea1⟩
    rw [ll] at ea1
    have lr := h.1
    step as ⟨r, er⟩
    step as ⟨b, eb⟩
    rw [ll] at eb
    obtain ⟨k1, k2⟩ := er ▸ h.2 a1.val (by omega)
    step as ⟨z, ez⟩
    step as ⟨a2, ea2⟩
    step as ⟨b2, eb2⟩
    rw [ll] at ea2 eb2
    refine spec_bind (Pₘ := fun r => Is C.good C.el r (g a.val + ∑ q ∈ range i.val, G a.val q + G a.val i.val)) ?_ fun t1 h2 => ?_
    · have k3 := ez ▸ k2 b.val (by omega)
      rw [show a1.val = a.val by omega] at k3
      rw [show G a.val i.val = (if a.val < b.val then 1 else -1) * (f a.val b.val).getD 0 by simp only [G, ← ea, ← eb, if_true]]
      generalize g a.val + ∑ q ∈ range i.val, G a.val q = y at h1
      unfold walk.ties.with_pad
      generalize f a.val b.val = o at *
      cases k3 with
      | none => exact (spec_ok _).2 (by simpa using h1)
      | some k3 =>
        dsimp only
        split
        · next c => rw [if_pos (by scalar_tac)]; simpa using L.whole.plus' h1 k3
        · next c => rw [if_neg (by scalar_tac)]; simpa [← sub_eq_add_neg] using L.whole.minus' h1 k3
    step as ⟨a3, ea3⟩
    rw [ll] at ea3
    step as ⟨t', et⟩
    refine ⟨_, rfl, ?_⟩
    rw [et, Slice.set_val_eq, show a3.val = a.val by omega]
    refine (ht.set h2).congr fun j _ => ?_
    rw [sum_range_succ, ← add_assoc]
    split
    · next c => rw [c]
    · next c => simp only [G, ← ea, c, if_false]
  · intro it it' t e ht
    simp only [walk.ties.off_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.congr fun j hj => congrArg _ ?_⟩
    rw [em, ll, sum_grid, sum_eq_single j (fun q _ ne => sum_eq_zero fun i hi => by
      simp only [G, Nat.mul_add_div h0, Nat.div_eq_of_lt (mem_range.1 hi), add_zero, ne, if_false]) (by simp [hj])]
    exact sum_congr rfl fun i hi => by simp only [G, Nat.mul_add_div h0, Nat.div_eq_of_lt (mem_range.1 hi), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (mem_range.1 hi), if_true]
  have lf := listed_full (show n ≤ 32 by omega)
  refine spec_bind (index_loop _ (fun k (s : U32) => s.val = namesTo (2 ^ n - 1) (fun j => g j + ∑ i ∈ range n, (if j < i then 1 else -1) * (f j i).getD 0 ≠ 0) k)
    (fun s => s.val = names (2 ^ n - 1) fun j => g j + ∑ i ∈ range n, (if j < i then 1 else -1) * (f j i).getD 0 ≠ 0) _ _ _ (by simp) rfl ?_ ?_)
    fun bad hb => (spec_ok _).2 (by exact hb)
  · intro k it it' s hk e hs
    rw [ll] at hk
    simp only [walk.ties.off_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (ht.read k hk) fun y hy => spec_bind (L.is_zero _ hy.1) fun z hz => spec_bind (mark (by simp [lf, hk]) _ ?_ k (by simp [lf]) s hs)
      fun i hi => (spec_ok _).2 ⟨_, rfl, hi⟩
    rw [hy.2] at hz; simpa using not_congr hz
  · intro it it' s e hs
    simp only [walk.ties.off_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.trans (namesTo_all _ (by simp [lf, ll]))⟩

end Refine.SeedEngineFirm.Dispute
