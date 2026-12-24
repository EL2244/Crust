import MoulinProg.PRelVal
import MoulinProg.PRegs1
/-! The packed batch: the registers of a coin, and the rows of the table. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

open MM.Index (CF evalC single)
/-- g holds the values ev of the results, 1 and 0. -/
def Regs (g : Vec) (ev : Index.Ref → FP) : Prop := g.size = 1644 ∧ Bnd g Fields.P ∧ rd g 1642 = 1 ∧ rd g 1643 = 0 ∧
  ∀ r : Index.Ref, r.before 11 = true → rd g (regOf r) = (ev r).val
/-- The w terms from place o on are the form φ. -/
def RowIs (o w : Nat) (φ : CF) : Prop := o + w ≤ 11018 ∧ w ≤ 9 ∧ (∀ k, k < w → pcoin.getD (o + k) 0 / 8 < 1644 ∧ pcoin.getD (o + k) 0 % 8 ≤ 4) ∧
  ∀ (g : Nat → FP) (ev : Index.Ref → FP), g 1642 = 1 → (∀ r : Index.Ref, r.before 11 = true → g (regOf r) = ev r) →
    lsum (List.range w) (fun k => (nat (pcoin.getD (o + k) 0 % 8) - 2) * g (pcoin.getD (o + k) 0 / 8)) = evalC ev φ
def rowW (n : Nat) : Nat := if n = 5 then 2 else n - 2
def rowO (n : Nat) : Nat := if n = 5 then 0 else if n = 6 then 636 else if n = 7 then 2132 else if n = 8 then 9792 else if n = 9 then 10248 else 10668
theorem nat_code {x : Int} (h : -2 ≤ x) (h' : x ≤ 2) : (nat (codeOf x) : FP) - 2 = (x : FP) ∧ codeOf x ≤ 4 := by
  have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem lsum_row (T : Nat → FP) : ∀ l : List Nat, lsum (List.range l.length) (fun k => T (l.getD k 0)) = lsum l T
  | [] => rfl
  | a :: l => by rw [List.length_cons, lsum_range_succ', lsum_cons, ← lsum_row T l]; rfl
theorem rowIs_of {o w : Nat} {φ : CF} (h1 : o + w ≤ 11018) (h2 : w ≤ 9) (h : rowOk w φ = true ∧ (pcoin.drop o).take w = rowN w φ) : RowIs o w φ := by
  have hl := rowN_len h.1
  have e : ∀ k, k < w → pcoin.getD (o + k) 0 = (rowN w φ).getD k 0 := fun k hk => by
    rw [← h.2]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_drop]
  obtain ⟨ok, -⟩ := h
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨-, c2⟩, c3⟩, c4⟩ := ok
  have c0 := nat_code c2 c3
  have c1 := fun t ht => And.intro (nat_code (c4 t ht).1.1 (c4 t ht).1.2) (c4 t ht).2
  refine ⟨h1, h2, fun k hk => ?_, fun g ev g1 gr => ?_⟩
  · have m : (rowN w φ).getD k 0 ∈ rowN w φ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [e k hk]
    generalize (rowN w φ).getD k 0 = x at m
    simp only [rowN, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at m
    rcases m with (rfl | ⟨t, ht, rfl⟩) | ⟨-, rfl⟩
    · omega
    · have := c1 t ht; have := regOf_lt this.2; omega
    · omega
  · rw [lsum_congr (g := fun k => (fun x => ((nat (x % 8) : FP) - 2) * g (x / 8)) ((rowN w φ).getD k 0)) fun k hk => by
      rw [e k (List.mem_range.1 hk)]]
    have s := lsum_row (fun x => ((nat (x % 8) : FP) - 2) * g (x / 8)) (rowN w φ)
    rw [hl] at s
    rw [s, rowN, lsum_append, lsum_cons, lsum_map, lsum_eq_zero (l := List.replicate _ 2) fun a ha => by
        rw [(List.mem_replicate.1 ha).2, show (nat (2 % 8) : FP) = 2 from rfl]; grind,
      show (8 * 1642 + codeOf φ.2) % 8 = codeOf φ.2 by omega, show (8 * 1642 + codeOf φ.2) / 8 = 1642 by omega, c0.1, g1,
      lsum_congr (g := fun t => ((t.1 : Int) : FP) * ev t.2) fun t ht => by
        have := c1 t ht
        rw [show (8 * regOf t.2 + codeOf t.1) % 8 = codeOf t.1 by omega, show (8 * regOf t.2 + codeOf t.1) / 8 = regOf t.2 by omega, this.1.1,
          gr _ this.2], evalC]
    grind
theorem table_pair {n x : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) (hx : x < mOf n) :
    RowIs (rowO n + 2 * rowW n * x) (rowW n) ((single n).getD x (CF.cst 0, CF.cst 0)).1 ∧
    RowIs (rowO n + 2 * rowW n * x + rowW n) (rowW n) ((single n).getD x (CF.cst 0, CF.cst 0)).2 := by
  have ok : rowsOk (rowO n) (rowW n) (prs n) = true ∧ rowW n ≤ 9 ∧ rowO n + 2 * rowW n * x + 2 * rowW n ≤ 11018 := by
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rows5, by decide, show 0 + 2 * 2 * x + 2 * 2 ≤ 11018 by have : x < 159 := hx; omega⟩
    · exact ⟨rows6, by decide, show 636 + 2 * 4 * x + 2 * 4 ≤ 11018 by have : x < 187 := hx; omega⟩
    · exact ⟨rows7, by decide, show 2132 + 2 * 5 * x + 2 * 5 ≤ 11018 by have : x < 766 := hx; omega⟩
    · exact ⟨rows8, by decide, show 9792 + 2 * 6 * x + 2 * 6 ≤ 11018 by have : x < 38 := hx; omega⟩
    · exact ⟨rows9, by decide, show 10248 + 2 * 7 * x + 2 * 7 ≤ 11018 by have : x < 30 := hx; omega⟩
    · exact ⟨rows10, by decide, show 10668 + 2 * 8 * x + 2 * 8 ≤ 11018 by have : x < 14 := hx; omega⟩
  obtain ⟨h, a, b⟩ := prs_at (n := n) (x := x) (by rw [single_len n (by omega) h5]; exact hx)
  have u := rows_at (x := 2 * x) ok.1 (by omega)
  have v := rows_at ok.1 h
  rw [a, show rowW n * (2 * x) = 2 * rowW n * x by grind] at u
  rw [b, show rowO n + rowW n * (2 * x + 1) = rowO n + 2 * rowW n * x + rowW n by grind] at v
  exact ⟨rowIs_of (by omega) ok.2.1 u, rowIs_of (by omega) ok.2.1 v⟩
/-- The seven small forms of side s in round 11. -/
theorem table_end {s i : Nat} (hs : s < 2) (hi : i < 7) : RowIs (10892 + 63 * s + 9 * i) 9 ((ends s).getD i (CF.cst 0)) := by
  have l : (ends 0 ++ ends 1).length = 14 := rfl
  have u := rows_at (x := 7 * s + i) rows11 (by omega)
  have e : (ends 0 ++ ends 1)[7 * s + i]'(by omega) = (ends s).getD i (CF.cst 0) := by
    have l0 : (ends 0).length = 7 := rfl
    have l1 : (ends 1).length = 7 := rfl
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
    · rw [List.getElem_append_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp [l0]
  rw [e, show 10892 + 9 * (7 * s + i) = 10892 + 63 * s + 9 * i by omega] at u
  exact rowIs_of (by omega) (by decide) u
theorem _root_.Threshold.JCode.j_pcoinT.size : j_pcoinT.data.size = 11018 := pcoin_len
theorem _root_.Threshold.JCode.j_pcoinT.bnd : Bnd j_pcoinT.data 65536 := Bnd.of_all (by decide) pcoin_lt
/-- P less a residue is its negative. -/
theorem nat_neg {x : Nat} (h : x ≤ 16291530649) : (nat (16291530649 - x) : FP) = - nat x := by
  have e : (nat (16291530649 - x + x) : FP) = 0 := by rw [Nat.sub_add_cancel h]; rfl
  rw [nat_add] at e; grind
theorem val_mod {x : Nat} {v : FP} (h : nat x = v) : x % 16291530649 = v.val := by rw [← h]; rfl
theorem pform_spec {g : Vec} {ev : Index.Ref → FP} {o w : Nat} {φ : CF} (hg : Regs g ev) (h : RowIs o w φ) :
    j_pform.Does O [o, w] [g] fun r _ => r = (evalC ev φ).val := by
  obtain ⟨sg, bg, g1, -, gr⟩ := hg
  obtain ⟨h1, h2, h3, h4⟩ := h
  have bg' : Bnd g 16291530649 := bg
  have e := h4 (fun n => nat (rd g n)) ev (by rw [g1]; rfl) fun r hr => by rw [gr r hr, nat_val]
  vc_start
  vc
  vc_for a ≤ 32583061298 * k ∧ (nat a : FP) =
    lsum (List.range k) fun k => (nat (pcoin.getD (o + k) 0 % 8) - 2) * nat (rd g (pcoin.getD (o + k) 0 / 8))
  · exact ⟨by omega, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    obtain ⟨t1, t2⟩ := h3 k hi_k
    have et : rd j_pcoinT.data (o + k) = pcoin.getD (o + k) 0 := rd_toArray _
    vc_step 1
    rw [et] at ht
    have bx := bg' (t / 2 ^ 3)
    have n0 : (nat 0 : FP) = 0 := rfl
    have n1 : (nat 1 : FP) = 1 := rfl
    have n2 : (nat 2 : FP) = 2 := rfl
    have n3 : (nat 3 : FP) = 3 := rfl
    have n4 : (nat 4 : FP) = 4 := rfl
    vc!
    all_goals
      rw [lsum_range_succ, ← i2, ← ht]
      refine ⟨by omega, ?_⟩
    · rw [show t % 8 = 0 by omega, nat_add, nat_mul, nat_neg (by omega), show (2 : Nat) ^ 1 = 2 from rfl, n0, n2]; grind
    · rw [show t % 8 = 1 by omega, nat_add, nat_neg (by omega), n1]; grind
    · rw [show t % 8 = 3 by omega, nat_add, n3]; grind
    · rw [show t % 8 = 4 by omega, nat_add, nat_mul, show (2 : Nat) ^ 1 = 2 from rfl, n4, n2]; grind
    · rw [show t % 8 = 2 by omega, n2]; grind
  · obtain ⟨i1, i2⟩ := inv
    vc
    rw [h_j_redp.1]; exact val_mod (i2.trans e)
theorem pseg_spec {T : Task} {e me i : Nat} {z sx g : Vec} {a : Nat → FP} (hz : Dims T e me z) (hr : Room T e sx) (ha : W8 sx e (nS T + 12) a)
    (hi : i + g.size ≤ PM T) : j_pseg.Does O [i] [g, sx, z] fun _ out => IsV (out 0) g.size fun t => res T a (i + t) := by
  have sz := hz.size
  have b := hz.vals.2.1
  have l := hz.le
  vc_start
  vc_for ∀ u, u < t → rd g u = (res T a (i + u)).val
  · intro u hu; omega
  · vc_call (pres_spec O hz hr ha (k := i + t) (by omega))
    have := val_lt (res T a (i + t))
    vc
    intro u hu
    rw [rd_wr]; split
    · next c => rw [c.1]; assumption
    · exact inv u (by omega)
  · vc
    exact ⟨by omega, inv⟩
theorem segs_rd {g g0 g1 g2 g3 g4 g5 g6 g7 g8 : Vec} (hg : g.size = 1644) (s0 : g0.size = 356) (s1 : g1.size = 159) (s2 : g2.size = 187)
    (s3 : g3.size = 64) (s4 : g4.size = 766) (s5 : g5.size = 28) (s6 : g6.size = 38) (s7 : g7.size = 30) (s8 : g8.size = 14) {n : Nat} (hn : n < 1642) :
    rd (splice (splice (splice (splice (splice (splice (splice (splice (splice g 0 g0) 356 g1) 515 g2) 702 g3) 766 g4) 1532 g5) 1560 g6) 1598 g7) 1628 g8) n =
      if n < 356 then rd g0 n else if n < 515 then rd g1 (n - 356) else if n < 702 then rd g2 (n - 515) else if n < 766 then rd g3 (n - 702)
      else if n < 1532 then rd g4 (n - 766) else if n < 1560 then rd g5 (n - 1532) else if n < 1598 then rd g6 (n - 1560)
      else if n < 1628 then rd g7 (n - 1598) else rd g8 (n - 1628) := by
  repeat' split
  all_goals
    repeat rw [rd_splice_out (by omega)]
    exact rd_splice_in (by omega) (by omega) (by first | omega | (simp only [size_splice]; omega))
/-- The masked relation whose result register n holds. -/
def regNo (T : Task) (c n : Nat) : Nat := if n < 356 then 3 * T.b + 356 * c + n else if n < 515 then T.st 5 - T.R + 159 * c + (n - 356)
  else if n < 702 then T.st 6 - T.R + 187 * c + (n - 515) else if n < 766 then T.st 7 - T.R + 64 * c + (n - 702)
  else if n < 1532 then T.st 7 - T.R + 64 * T.G + 766 * c + (n - 766) else if n < 1560 then T.st 8 - T.R + 28 * c + (n - 1532)
  else if n < 1598 then T.st 8 - T.R + 28 * T.G + 38 * c + (n - 1560)
  else if n < 1628 then T.st 9 - T.R + 30 * c + (n - 1598) else T.st 10 - T.R + 14 * c + (n - 1628)
theorem regNo_of (T : Task) (c : Nat) {r : Index.Ref} (hr : r.before 11 = true) : regNo T c (regOf r) = T.pmNo r.rnd (T.glob c r) := by
  have s4 := T.st_vals.1
  obtain ⟨-, r1, r2, r3⟩ := Index.before_iff hr
  obtain ⟨n, k⟩ := r
  simp only at r1 r2 r3
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Index.per, regOf, regNo, Task.pmNo, Task.zj, Task.glob,
    Nat.reduceEqDiff, true_or, or_true, or_self, if_true, if_false] at r1 ⊢ <;> (repeat' split) <;> omega
theorem regs_of {T : Task} {c i0 i1 i2 i3 i4 i5 i6 i7 i8 : Nat} {a : Nat → FP} {g g0 g1 g2 g3 g4 g5 g6 g7 g8 : Vec} (hc : c < T.G) (hg : g.size = 1644)
    (k0 : IsV g0 356 fun t => res T a (i0 + t)) (k1 : IsV g1 159 fun t => res T a (i1 + t)) (k2 : IsV g2 187 fun t => res T a (i2 + t))
    (k3 : IsV g3 64 fun t => res T a (i3 + t)) (k4 : IsV g4 766 fun t => res T a (i4 + t)) (k5 : IsV g5 28 fun t => res T a (i5 + t))
    (k6 : IsV g6 38 fun t => res T a (i6 + t)) (k7 : IsV g7 30 fun t => res T a (i7 + t)) (k8 : IsV g8 14 fun t => res T a (i8 + t))
    (h : i0 = 3 * T.b + 356 * c ∧ i1 = T.st 5 - T.R + 159 * c ∧ i2 = T.st 6 - T.R + 187 * c ∧ i3 = T.st 7 - T.R + 64 * c ∧
      i4 = T.st 7 - T.R + 64 * T.G + 766 * c ∧ i5 = T.st 8 - T.R + 28 * c ∧ i6 = T.st 8 - T.R + 28 * T.G + 38 * c ∧ i7 = T.st 9 - T.R + 30 * c ∧
      i8 = T.st 10 - T.R + 14 * c) :
    Regs (wr (wr (splice (splice (splice (splice (splice (splice (splice (splice (splice g 0 g0) 356 g1) 515 g2) 702 g3) 766 g4) 1532 g5) 1560 g6)
      1598 g7) 1628 g8) 1642 1) 1643 0) fun r => res T a (T.pmNo r.rnd (T.glob c r)) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  generalize hF : wr (wr _ 1642 1) 1643 0 = F
  have sF : F.size = 1644 := by rw [← hF]; simp only [size_wr, size_splice, hg]
  have K : ∀ n, n < 1642 → rd F n = (res T a (regNo T c n)).val := fun n hn => by
    rw [← hF, rd_wr_ne (by omega), rd_wr_ne (by omega), segs_rd hg k0.size k1.size k2.size k3.size k4.size k5.size k6.size k7.size k8.size hn, regNo]
    repeat' split
    · exact k0.get (by omega)
    · exact k1.get (by omega)
    · exact k2.get (by omega)
    · exact k3.get (by omega)
    · exact k4.get (by omega)
    · exact k5.get (by omega)
    · exact k6.get (by omega)
    · exact k7.get (by omega)
    · exact k8.get (by omega)
  have one : rd F 1642 = 1 := by rw [← hF, rd_wr_ne (by omega)]; exact rd_wr_same (by simp only [size_splice]; omega)
  have zero : rd F 1643 = 0 := by rw [← hF]; exact rd_wr_same (by simp only [size_wr, size_splice]; omega)
  refine ⟨sF, Bnd.of_lt (by decide) fun n hn => ?_, one, zero, fun r hr => by rw [K _ (regOf_lt hr), regNo_of T c hr]⟩
  by_cases e : n = 1642
  · rw [e, one]; decide
  by_cases e' : n = 1643
  · rw [e', zero]; decide
  · rw [K n (by omega)]; exact val_lt _
theorem pregs_spec {T : Task} {e me c : Nat} {z sx g : Vec} {a : Nat → FP} (hz : Dims T e me z) (hr : Room T e sx) (ha : W8 sx e (nS T + 12) a)
    (hg : g.size = 1644) (hc : c < T.G) :
    j_pregs.Does O [c] [g, sx, z] fun _ out => Regs (out 0) fun r => res T a (T.pmNo r.rnd (T.glob c r)) := by
  have sz := hz.size
  have bz := hz.bnd
  have b := hz.vals.2.1
  have sv := T.st_vals
  obtain ⟨-, -, -, -, -, -, -, -, z8, -, z10, -⟩ := hz.get
  obtain ⟨-, -, -, -, -, -, -, l1, -, -, -, -, -, -, l2, -⟩ := hz.le
  have S : ∀ (g : Vec) (i o n : Nat), g.size = 1644 → o + n ≤ 1644 → i + n ≤ PM T →
      j_pseg.Does O [i] [slice g o n, sx, z] fun _ out => IsV (out 0) n fun t => res T a (i + t) := fun g i o n h1 h2 h3 => by
    have s : (slice g o n).size = n := size_slice (by omega)
    have := pseg_spec O hz hr ha (g := slice g o n) (i := i) (by omega)
    rwa [s] at this
  vc_start
  vc_call (S _ _ _ _ hg (by omega) (by omega))
  have k4 := h_j_pseg
  vc_call (pmb_spec O hz (n := 5) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k5 := h_j_pseg
  vc_call (pmb_spec O hz (n := 6) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k6 := h_j_pseg
  vc_call (pmb_spec O hz (n := 7) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k6' := h_j_pseg
  vc_call (pmb_spec O hz (n := 7) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k7 := h_j_pseg
  vc_call (pmb_spec O hz (n := 8) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k7' := h_j_pseg
  vc_call (pmb_spec O hz (n := 8) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k8 := h_j_pseg
  vc_call (pmb_spec O hz (n := 9) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k9 := h_j_pseg
  vc_call (pmb_spec O hz (n := 10) (by omega) (by omega))
  vc_call (S _ _ _ _ (by simp [hg]) (by omega) (by omega))
  have k10 := h_j_pseg
  vc
  exact regs_of hc hg k4 k5 k6 k6' k7 k7' k8 k9 k10 (by omega)
end Threshold.JPf.Pk
