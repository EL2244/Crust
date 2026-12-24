import MoulinProg.KDealE
import MoulinProg.KDealG
import MoulinProg.KRoundCode
/-! Chunks in and out of memory, sums over rows of bits, and facts on the places of a batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

namespace KR
variable {p : Nat} [FermatPrime p]
theorem tab_add {α : Type} (c m : Nat) (f : Nat → α) : tab (c + m) f = tab c f ++ tab m fun t => f (c + t) := by
  simp [tab, List.range_add, List.map_append, List.map_map, Function.comp_def]
theorem tab_same {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
/-- A chunk in the front of an array of 512 values. -/
theorem front {v x : Vec} {m : Nat} {f : Nat → Zp p} (hv : v.size = 512) (bv : Bnd v p) (h : IsV x m f) (hm : m ≤ 512) :
    IsV (splice v 0 x) 512 fun t => if t < m then f t else nat (rd v t) := by
  refine ⟨by rw [size_splice, hv], fun t ht => ?_⟩
  have := h.size
  show _ = (if t < m then f t else nat (rd v t) : Zp p).val
  rw [rd_splice]
  by_cases c : t < m
  · rw [if_pos (by omega), if_pos c, Nat.sub_zero]; exact h.get c
  · rw [if_neg (by omega), if_neg c, val_nat (bv t)]
/-- One more chunk of words. -/
theorem grow {s o c m x : Nat} {a b : Vec} {f g : Nat → Zp p} (h : Wd s a o c f) (h' : Wd s b 0 m g) (hb : b.size = s * m)
    (e : ∀ t, t < m → g t = f (c + t)) (hx : x = o + s * c) (ha : x + s * m ≤ a.size) : Wd s (splice a x b) o (c + m) f := by
  subst hx
  refine Wd.join (h.keep size_splice fun k _ h2 => rd_splice_out (.inl h2)) ?_
  have := h'.splice (a := a) (u := o + s * c) (by omega)
  rw [Nat.add_zero] at this
  exact this.congr e
theorem growHas {o c m x : Nat} {a b : Vec} {f g : Nat → Zp p} (h : Has a o (encZ (tab c f))) (hb : b.toList = encZ (tab m g))
    (hc : c % 2 = 0) (e : ∀ t, t < m → g t = f (c + t)) (hx : x = o + lenZ p c) (ha : x + b.size ≤ a.size) :
    Has (splice a x b) o (encZ (tab (c + m) f)) := by
  subst hx
  have l : (encZ (tab c f)).length = lenZ p c := by rw [length_encZ]; simp [tab]
  rw [tab_add, encZ_append (by simp [tab, hc]), Has.append, l]
  refine ⟨h.keep size_splice fun k _ h2 => rd_splice_out (.inl (by omega)), ?_⟩
  rw [← tab_same e, ← hb]
  exact Has.splice ha
theorem only_grow {a b c : Vec} {rs : List (Nat × Nat)} {x : Nat} (h : Only a b rs) (hc : Bnd c 256)
    (d : ∃ r ∈ rs, r.1 ≤ x ∧ x + c.size ≤ r.2) : Only a (splice b x c) rs := by
  obtain ⟨r, hr, h1, h2⟩ := d
  refine ⟨by rw [size_splice, h.1], h.2.1.splice hc, fun n hn => ?_⟩
  have := hn r hr
  rw [rd_splice_out (by omega)]; exact h.2.2 n hn
theorem nat_sumN (m : Nat) (g : Nat → Nat) : (nat (Num.sumN m g) : Zp p) = lsum (List.range m) fun n => nat (g n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumN_succ, nat_add, ih, lsum_range_succ]
theorem lsum_add_range {F : Type} [Lean.Grind.CommRing F] (c m : Nat) (g : Nat → F) :
    lsum (List.range (c + m)) g = lsum (List.range c) g + lsum (List.range m) fun n => g (c + n) := by
  rw [List.range_add, lsum_append, lsum_map]
theorem lsum_rows {F : Type} [Lean.Grind.CommRing F] (m k : Nat) (g : Nat → F) :
    lsum (List.range (m * k)) g = lsum (List.range k) fun w => lsum (List.range m) fun n => g (m * w + n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, lsum_add_range, ih, lsum_range_succ]
/-- The sum of the values v whose bit is set, in the bytes r from o on. -/
def rs (r : Vec) (o m : Nat) (v : Nat → Nat) : Nat := Num.sumN m fun n => if (rd r (o + n / 8)).testBit (n % 8) then v n else 0
theorem rs_le {r : Vec} {o m L : Nat} {v : Nat → Nat} (h : ∀ n, n < m → v n ≤ L) : rs r o m v ≤ m * L :=
  sumN_bound fun n hn => by split; exact h n hn; omega
theorem _root_.Threshold.JCode.j_rowsum.spec (v r : Vec) (bv : Bnd v (2 ^ 44)) (hv : v.size ≤ 2816) (hr : v.size ≤ 8 * r.size) (br : Bnd r 256) :
    j_rowsum.Does O [] [v, r] fun x _ => x = rs r 0 v.size (rd v) ∧ x ≤ 2816 * 2 ^ 44 := by
  vc_start
  vc
  vc_for s = rs r 0 n (rd v)
  · rfl
  · have b1 : rs r 0 n (rd v) ≤ n * 2 ^ 44 := rs_le fun k _ => Nat.le_of_lt (bv k)
    have b2 := bv n
    have b3 : n * 2 ^ 44 ≤ 2816 * 2 ^ 44 := Nat.mul_le_mul_right _ (by omega)
    have e : rd r (n / 2 ^ 3) / 2 ^ (n % 2 ^ 3) % 2 ^ 1 = bit ((rd r (0 + n / 8)).testBit (n % 8) = true) := by
      rw [Nat.zero_add, Nat.testBit_eq_decide_div_mod_eq]
      show rd r (n / 8) / 2 ^ (n % 8) % 2 = _
      unfold bit; split <;> simp_all <;> omega
    have e2 : rd v n &&& (0 + 2 ^ 64 - rd r (n / 2 ^ 3) / 2 ^ (n % 2 ^ 3) % 2 ^ 1) % 2 ^ 64 =
        if (rd r (0 + n / 8)).testBit (n % 8) then rd v n else 0 := by
      rw [e, mask_bit (by decide), and_mask (k := 64) rfl (by omega)]
    vc
    · rw [hs, e2, inv]; rfl
  · vc
    exact ⟨inv, inv ▸ Nat.le_trans (rs_le fun k _ => Nat.le_of_lt (bv k)) (Nat.mul_le_mul_right _ hv)⟩
theorem rs_slice {r x : Vec} {o l lo m : Nat} {g : Nat → Nat} (hl : m ≤ 8 * l) (hx : lo + m ≤ x.size) (e : ∀ n, n < m → rd x (lo + n) = g n) :
    rs (slice r o l) 0 (slice x lo m).size (rd (slice x lo m)) = rs r o m g := by
  rw [size_slice hx]
  refine sumN_same fun n hn => ?_
  rw [Nat.zero_add, rd_slice_lt (by omega), rd_slice_lt hn, e n hn]
theorem nat_rs (r : Vec) (o m : Nat) (g : Nat → Zp p) : (nat (rs r o m fun n => (g n).val) : Zp p) =
    lsum (List.range m) fun n => if (rd r (o + n / 8)).testBit (n % 8) then g n else 0 := by
  rw [rs, nat_sumN]
  refine lsum_congr fun n _ => ?_
  split
  · exact nat_val _
  · rfl
/-- The three sums of row j over the first u pairs. -/
def S3 (rows : Vec) (k : Nat) (l : List Nat) (f : Nat → FP) (g : Nat → Fq) (j w : Nat) : Nat :=
  if j < 40 then rs rows (352 * (k * j + w)) 1280 fun n => (f (2816 * l.getD w 0 + n)).val
  else if j < 80 then rs rows (352 * (k * (j - 40) + w) + 160) 1536 fun n => (f (2816 * l.getD w 0 + (1280 + n))).val
  else rs rows (352 * (k * (j - 80) + w)) 2816 fun n => (g (2816 * l.getD w 0 + n)).val
theorem S3_le {rows k l f g j w} : S3 rows k l f g j w ≤ 2816 * 2 ^ 44 := by
  have a : ∀ x : FP, x.val ≤ 2 ^ 44 := fun x => by have := val_lt x; unfold Fields.P at this; omega
  have b : ∀ x : Fq, x.val ≤ 2 ^ 44 := fun x => by have := val_lt x; unfold Fields.q at this; omega
  unfold S3
  split
  · exact Nat.le_trans (rs_le fun n _ => a _) (by decide)
  split
  · exact Nat.le_trans (rs_le fun n _ => a _) (by decide)
  · exact rs_le fun n _ => b _
attribute [local irreducible] List.range in
theorem lsum_two (g : Nat → FP) : lsum (List.range 2816) g = lsum (List.range 1280) g + lsum (List.range 1536) fun n => g (1280 + n) :=
  lsum_add_range 1280 1536 g
theorem lamL (n : Nat) : rowL.lam n = if n < 1280 then 486 else 108 := by
  have d : rowL.d1 = 1280 := rfl
  unfold Lighter.Row.lam Lighter.Row.part
  rw [d]; split <;> rfl
theorem rowP {rows k l f g j} (hj : j < 40) : (nat (Num.sumN k (S3 rows k l f g j)) : FP) * nat 486 + nat (Num.sumN k (S3 rows k l f g (40 + j))) * nat 108 =
    lsum (List.range (2816 * k)) fun n => if (rd rows (352 * k * j + n / 8)).testBit (n % 8) then
      ((rowL.lam ((2816 * l.getD (n / 2816) 0 + n % 2816) % 2816) : Int) : FP) * f (2816 * l.getD (n / 2816) 0 + n % 2816) else 0 := by
  rw [lsum_rows, nat_sumN, nat_sumN, ← lsum_mul_right, ← lsum_mul_right, ← lsum_add]
  refine lsum_congr fun w _ => ?_
  rw [S3, S3, if_pos hj, if_neg (by omega), if_pos (by omega), nat_rs, nat_rs, ← lsum_mul_right, ← lsum_mul_right]
  refine Eq.trans ?_ (lsum_two _).symm
  have m : 352 * k * j = 352 * (k * j) := Nat.mul_assoc ..
  refine congr (congrArg _ ?_) ?_
  · refine lsum_congr fun n hn => ?_
    have := List.mem_range.1 hn
    rw [show (2816 * w + n) / 2816 = w by omega, show (2816 * w + n) % 2816 = n by omega, show (2816 * w + n) % 8 = n % 8 by omega,
      show 352 * k * j + (2816 * w + n) / 8 = 352 * (k * j + w) + n / 8 by omega, show (2816 * l.getD w 0 + n) % 2816 = n by omega,
      lamL, if_pos this]
    split
    · rw [Lean.Grind.CommSemiring.mul_comm]; rfl
    · exact Lean.Grind.Semiring.zero_mul _
  · refine lsum_congr fun n hn => ?_
    have := List.mem_range.1 hn
    rw [show (2816 * w + (1280 + n)) / 2816 = w by omega, show (2816 * w + (1280 + n)) % 2816 = 1280 + n by omega,
      show (2816 * w + (1280 + n)) % 8 = n % 8 by omega, show 40 + j - 40 = j by omega,
      show 352 * k * j + (2816 * w + (1280 + n)) / 8 = 352 * (k * j + w) + 160 + n / 8 by omega,
      show (2816 * l.getD w 0 + (1280 + n)) % 2816 = 1280 + n by omega, lamL, if_neg (show ¬ 1280 + n < 1280 by omega)]
    split
    · rw [Lean.Grind.CommSemiring.mul_comm]; rfl
    · exact Lean.Grind.Semiring.zero_mul _
theorem rowQ {rows k l f g j} (hj : j < 40) : (nat (Num.sumN k (S3 rows k l f g (80 + j))) : Fq) =
    lsum (List.range (2816 * k)) fun n => if (rd rows (352 * k * j + n / 8)).testBit (n % 8) then g (2816 * l.getD (n / 2816) 0 + n % 2816) else 0 := by
  rw [lsum_rows, nat_sumN]
  refine lsum_congr fun w _ => ?_
  rw [S3, if_neg (by omega), if_neg (by omega), nat_rs]
  have m : 352 * k * j = 352 * (k * j) := Nat.mul_assoc ..
  refine lsum_congr fun n hn => ?_
  have := List.mem_range.1 hn
  rw [show (2816 * w + n) / 2816 = w by omega, show (2816 * w + n) % 2816 = n by omega, show (2816 * w + n) % 8 = n % 8 by omega,
    show 80 + j - 80 = j by omega, show 352 * k * j + (2816 * w + n) / 8 = 352 * (k * j + w) + n / 8 by omega]
end KR

namespace KR
theorem sorted_len : ∀ (l : List Place) (b : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, b ≤ x.val) → b ≤ 256 → l.length + b ≤ 256
  | [], _, _, _, h => by simpa using h
  | x :: l, b, h, hb, _ => by
    have := sorted_len l (x.val + 1) (List.pairwise_cons.1 h).2 (fun y hy => (List.pairwise_cons.1 h).1 y hy) x.isLt
    have := hb x (by simp)
    simp only [List.length_cons]; omega
theorem batch_facts {R : Par} (hb : R.kind = .batch) (ok : R.Ok) : R.places.take (2 * R.f + 1) = R.D ∧ 2 * R.f + 1 ≤ R.places.length ∧
    R.places.length ≤ 256 ∧ R.places.Nodup ∧ R.D.Nodup ∧ (∀ j ∈ R.D, j.val < 128) ∧ ∀ j ∈ R.D, j ∈ R.places := by
  have s : R.places.Pairwise (· < ·) := by
    by_cases pk : R.pk
    · exact (ok.P_ok pk).2.2.1
    · rw [Par.places, ok.N_nil (by rw [hb]; nofun) pk, List.append_nil]; exact ok.S_sorted
  have nd : R.places.Nodup := s.imp fun h => Fin.ne_of_lt h
  have e : R.places.take (2 * R.f + 1) = R.D := by
    rw [Par.D, if_neg (by rw [hb]; nofun), Par.places, List.take_append_of_le_length ok.S_len]
  have l := ok.S_len
  refine ⟨e, by rw [Par.places, List.length_append]; omega, sorted_len _ 0 s (fun _ _ => Nat.zero_le _) (by decide), nd,
    e ▸ nd.sublist (List.take_sublist ..), fun j hj => ok.S_old j ?_, fun j hj => List.mem_of_mem_take (e ▸ hj)⟩
  rw [Par.D, if_neg (by rw [hb]; nofun)] at hj
  exact List.mem_of_mem_take hj
theorem moved {p : Nat} [FermatPrime p] {s o o' n : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (e : o = o') : Wd s a o' n f := e ▸ h
theorem chunk {p : Nat} [FermatPrime p] {s o n c m x : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (hm : c + m ≤ n) (hx : x = o + s * c) :
    Wd s (slice a x (s * m)) 0 m fun t => f (c + t) := by
  subst hx
  have h1 := h.1
  have : s * (c + m) ≤ s * n := Nat.mul_le_mul_left _ hm
  rw [Nat.mul_add] at this
  have := (h.sub hm).slice (u := o + s * c) (l := s * m) (Nat.le_refl _) (Nat.le_refl _) (by omega)
  rwa [Nat.sub_self] at this
end KR

end Threshold.JPf
