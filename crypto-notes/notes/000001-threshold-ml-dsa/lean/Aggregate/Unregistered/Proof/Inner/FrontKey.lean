import Aggregate.Inner.Proof.RingCheckBase.A
import Aggregate.Unregistered.Proof.Key.LgAll
import Aggregate.Unregistered.Statement.Inner.Eqs
open Aggregate.Circuit.Ring Aggregate.Circuit.Unregistered Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode Aggregate.Iop.Inner.FrontProof

open Finset Polynomial
open Aggregate.Circuit.Unregistered (aCoef t1Coef)
open Aggregate.Circuit.Unregistered.KOk (SixRows ownRows blockL)
open Aggregate.Iop.Inner.FrontProof
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Fr

def rowsOn (pr : Fin 2 → ℕ → ℕ → ℕ → ℤ) (s : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) (j c : ℕ) : ℕ → ℤ :=
  if c < 36 then (if π = 0 ∧ 16 ≤ j then ownRows (T j) c else 0)
  else if c = 36 then bits (blockL (T j)) 252 4
  else if j < s then pr π j c else 0

abbrev rowsAt (l : KInner) (T : ℕ → ℕ → BitVec 64) : Fin 2 → ℕ → ℕ → ℕ → ℤ := rowsOn (pairRow l) l.s T

theorem blk_sigOf (T : ℕ → ℕ → BitVec 64) (j : ℕ) : blk (sigOf T j) = blockL (T j) := rfl

theorem ev_zero {G : Type} [CommRing G] (r : G) : ev 0 r = 0 := by simp [ev]

theorem lagr_sum {G : Type} [CommRing G] [CharP G 8380417] (r : G) (a : ℕ → ℕ) :
    ∑ u ∈ range 256, lagr 1 r u * (a u : G) =
      ev (Decode.coef (rep (intt fun u => (a u : ℕ)))) r := by
  letI : Algebra Circuit.Ring.F G := ZMod.algebra G 8380417
  have hm : ∀ x : Circuit.Ring.F, algebraMap Circuit.Ring.F G x = ((x.val : ℕ) : G) := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  have h := (lg_all.1 G r).1 fun u => (a u : ℕ)
  rw [sum_range, ev, sum_range]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) (h.trans (sum_congr rfl fun u _ => ?_))
  · rw [map_natCast, lg, hm, hm, lagr, one_mul]
  · rw [hm, Decode.coef, dif_pos u.2, rep, Int.cast_natCast]

section Ring
variable {G : Type} [CommRing G] (V : ValsA G) (n : ℕ)

theorem ea_at (j : ℕ) {k : ℕ} (hk : k < 6) :
    ea V n (8 * j + k) = if 16 ≤ j then eqZ n V.xs j * V.wR ^ k else 0 := by
  unfold ea ValsA.e
  rw [show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
  by_cases h : 16 ≤ j
  · rw [if_pos ⟨h, hk⟩, if_pos h]; ring
  · rw [if_neg fun hh => h hh.1, if_neg h]

theorem la_sum (T : ℕ → ℕ → BitVec 64) (p : ℕ) (w : ℕ → G) :
    ∑ u ∈ range 256, w u * la V n 1 T p u = ∑ j ∈ range (2 ^ n), eqZ n V.xs j * ∑ k ∈ range 6, V.wR ^ k *
      if 16 ≤ j then ∑ u ∈ range 256, w u * ((if p < 5 then aCoef (T j) k p u else t1Coef (T j) k u : ℕ) : G)
      else 0 := by
  simp only [la, one_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [ea_at V n j (mem_range.1 hk)]
  split
  · rw [mul_sum, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  · rw [mul_zero, mul_zero]
    exact sum_eq_zero fun u _ => by rw [zero_mul, mul_zero]

theorem keyVal_off (T : ℕ → ℕ → BitVec 64) (p : ℕ) : keyVal V n 0 T p = 0 := by
  have z : ∀ w : ℕ → G, ∑ u ∈ range 256, w u * la V n 0 T p u = 0 := fun w =>
    sum_eq_zero fun u _ => by rw [la, zero_mul, mul_zero]
  have z5 : ∀ w : ℕ → G, ∑ u ∈ range 256, w u * la V n 0 T 5 u = 0 := fun w =>
    sum_eq_zero fun u _ => by rw [la, zero_mul, mul_zero]
  unfold keyVal
  split
  · exact z _
  · rw [z5, mul_zero]

theorem gv_high (wR r : G) {E : ℕ → G} (h : ∀ c < 37, E c = 0) {v : ℕ} (hv : 11 ≤ v) : gv wR r E v = 0 := by
  unfold gv
  rw [if_neg (by omega)]
  split_ifs
  · exact sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      rw [h _ (by omega), mul_zero]
  · exact sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      rw [h _ (by omega), mul_zero]
  · exact h _ (by norm_num)
  · rfl

theorem gv_low (wR r : G) {E E' : ℕ → G} (h : ∀ c, 37 ≤ c → E c = E' c) {v : ℕ} (hv : v < 11) :
    gv wR r E v = gv wR r E' v := by
  unfold gv
  rw [if_pos hv, if_pos hv]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · split
    · rw [h _ (by omega)]
    · rw [h _ (by omega)]
  · split
    · rw [h _ (by omega)]
    · rw [h _ (by omega)]

theorem pair_sum (E : ℕ → G) :
    ∑ c ∈ Ico 37 69, V.wc c * E c = ∑ v ∈ range 11, V.phi ^ v * gv V.wR V.r E v := by
  obtain ⟨E', h0, h1⟩ : ∃ E' : ℕ → G, (∀ c < 37, E' c = 0) ∧ ∀ c, 37 ≤ c → E' c = E c :=
    ⟨fun c => if c < 37 then 0 else E c, fun c hc => if_pos hc, fun c hc => if_neg (by omega)⟩
  have h := wc_sum V E'
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 37) (by norm_num : 37 ≤ 69),
    sum_eq_zero (s := Ico 0 37) fun c hc => by rw [h0 c (mem_Ico.1 hc).2, mul_zero], zero_add,
    show range 18 = range (11 + 7) from rfl, sum_range_add,
    sum_eq_zero (s := range 7) fun v _ => by rw [gv_high _ _ h0 (Nat.le_add_right 11 v), mul_zero], add_zero] at h
  exact (sum_congr rfl fun c hc => by rw [h1 c (mem_Ico.1 hc).1]).trans
    (h.trans (sum_congr rfl fun v hv => by rw [gv_low _ _ h1 (mem_range.1 hv)]))

theorem check1_old (s : ℕ) (on i32 : G) (T : ℕ → ℕ → BitVec 64) (w : ℕ → G) (h1 : ∀ i < 11, w i = V.v i)
    (h2 : ∀ p < 6, w (11 + p) = keyVal V n on T p)
    (h3 : w 17 = ∑ j ∈ range (2 ^ n), eqZ n V.xs j * ev (bits (blockL (T j)) 252 4) V.r) :
    Check1 V n s on i32 T ↔
      rounds V.slotStep n ((V.r ^ 256 + 1) * ∑ u ∈ range 256, V.mq u * V.r ^ u) =
        rhs (FrontProof.mk V.wR V.tf V.r V.xs w) n s on i32 (sigOf T) := by
  unfold Check1
  refine Eq.congr_right ?_
  set W := FrontProof.mk V.wR V.tf V.r V.xs w with hW
  have hws : ∀ m ∈ (range 19).erase 13,
      (withKeys V (keyVal V n on T)).ws n on i32 m = W.ws n on i32 m := fun m hm => by
    have := mem_range.1 (mem_of_mem_erase hm)
    have hv : ∀ i < 17, (withKeys V (keyVal V n on T)).v i = W.v i := fun i hi => by
      show (if i < 11 then V.v i else keyVal V n on T (i - 11)) = w i
      split
      · rw [h1 i ‹_›]
      · rw [← h2 _ (by omega), show 11 + (i - 11) = i by omega]
    unfold ValsA.ws
    split_ifs
    · rw [hv _ (by omega), hv _ (by omega)]; rfl
    · rw [hv _ (by omega)]; rfl
    · rw [hv _ (by omega)]
    · rfl
    · rfl
    · rw [hv _ (by omega), hv _ (by omega)]; rfl
  have e1 : ∀ l, ∑ m ∈ (range 19).erase 13, (withKeys V (keyVal V n on T)).ws n on i32 m * V.ls n (sigOf T) m l =
      ∑ m ∈ range 19, (if m = 13 then 0 else W.ws n on i32 m) * V.ls n (sigOf T) m l := fun l => by
    rw [← add_sum_erase (range 19) _ (show 13 ∈ range 19 by simp), if_pos rfl, zero_mul, zero_add]
    exact sum_congr rfl fun m hm => by rw [hws m hm, if_neg (ne_of_mem_erase hm)]
  have e2 : ∀ X : ℕ → G, ∑ m ∈ range 19, W.ws n on i32 m * X m =
      ∑ m ∈ range 19, (if m = 13 then 0 else W.ws n on i32 m) * X m + -(V.et n on * V.wR ^ 6) * X 13 := fun X => by
    rw [← add_sum_erase (range 19) _ (show 13 ∈ range 19 by simp),
      ← add_sum_erase (range 19) _ (show 13 ∈ range 19 by simp), if_pos rfl, zero_mul, zero_add, add_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun m hm => by rw [if_neg (ne_of_mem_erase hm)]) rfl
  have e3 : ∑ p ∈ range 5, W.v (11 + p) = ∑ p ∈ range 5, keyVal V n on T p :=
    sum_congr rfl fun p hp => h2 p (by have := mem_range.1 hp; omega)
  have e4 : W.v 17 = ∑ j ∈ range (2 ^ n), eqZ n V.xs j * ev (seg (blk (sigOf T j)) 13) V.r := h3
  simp only [e1]
  unfold rhs
  rw [ls_sum, ls_sum W, e3, e4]
  have e5 := e2 fun m => ∑ j ∈ range (2 ^ n), eqZ n V.xs j * ev (seg (blk (sigOf T j)) m) V.r
  have e6 : W.et n on = V.et n on := rfl
  simp only [show W.xs = V.xs from rfl, show W.r = V.r from rfl, show W.wR = V.wR from rfl, e6]
  rw [e5]
  ring

end Ring

section On
variable (pr : Fin 2 → ℕ → ℕ → ℕ → ℤ) (s : ℕ) (T : ℕ → ℕ → BitVec 64)

theorem keyVal_tv (π : Fin 2) (V : ValsA (F π)) (n : ℕ) {p : ℕ} (hp : p < 6) :
    tv n (rowsOn pr s T π) V.wR V.r V.xs (11 + p) = keyVal V n (onF π) T p := by
  have low : ∀ j, ∀ c < 36, rowsOn pr s T π j c = if π = 0 ∧ 16 ≤ j then ownRows (T j) c else 0 :=
    fun j c hc => if_pos hc
  have hg : ∀ j, gv V.wR V.r (fun c => ev (rowsOn pr s T π j c) V.r) (11 + p) = ∑ k ∈ range 6, V.wR ^ k *
      ev (if π = 0 ∧ 16 ≤ j then ownRows (T j) (if p < 5 then 5 * k + p else 30 + k) else 0) V.r := fun j => by
    unfold gv
    rw [if_neg (by omega)]
    by_cases h5 : p < 5
    · rw [if_pos (by omega), Nat.add_sub_cancel_left]
      exact sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        beta_reduce
        rw [low j _ (by omega), if_pos h5]
    · rw [if_neg (by omega), if_pos (by omega)]
      exact sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        beta_reduce
        rw [low j _ (by omega), if_neg h5]
  unfold tv
  simp only [hg]
  obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
  · haveI : CharP (F 0) 8380417 := charF 0
    rw [onF_zero]
    unfold keyVal
    by_cases h5 : p < 5
    · rw [if_pos h5, la_sum]
      refine sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun k hk => congrArg _ ?_)
      have := mem_range.1 hk
      by_cases hj : 16 ≤ j
      · rw [if_pos ⟨rfl, hj⟩, if_pos hj, if_pos h5, ownRows, if_pos (by omega),
          show (5 * k + p) / 5 = k by omega, show (5 * k + p) % 5 = p by omega, ← lagr_sum]
        simp only [if_pos h5]
      · rw [if_neg fun h => hj h.2, if_neg hj, ev_zero]
    · rw [if_neg h5, la_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm]
      refine congrArg _ ?_
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_left_comm]
      refine congrArg _ ?_
      by_cases hj : 16 ≤ j
      · rw [if_pos ⟨rfl, hj⟩, if_pos hj, if_neg h5, ownRows, if_neg (by omega), Nat.add_sub_cancel_left, ev,
          mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [if_neg (by norm_num)]
        push_cast
        ring
      · rw [if_neg fun h => hj h.2, if_neg hj, ev_zero, mul_zero]
  · rw [onF_one, keyVal_off]
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (sum_eq_zero fun k _ => by
      rw [if_neg fun h => absurd h.1 (by decide), ev_zero, mul_zero])

theorem check1_iff (π : Fin 2) (V : ValsA (F π)) (n : ℕ) :
    Check1 V n s (onF π) (inv32 π) T ↔
      rounds V.slotStep n ((V.r ^ 256 + 1) * ∑ u ∈ range 256, V.mq u * V.r ^ u) =
        rhs (FrontProof.mk V.wR V.tf V.r V.xs fun i => if i < 11 then V.v i else tv n (rowsOn pr s T π) V.wR V.r V.xs i)
          n s (onF π) (inv32 π) (sigOf T) :=
  check1_old V n s _ _ T _ (fun _ hi => if_pos hi)
    (fun p hp => by rw [if_neg (by omega), keyVal_tv pr s T π V n hp]) rfl

theorem rowsOn_pair (π : Fin 2) (j : ℕ) {c : ℕ} (hc : 37 ≤ c) :
    rowsOn pr s T π j c = if j < s then pr π j c else 0 := by
  unfold rowsOn
  rw [if_neg (by omega), if_neg (by omega)]

theorem batch_tv {G : Type} [CommRing G] {n : ℕ} (hs : s ≤ 2 ^ n) (π : Fin 2) (V : ValsA G) :
    ∑ x ∈ range s, eqZ n V.xs x * ∑ c ∈ Ico 37 69, V.wc c * ∑ u ∈ range 256, (pr π x c u : G) * V.r ^ u =
      ∑ v ∈ range 11, V.phi ^ v * tv n (rowsOn pr s T π) V.wR V.r V.xs v := by
  have e : ∑ x ∈ range s, eqZ n V.xs x * ∑ c ∈ Ico 37 69, V.wc c * ev (pr π x c) V.r =
      ∑ x ∈ range (2 ^ n), eqZ n V.xs x * ∑ c ∈ Ico 37 69, V.wc c * ev (rowsOn pr s T π x c) V.r := by
    rw [← sum_subset (range_subset_range.2 hs) fun x _ hx => mul_eq_zero_of_right _ (sum_eq_zero fun c hc => by
      rw [rowsOn_pair pr s T π x (mem_Ico.1 hc).1, if_neg (by simpa using hx), ev_zero, mul_zero])]
    exact sum_congr rfl fun x hx => congrArg _ (sum_congr rfl fun c hc => by
      rw [rowsOn_pair pr s T π x (mem_Ico.1 hc).1, if_pos (mem_range.1 hx)])
  refine e.trans ?_
  simp only [pair_sum, tv, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rowsOn_own {j c : ℕ} (hj : 16 ≤ j) (hc : c < 36) : rowsOn pr s T 0 j c = ownRows (T j) c := by
  unfold rowsOn
  rw [if_pos hc, if_pos ⟨rfl, hj⟩]

theorem six_iff {j : ℕ} (hj : 16 ≤ j) : SixRows (ownRows (T j)) (blockL (T j)) ↔
    ∀ k < 7, ∀ u < 256, ringD (blockL (T j)) (rowsOn pr s T 0 j) 1 (inv32 0) k u = 0 := by
  rw [← ring_iff]
  unfold SixRows Decode.RingRows
  rw [and_iff_left fun u _ => by rw [show rowsOn pr s T 0 j 36 = bits (blockL (T j)) 252 4 from rfl, sub_self]]
  refine exists_congr fun w => forall₂_congr fun k hk => forall₂_congr fun u _ => and_congr Iff.rfl ?_
  rw [rowsOn_own pr s T hj (by omega), sum_congr rfl fun m hm => by
    rw [← rowsOn_own pr s T hj (by have := mem_range.1 hm; omega)]]

end On

variable (l : KInner) (T : ℕ → ℕ → BitVec 64)

theorem turn_congr {R R' : ℕ → ℕ → ℤ} (h : ∀ c, 37 ≤ c → R c = R' c) {o v : ℕ} (k : ℕ) (ho : 37 ≤ o)
    (hv : v < 11) : turn R o k v = turn R' o k v := by
  funext u
  unfold turn
  split
  · rw [h _ (by omega)]
  · rw [h _ (by omega)]

theorem digest_sum {n : ℕ} (hs : l.s ≤ 2 ^ n) (π : Fin 2) {o : ℕ} (ho : 37 ≤ o) (k u : ℕ) :
    ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11,
      mulX 256 (turn (rowsAt l T π j) o k v) (digit (blk (sigOf T j)) v) u =
    ∑ j ∈ Ico 16 l.s, ∑ v ∈ range 11,
      mulX 256 (turn (l.rows π j) o k v) (digit (blockL (T j)) v) u := by
  rw [← sum_subset (s₁ := Ico 16 l.s) (fun j hj => mem_range.2 ((mem_Ico.1 hj).2.trans_le hs))
    fun j _ hj => sum_eq_zero fun v hv => ?_]
  · refine sum_congr rfl fun j hj => sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    rw [turn_congr (R' := l.rows π j) (fun c hc => by
      rw [rowsAt, rowsOn_pair _ _ T π j hc, if_pos h2]
      funext x
      exact if_neg (by omega)) k ho (mem_range.1 hv), blk_sigOf]
  · rw [turn_congr (R' := 0) (fun c hc => by
      rw [rowsAt, rowsOn_pair _ _ T π j hc]
      split
      · funext x
        exact if_pos (by rw [mem_Ico] at hj; omega)
      · rfl) k ho (mem_range.1 hv)]
    refine sum_eq_zero fun x _ => ?_
    have : turn 0 o k v x = 0 := by unfold turn; split_ifs <;> simp
    rw [this, zero_mul]

theorem digest_iff {n : ℕ} (hs : l.s ≤ 2 ^ n) :
    Digest l T ↔ ∀ π : Fin 2, ∀ k < 27, ∀ u < 256, (digestD n (sigOf T) (rowsAt l T π) k u : F π) = 0 := by
  constructor
  · intro h π k hk u hu
    have := h π π.2 u hu
    rw [qHalf_eq] at this
    unfold digestD
    split
    · rename_i h16
      rw [digest_sum l T hs π le_rfl, Int.cast_sub, sub_eq_zero, ← modEq_iff]
      exact this.1 k h16
    · rw [digest_sum l T hs π (by norm_num), Int.cast_sub, sub_eq_zero, ← modEq_iff]
      exact this.2 _ (by omega)
  · intro h π hπ u hu
    have hq := qHalf_eq ⟨π, hπ⟩
    simp only at hq
    rw [hq]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h ⟨π, hπ⟩ k (by omega) u hu
      rwa [digestD, if_pos hk, digest_sum l T hs _ le_rfl, Int.cast_sub, sub_eq_zero, ← modEq_iff] at this
    · have := h ⟨π, hπ⟩ (16 + k) (by omega) u hu
      rwa [digestD, if_neg (by omega), Nat.add_sub_cancel_left, digest_sum l T hs _ (by norm_num),
        Int.cast_sub, sub_eq_zero, ← modEq_iff] at this

end Aggregate.Iop.Inner.Any.Fr
