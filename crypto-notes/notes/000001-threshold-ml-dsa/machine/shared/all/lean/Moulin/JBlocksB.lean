import Moulin.JBlocksA
/-! A uniform chunk is nearly the chunk that is made from uniform digits and a uniform pad. -/
namespace Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist E2E MM Fields Classical

theorem le_succ (n x : Nat) : le (n + 1) x = x % 256 :: le n (x / 256) := by
  unfold le tab
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congr (congrArg _ (by simp)) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem num_le (n x : Nat) : num (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le, tab, num, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    show x % 256 + 256 * num (le n (x / 256)) = _
    rw [ih]
theorem le_num {b : Bytes} (h : ∀ x ∈ b, x < 256) : le b.length (num b) = b ∧ num b < 256 ^ b.length := by
  induction b with
  | nil => exact ⟨rfl, by decide⟩
  | cons x b ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨a, c⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e : num (x :: b) = x + 256 * num b := rfl
    rw [List.length_cons, le_succ, e, show (x + 256 * num b) % 256 = x by omega, show (x + 256 * num b) / 256 = num b by omega, a,
      Nat.pow_succ]
    exact ⟨rfl, by omega⟩
theorem length_le' (n x : Nat) : (le n x).length = n := by simp [le, tab]
theorem le_lt (n x : Nat) : ∀ y ∈ le n x, y < 256 := fun y hy => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
  exact Nat.mod_lt _ (by decide)
theorem small (y : Y) : ∀ x ∈ bytesOf y, x < 256 := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
theorem yOf_bytes (y : Y) : yOf (bytesOf y) = y := funext fun i => by
  rw [yOf, PF.bytesOf_getD y i.isLt]
  exact Fin.ext (Nat.mod_eq_of_lt (y i).isLt)
theorem bytes_yOf {b : Bytes} (hl : b.length = 64) (h : ∀ x ∈ b, x < 256) : bytesOf (yOf b) = b := by
  apply List.ext_getElem
  · rw [PF.bytesOf_length, hl]
  · intro i h1 h2
    simp only [bytesOf, yOf, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (h _ (List.getElem_mem h2))
theorem num_y (y : Y) : yOf (le 64 (num (bytesOf y))) = y ∧ num (bytesOf y) < 2 ^ 512 := by
  have := le_num (small y)
  rw [PF.bytesOf_length] at this
  exact ⟨by rw [this.1, yOf_bytes], Nat.lt_of_lt_of_eq this.2 (by decide +kernel)⟩
theorem num_yOf {z : Nat} (h : z < 2 ^ 512) : num (bytesOf (yOf (le 64 z))) = z := by
  rw [bytes_yOf (length_le' ..) (le_lt _ _), num_le]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h (by decide +kernel))
theorem card_Y : card Y = 2 ^ 512 := by rw [card_fun, card_fin, card_fin]; decide +kernel

theorem foldl_congr {m k : Nat} {v v' : Nat → Nat} (h : ∀ i, i < k → v i = v' i) :
    (List.range k).foldl (fun a i => a * m + v i) 0 = (List.range k).foldl (fun a i => a * m + v' i) 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_append, ih fun i hi => h i (by omega)]; simp [h k (by omega)]
theorem foldl_digits {m k a : Nat} (ha : a < m ^ k) (j : Nat) (hj : j ≤ k) :
    (List.range j).foldl (fun x i => x * m + a / m ^ (k - 1 - i) % m) 0 = a / m ^ (k - j) := by
  induction j with
  | zero => exact (Nat.div_eq_of_lt ha).symm
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), show k - j = k - (j + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [List.foldl_cons, List.foldl_nil, show k - 1 - j = k - (j + 1) by omega]
    exact Nat.div_add_mod' _ _
/-- The window of pads that give x. -/
theorem window {M N x c : Nat} (hM : 0 < M) (hx : x < N) (hc : c * (N / M + 1) ≤ N) :
    let a := x * M / N; let lo := (a * N + M - 1) / M; let hi := ((a + 1) * N + M - 1) / M
    a < M ∧ ∃ z, ∀ i, i < c → z + i < N ∧ lo + (z + i) * (hi - lo) / N = x := by
  intro a lo hi
  have hN : 0 < N := by omega
  have a1 : a * N ≤ x * M := Nat.div_mul_le_self _ _
  have a2 : x * M < (a + 1) * N := by
    have := Nat.lt_mul_div_succ (x * M) hN
    rwa [Nat.mul_comm N] at this
  have l1 : lo ≤ x := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).2 (by rw [Nat.succ_mul]; omega))
  have l2 : x < hi := (Nat.le_div_iff_mul_le hM).2 (by rw [Nat.succ_mul]; omega)
  have l3 : hi ≤ lo + (N / M + 1) := by
    have b1 : a * N + M - 1 < (lo + 1) * M := by
      have := Nat.lt_mul_div_succ (a * N + M - 1) hM
      rwa [Nat.mul_comm M] at this
    have b2 : N < (N / M + 1) * M := by
      have := Nat.lt_mul_div_succ N hM
      rwa [Nat.mul_comm M] at this
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).2 ?_)
    rw [show (lo + (N / M + 1)).succ * M = (lo + 1) * M + (N / M + 1) * M by rw [← Nat.add_mul]; congr 1; omega, Nat.succ_mul a]
    omega
  refine ⟨(Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm M]; exact Nat.mul_lt_mul_of_pos_right hx hM), ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, x = lo + d := ⟨x - lo, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, hi - lo = s := ⟨_, rfl⟩
  have s0 : 0 < s := by omega
  have s1 : c * s ≤ N := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  have s2 : (d + 1) * N ≤ s * N := Nat.mul_le_mul_right _ (by omega)
  refine ⟨(d * N + s - 1) / s, fun i hi' => ?_⟩
  have z1 : (d * N + s - 1) / s * s ≤ d * N + s - 1 := Nat.div_mul_le_self _ _
  have z2 : d * N + s - 1 < s * ((d * N + s - 1) / s + 1) := Nat.lt_mul_div_succ _ s0
  have z3 : (i + 1) * s ≤ c * s := Nat.mul_le_mul_right _ hi'
  rw [Nat.mul_succ, Nat.mul_comm s] at z2
  rw [Nat.succ_mul] at z3 s2
  have up : ((d * N + s - 1) / s + i) * s < d * N + N := by rw [Nat.add_mul]; omega
  have dn : d * N ≤ ((d * N + s - 1) / s + i) * s := by rw [Nat.add_mul]; omega
  refine ⟨Nat.lt_of_mul_lt_mul_right (a := s) (by rw [Nat.mul_comm N]; omega), ?_⟩
  rw [hs, Nat.div_eq_of_lt_le dn (by rw [Nat.succ_mul]; exact up), hd]

/-- The chunk from a pad and k values modulo p. -/
def mix (p k : Nat) (z : Y × (Fin k → Zp p)) : Y :=
  yOf (le 64 (unext p k (fun i => if h : i < k then (z.2 ⟨i, h⟩).val else 0) (num (bytesOf z.1))))
theorem mix_dom (p k c : Nat) [FermatPrime p] {F : Rat} (h0 : 0 ≤ F) (hc : c * (2 ^ 512 / p ^ k + 1) ≤ 2 ^ 512)
    (hF : ((p ^ k : Nat) : Rat) ≤ F * c) : Skel.Dom F (unifT Y) ((unifT (Y × (Fin k → Zp p))).map (mix p k)) := by
  have hp : 0 < p := by have := FermatPrime.three_le (p := p); omega
  refine dom_count _ c h0 (fun y => ?_) ?_
  · obtain ⟨ha, z, hz⟩ := window (Nat.pow_pos hp : 0 < p ^ k) (num_y y).2 hc
    let a := num (bytesOf y) * p ^ k / 2 ^ 512
    let v : Fin k → Zp p := fun i => nat (a / p ^ (k - 1 - i.val) % p)
    have k1 := le_cnt_of_list (p := fun z => mix p k z = y) (l := (List.range c).map fun i => (yOf (le 64 (z + i)), v))
      (nodup_map_of_injOn _ List.nodup_range fun i hi j hj e => by
        have e1 := congrArg (fun w => num (bytesOf w.1)) e
        simp only [num_yOf (hz i (List.mem_range.1 hi)).1, num_yOf (hz j (List.mem_range.1 hj)).1] at e1
        omega)
      fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
        have hi := hz i (List.mem_range.1 hi)
        have e : (List.range k).foldl (fun x i => x * p + if h : i < k then (v ⟨i, h⟩).val else 0) 0 = a := by
          rw [foldl_congr (v' := fun i => a / p ^ (k - 1 - i) % p) fun i hi => by
            rw [dif_pos hi]; exact (Zp.val_ofNat _).trans (Nat.mod_mod _ _), foldl_digits ha k (Nat.le_refl k), Nat.sub_self,
            Nat.pow_zero, Nat.div_one]
        simp only [mix, unext, e, num_yOf hi.1]
        exact (congrArg (fun x => yOf (le 64 x)) hi.2).trans (num_y y).1
    rwa [List.length_map, List.length_range] at k1
  · rw [card_prod, card_fun (Fin k), card_Zp, card_fin, Rat.natCast_mul, Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right hF Rat.natCast_nonneg
/-- The chunk from four blocks of 16 bytes. -/
def four (z : Fin 4 → Fin (2 ^ 128)) : Y := yOf ((List.range 4).flatMap fun i => le 16 (if h : i < 4 then (z ⟨i, h⟩).val else 0))
theorem four_dom : Skel.Dom 1 (unifT Y) ((unifT (Fin 4 → Fin (2 ^ 128))).map four) := by
  refine dom_count _ 1 (by decide) (fun y => ?_) ?_
  · have l := PF.bytesOf_length y
    have k : ∀ i, i < 4 → le 16 (num (((bytesOf y).drop (16 * i)).take 16)) = ((bytesOf y).drop (16 * i)).take 16 ∧
        num (((bytesOf y).drop (16 * i)).take 16) < 2 ^ 128 := fun i hi => by
      have := le_num (b := ((bytesOf y).drop (16 * i)).take 16) fun x hx => small y x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      rw [List.length_take, List.length_drop, l, show min 16 (64 - 16 * i) = 16 by omega] at this
      exact ⟨this.1, Nat.lt_of_lt_of_eq this.2 (by decide +kernel)⟩
    refine le_cnt_of_list (l := [fun i => ⟨_, (k i.val i.isLt).2⟩]) (by simp) fun w hw => ?_
    rw [List.mem_singleton.1 hw, four]
    refine Eq.trans (congrArg yOf ?_) (yOf_bytes y)
    have e : ∀ (b : Bytes) (n : Nat), (b.drop n).take 16 ++ b.drop (n + 16) = b.drop n := fun b n => by
      rw [← List.drop_drop, List.take_append_drop]
    show le 16 _ ++ (le 16 _ ++ (le 16 _ ++ (le 16 _ ++ []))) = _
    simp only [dif_pos (show 0 < 4 by decide), dif_pos (show 1 < 4 by decide), dif_pos (show 2 < 4 by decide),
      dif_pos (show 3 < 4 by decide), (k 0 (by decide)).1, (k 1 (by decide)).1, (k 2 (by decide)).1, (k 3 (by decide)).1]
    rw [← List.drop_of_length_le (l := bytesOf y) (i := 16 * 3 + 16) (by omega), e, show 16 * 3 = 16 * 2 + 16 from rfl, e,
      show 16 * 2 = 16 * 1 + 16 from rfl, e, show 16 * 1 = 16 * 0 + 16 from rfl, e]
    rfl
  · rw [card_Y, card_fun, card_fin, card_fin]; decide +kernel
end Threshold.Moulin.Blk
