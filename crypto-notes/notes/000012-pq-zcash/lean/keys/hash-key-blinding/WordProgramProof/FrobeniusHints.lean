import WordProgramProof.PadValues
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {π : FamilyFormats.Par} {s : Sh} {P : Prog}
theorem pads (k : s.w ≤ 5 ∧ 1 + 2 * s.LR ≤ s.m ∧ 62 + 2 * s.LR ≤ s.NS) (x) {c : CT} (h : c.Len s) (Y : ℕ → Tm) : let y := (yT c).toArray; let p := fun i => ga y i * Y ((s.NS - 1 - i) % s.m); let F := F0 π s P x
    C.D (sT y.size fun i => if i < 1 + 2 * s.LR then p i else if i < s.m then 0 else p i * g (Prog.rwT s c) ((s.NS - 1 - i) / s.m)) + C.D (sT y.size fun i => if 1 + 2 * s.LR ≤ i ∧ i < s.m then p i else 0) * C.D (pcT c.u 1).2 =
      ∑ j ∈ range s.m, (∑ i ∈ range s.w, C.D c.be * eqT (C.dl c.u) i * (F.y (c.v C)).getD (s.NS - 1 - (i * s.m + j)) 0 + F.e (c.v C) j) * C.D (Y j) := by
  intro y p F
  obtain ⟨r, e1, e2⟩ := D_yT (C := C) (π := π) (s := s) (P := P) x c
  have L : (0 :: pw (C.dl c.u)).length = 1 + 2 * s.LR := by rw [List.length_cons, pw_len, dl_len, h.2.2.2.2, add_comm]
  have v : ∀ i, C.D (ga y i) = ((0 :: pw (C.dl c.u)) ++ r).getD i 0 := fun i => by rw [ga_arr, D_g, e1]
  have hz : ∀ i, (0 :: pw (C.dl c.u)).getD i 0 = if i < 1 + 2 * s.LR then C.D (ga y i) else 0 := fun i => by
    split; exacts [by rw [v, List.getD_append _ _ _ _ (by omega)], List.getD_eq_default _ _ (by omega)]
  have hy : ∀ i, (F.y (c.v C)).getD i 0 = if i < 1 + 2 * s.LR then 0 else C.D (ga y i) := fun i => by
    rw [e2]; split
    · rw [List.getD_append _ _ _ _ (by simpa)]; simp [*]
    · rw [v, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), L, List.length_replicate]
  have sz : y.size ≤ s.NS := by
    have a := congrArg List.length e1; have b := congrArg List.length e2; obtain ⟨h1, h2, h3, h4, -⟩ := h
    simp only [Fr.y, CT.v, F0, List.length_append, List.length_map, List.length_replicate, ew_len, pw_len, dl_len, h1, h2, h3, h4, List.length_cons, List.length_nil] at b
    rw [dl_len, List.length_append, L] at a; simp only [y, List.size_toArray]; omega
  have ext : ∀ G : ℕ → Q, ∑ i ∈ range y.size, C.D (ga y i) * G i = ∑ i ∈ range (s.w + 1), ∑ j ∈ range s.m, C.D (ga y (s.NS - 1 - (i * s.m + j))) * G (s.NS - 1 - (i * s.m + j)) := fun G => by
    rw [← sum_grid _ _ fun n => C.D (ga y (s.NS - 1 - n)) * G (s.NS - 1 - n)]
    refine .trans (sum_subset (range_subset_range.2 sz) fun i _ n => ?_) (sum_range_reflect (fun i => C.D (ga y i) * G i) _).symm
    rw [ga, Array.getD, dif_neg (mem_range.not.1 n)]; exact zero_mul _
  have rw' := (D_rwT (C := C) h.2.2.2.2 k.1).2
  rw [D_sT, D_sT, (D_pcT _ _).2, sum_mul, ← sum_add_distrib, sum_congr rfl (g := fun i => C.D (ga y i) * (C.D (Y ((s.NS - 1 - i) % s.m)) *
    if i < 1 + 2 * s.LR then 1 else if i < s.m then (C.dl c.u).prod else C.D (g (Prog.rwT s c) ((s.NS - 1 - i) / s.m)))) fun i _ => by
      simp only [p]; split_ifs <;> first | omega | simp [mul_assoc], ext, sum_comm]
  refine sum_congr rfl fun j m => ?_
  have m := mem_range.1 m
  have n : s.NS = s.w * s.m + s.m := Nat.succ_mul ..
  have ix : ∀ i ≤ s.w, (s.NS - 1 - (s.NS - 1 - (i * s.m + j))) % s.m = j ∧ (s.NS - 1 - (s.NS - 1 - (i * s.m + j))) / s.m = i := fun i l => by
    have := Nat.mul_le_mul_right s.m l
    rw [show s.NS - 1 - (s.NS - 1 - (i * s.m + j)) = j + s.m * i by rw [mul_comm s.m]; omega, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt m, Nat.div_eq_of_lt m, zero_add]; exact ⟨rfl, rfl⟩
  rw [sum_range_succ, add_mul, sum_mul]; congr 1
  · refine sum_congr rfl fun i l => ?_
    have l := mem_range.1 l; have := Nat.mul_le_mul_right s.m (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this
    rw [(ix i l.le).1, (ix i l.le).2, hy, if_neg (by omega), if_neg (by omega), if_neg (by omega), rw' i l]; ring
  · rw [(ix _ le_rfl).1, show s.NS - 1 - (s.w * s.m + j) = s.m - 1 - j by omega, if_pos (show s.m - 1 - j < s.m by omega)]
    show _ = ((C.dl c.u).prod * (F.y (c.v C)).getD (s.m - 1 - j) 0 + (0 :: pw (C.dl c.u)).getD (s.m - 1 - j) 0) * _
    rw [hy, hz]; split <;> ring
theorem D_sq (m : Array Tm) (j) : C.D (ga (m.map fun x => x * x) j) = C.D (ga m j) ^ 2 := by
  simp only [ga, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases m[j]? <;> simp [_root_.sq]
/-- the sum over the 128 powers x^(2^k) of a field element, taken in 32 groups of four -/
theorem phi {c : CT} {rw : LV} {M : ℕ → ℕ → Tm} {Y : ℕ → Tm} {κ μ : ℕ → Q} {N} (hw : rw.length = s.w) (hc : ∀ k < 128, C.D (cf c k) ^ 2 ^ (k - k % 4) = κ k) (hm : ∀ b < 4, ∀ j, C.D (M b j) = if j < N then μ j ^ 2 ^ b else 0) :
    C.D (sT 32 fun a => fr (sT 4 fun b => sT s.w fun i => if i * s.m < N then sT s.m (fun x => ga (tb s.m fun x => fr (Y x) ((128 - 4 * a) % 128)) x * M b (i * s.m + x)) * (cf c (4 * a + b) * g (rw.map (fr · ((128 - 4 * a) % 128))) i) else 0) (4 * a)) =
      ∑ j ∈ range s.m, (∑ i ∈ range s.w, C.D (g rw i) * if i * s.m + j < N then ∑ k ∈ range 128, κ k * μ (i * s.m + j) ^ 2 ^ k else 0) * C.D (Y j) := by
  have : ∀ (c : Prop) [Decidable c] (f : ℕ → Q), (if c then ∑ k ∈ range 128, f k else 0) = ∑ a ∈ range 32, ∑ b ∈ range 4, if c then f (a * 4 + b) else 0 := fun c _ f => by
    split; exacts [sum_grid 32 4 f, by simp]
  simp only [this, mul_sum, sum_mul]
  rw [sum_comm, sum_congr rfl fun i _ => sum_comm, sum_comm, D_sT]
  refine sum_congr rfl fun a u => ?_
  have u := mem_range.1 u
  have f : ∀ y : Q, (y ^ 2 ^ ((128 - 4 * a) % 128)) ^ 2 ^ (4 * a) = y := fun y => (fq_mod (m := 0) y (by omega) (by omega)).trans (pow_one y)
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm, D, den_fr, ← D, D_sT, sum_pow_char_pow]
  refine sum_congr rfl fun b v => ?_
  have v := mem_range.1 v
  rw [D_sT, sum_pow_char_pow]
  refine sum_congr rfl fun i l => ?_
  split; swap
  · rw [sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero, zero_mul]]; simp
  have := hc (4 * a + b) (by omega); rw [show 4 * a + b - (4 * a + b) % 4 = 4 * a by omega] at this
  rw [D, den_mul, den_mul, ← D, ← D, ← D, D_sT, mul_pow, mul_pow, this, show g (rw.map _) i = fr (g rw i) _ by simp [g, hw, mem_range.1 l]; rfl, D, den_fr, f, sum_pow_char_pow, sum_mul]
  refine sum_congr rfl fun j m => ?_
  rw [ga_tb (mem_range.1 m), D, den_mul, den_fr, mul_pow, f, ← D, ← D, ← D, hm b v, mul_comm a]; split
  · rw [← pow_mul, ← pow_add, add_comm b]; ring
  · simp
theorem v2 (o : P.ok = true) (k : s.ok P = true) : V2 π s P C := fun x c v n Y h => by
  simp only [Prog.ok, Sh.ok, Bool.and_eq_true, decide_eq_true_eq] at o k
  obtain ⟨⟨-, -, k1, k2, -, k3, -⟩, -⟩ := k
  have a := pads (C := C) (π := π) (P := P) ⟨k1, k2, k3⟩ x h fun j => ga Y (s.t + 1 + j)
  have r := D_rwT (C := C) h.2.2.2.2 k1; have m := D_mu (C := C) (π := π) o.1.2 x h
  simp only [Prog.finT, D, den_add, den_mul, den_fr]
  simp only [← D.eq_def]
  rw [add_assoc _ (C.D (sT _ _)), a, phi (Y := fun j => ga Y (s.t + 1 + j)) (M := fun b => ga (Array.getD _ b #[])) (μ := (F0 π s P x).mu (c.v C)) r.1 (fun _ => D_cf (π := π) (P := P) x h) fun b l j => by
    interval_cases b
    exacts [m 0 j, (D_sq ..).trans (by rw [m]; split <;> simp), m 2 j, (D_sq ..).trans (by rw [m]; split <;> simp [← pow_mul])], add_assoc, ← sum_add_distrib, dot, Sh.K0, sum_range_add, sum_eq_zero (s := range (s.t + 1)) fun i l => ?_, zero_add]
  swap; exact mul_eq_zero_of_left (if_neg (mem_range.1 l).not_ge) _
  congr 1
  · show _ = _ + C.D c.be * _ + C.D c.be ^ 2 * _ + C.D c.be ^ 3 * _; ring
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul]; congr 1
  refine .trans ?_ (if_pos (Nat.le_add_right (s.t + 1) j)).symm
  rw [add_right_comm, ← sum_add_distrib, show s.t + 1 + j - (F0 π s P x).H = j from Nat.add_sub_cancel_left .., Fr.a, mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun i l => by rw [r.2 i (mem_range.1 l), ← mul_add, add_comm, mul_assoc]; rfl)
#print axioms v2
end TowerProofs.SlotPrograms
