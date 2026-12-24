import Refine.MoulinLines.Proof.Add
import Refine.MoulinLines.Proof.Calls
/-! # The sums of parallel lines over a range of levels -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
/-- What the line (a; b, c) adds on level k under the weight of class κ. -/
def term (M : Profile) (first : Fin 3 → M.Line) (y : Common.Bytes) (e : ℕ → Fp) (κ a b c k : ℕ) : Fp :=
  levelWeight M first κ k * (sign (!bitOf y (8 * rowAt M a k b + c)) *
    e ((M.q * k + (b + a * k) % M.q) * M.q + (c + a ^ 2 * k) % M.q))
theorem block_end {n m i j : ℕ} (hi : i < n) (hj : j ≤ m) : m * i + j ≤ n * m :=
  calc m * i + j ≤ m * (i + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ n * m := by rw [mul_comm n]; exact Nat.mul_le_mul_left m hi
theorem row_end {a k b : ℕ} (ha : a < directions M) (hk : k < M.length) (hb : b < M.q) :
    rowAt M a k b + rowBytes M ≤ publicBytes M := by
  rw [rowAt, add_assoc]
  exact block_end ha (block_end (block_end hk (j := b + 1) hb) le_rfl)
theorem points_end {k y : ℕ} (hk : k < M.length) (hy : y < M.q) : (M.q * k + y) * M.q + M.q ≤ pointCount M := by
  rw [pointCount, pow_two, ← mul_assoc, mul_comm _ M.q]
  exact block_end (block_end hk (j := y + 1) hy) le_rfl
theorem bitOf_slice {y : List U8} {row stop c : ℕ} (h : stop ≤ y.length) (hc : row + c / 8 < stop) :
    bitOf (bytes (y.slice row stop)) c = bitOf (bytes y) (8 * row + c) := by
  have len : (y.slice row stop).length = stop - row := by simp [List.slice]; omega
  rw [bitOf, bitOf, bytes_getD (by omega), bytes_getD (by omega), Nat.mul_add_mod]
  simp [List.slice, Nat.mul_add_div]
theorem level_weights {first : Fin 3 → M.Line} (G : Good M first) {w : List U64} {k : ℕ} (hk : k < M.length)
    (hw : (nats w).map Nat.cast = (List.range (4 * M.length)).map fun i => levelWeight M first (i % 4) (i / 4)) :
    Capped (w.slice (4 * k) (4 * (k + 1))) 4 12 fun i => levelWeight M first i k := by
  have len : w.length = 4 * M.length := by simpa using congrArg List.length hw
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  have e : (w[4 * k + i]!.val : ℤ) = levelWeight M first i k := by
    have := List.getElem_of_eq hw (i := 4 * k + i) (by simp; omega)
    rw [getElem!_pos _ _ (by omega)]
    simpa [nats, Nat.mul_add_div, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi] using this
  have := (G.small i k).2
  rw [List.getElem!_slice _ _ _ _ (by omega)]
  exact ⟨by omega, by beta_reduce; rw [← e, Int.cast_natCast]⟩

theorem sums_spec (L : Layout D M first N) (G : Good M first) (y : Slice U8) (e weights : Slice U64) (kinds : Slice Usize)
    (a b lo hi : Usize) (κ : ℕ → ℕ) (hy : y.length = publicBytes M) (he : outerAt M ≤ e.length) (hr : Reduced e.val)
    (hw : (nats weights.val).map Nat.cast = (List.range (4 * M.length)).map fun i => levelWeight M first (i % 4) (i / 4))
    (hk : nats kinds.val = (List.range M.q).map κ) (hκ : ∀ c, κ c ≤ 3) (ha : a.val < directions M) (hb : b.val < M.q)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ M.length) :
    sums.sums D y e weights kinds a b lo hi ⦃ r => (held r).length = M.q ∧ ∀ c < M.q, (held r)[c]!.val ≤ 128 * 12 * P ∧
      ((held r)[c]!.val : Fp) = ∑ k ∈ Ico lo.val hi.val, term M first (bytes y.val) (vals e.val) (κ c) a.val b.val c k ⦄ := by
  have S := L.sized
  have hq := G.q
  have hl := G.length.2
  have hd := G.directions
  have q0 := Nat.pos_of_ne_zero M.q_ne
  have eq := S.prime
  have lw : weights.val.length = 4 * M.length := by simpa using congrArg List.length hw
  have big := usize_big
  unfold sums.sums sums.sums_loop
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 D.prime rfl as ⟨v, hv, hv'⟩
  simp only [secret_new, bind_tc_ok]
  refine Circ.span_loop _ (fun k (r : alloc.vec.Vec U64) => Capped r.val M.q (k * (12 * P)) fun c =>
    ∑ j ∈ Ico lo.val k, term M first (bytes y.val) (vals e.val) (κ c) a.val b.val c j) _ _ _ _ hlo
    ⟨hv'.trans eq, fun c hc => ?_⟩ ?_ ?_
  · rw [hv, getElem!_pos _ c (by simpa [eq] using hc), List.getElem_replicate]; simp
  · intro k it it' r hk0 hk1 n hs0
    have hl' : k.val < M.length := by omega
    have ak : a.val * k.val ≤ 64 * 128 := Nat.mul_le_mul (by omega) (by omega)
    have aa : a.val * a.val ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have aak : a.val * a.val * k.val ≤ 64 * 64 * 128 := Nat.mul_le_mul aa (by omega)
    unfold sums.sums_loop.body
    simp only [n, bind_tc_ok]
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    rw [h9, h8, eq] at h10
    have lt : i10.val < M.q := h10 ▸ Nat.mod_lt _ q0
    step with L.point (⟨k.val, hl'⟩, ⟨i10.val, lt⟩, ⟨0, q0⟩) k i10 0#usize rfl rfl rfl as ⟨start, hs⟩
    step with L.row a k b ha hl' hb as ⟨row, hrow⟩
    replace hs : start.val = (M.q * k.val + i10.val) * M.q := hs
    have pe : start.val + M.q ≤ e.val.length := by
      have := points_end hl' lt
      rw [outerAt] at he; scalar_tac
    have re : row.val + rowBytes M ≤ y.val.length := hrow ▸ (row_end ha hl' hb).trans hy.ge
    step as ⟨i11, h11⟩
    step as ⟨points, hp, _⟩
    have rb := S.row_bytes
    step with rb as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨bits, hbits, lb⟩
    simp only [secret_deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨i14, h14⟩
    rw [← h14] at aak
    step as ⟨i15, h15⟩
    step as ⟨i16, h16⟩
    have kinds3 : profile.KINDS.val = 3 := by unfold profile.KINDS; rfl
    step as ⟨i17, h17⟩
    replace h17 : i17.val = 4 := by omega
    have m18 : i17.val * k.val = 4 * k.val := by rw [h17]
    step as ⟨i18, h18⟩
    step as ⟨i19, h19⟩
    step as ⟨i20, h20⟩
    have m21 : i19.val * i20.val = 4 * (k.val + 1) := by rw [h19, h20, kinds3]
    step as ⟨i21, h21⟩
    step as ⟨s1, hs1, _⟩
    have fp : Fps points.val M.q fun i => vals e.val (start.val + i) := by
      have := fps_slice hr.fps (a := start.val) (b := i11.val) (by omega)
      rwa [← hp, show i11.val - start.val = M.q by omega] at this
    have fw : Capped s1.val 4 12 fun i => levelWeight M first i k.val := by
      rw [hs1, h18, h21, m18, m21]; exact level_weights G hl' hw
    rw [h15, h14, eq, ← pow_two] at h16
    have cap : k.val * (12 * P) + 12 * P < 2 ^ 64 := by unfold P; omega
    step with add_level r.slice points s1 i16 bits kinds hs0 cap fp hq (h16 ▸ Nat.mod_lt _ q0)
      (by rw [lb, h13, h12, rowBytes]; omega) hk hκ fw as ⟨s2, hs2⟩
    refine ⟨_, rfl, hs2.1, fun c hc => ⟨by rw [add_mul, one_mul]; exact (hs2.2 c hc).1, (hs2.2 c hc).2.trans ?_⟩⟩
    beta_reduce
    rw [sum_Ico_succ_top hk0, term, hbits, bitOf_slice (by omega) (by rw [h13, h12, rowBytes]; omega), hrow, hs, h10, h16,
      Nat.add_mod_mod]
  · intro it it' r n hr
    unfold sums.sums_loop.body
    simp only [n, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hr.1, fun c hc => ⟨(hr.2 c hc).1.trans ?_, (hr.2 c hc).2⟩⟩
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
end Refine.MoulinLines
