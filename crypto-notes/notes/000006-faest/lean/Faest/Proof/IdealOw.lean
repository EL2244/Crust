import Faest.Proof.IdealOwMiss
import Faest.Proof.IdealOwKeys
import Faest.Proof.AvgReg
/-! The theorem `IdealOW`. -/
namespace Faest.Ideal.Ow
open Prog hiding pure bind
open Enum

theorem mul_div_le {a b w : Rat} (hw : 0 < w) (h : a ≤ b) : a * w⁻¹ ≤ b * w⁻¹ :=
  Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.2 hw))

theorem cross {a b c d : Rat} (hc : 0 < c) (hd : 0 < d) (h : a * d ≤ b * c) : a * c⁻¹ ≤ b * d⁻¹ := by
  have := mul_div_le hd (mul_div_le hc h)
  rwa [show a * d * c⁻¹ * d⁻¹ = a * c⁻¹ * (d * d⁻¹) by grind, show b * c * c⁻¹ * d⁻¹ = b * d⁻¹ * (c * c⁻¹) by grind,
    Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.mul_one] at this

theorem affine1 {N M : Rat} {p : Nat} (h : 2 * ((p : Rat) + 1) < M) :
    Affine N M p (fun _ r => 1 - (r + 1) * (M - 2 * (p + 1))⁻¹) fun _ _ => 0 := by
  have hc := Rat.le_of_lt (Rat.inv_pos.2 (show 0 < M - 2 * (p + 1) by grind))
  have one {i r : Nat} {m : Rat} (h1 : i + r ≤ p) (h2 : M - 2 * i ≤ m) : 1 ≤ m * (M - 2 * (p + 1))⁻¹ := by
    have : (i : Rat) ≤ p := Rat.natCast_le_natCast.2 (by omega)
    have := mul_div_le (w := M - 2 * (p + 1)) (a := M - 2 * (p + 1)) (b := m) (by grind) (by grind)
    rwa [Rat.mul_inv_cancel _ (by grind)] at this
  generalize (M - 2 * (p + 1))⁻¹ = c at *
  refine ⟨fun i r m h1 h2 _ => ?_, fun i r m h1 h2 _ => ?_, fun i r m m' h1 h2 _ h3 h4 => ?_⟩
  · have := one h1 h2
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) (show 0 ≤ m * c by grind)
    grind
  · have := one (r := r) (by omega) h2
    push_cast; grind
  · have := one (r := r) (by omega) h2
    have := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ r + 1 by have := Rat.natCast_nonneg (a := r); grind) hc)
      (show 0 ≤ m - m' by grind)
    push_cast; grind

theorem affine2 {N M : Rat} {p : Nat} (h : (p : Rat) + 1 < N) :
    Affine N M p (fun i r => (N - i) * (N - i - (r + 1))⁻¹) fun i r => 2 * (r + 1) * ((N - i) * (N - i - (r + 1))⁻¹) := by
  refine ⟨fun i r m h1 _ h3 => ?_, fun i r m h1 _ h3 => ?_, fun i r m m' h1 _ h3 h4 _ => ?_⟩
  all_goals
    have h1 := Rat.natCast_le_natCast.2 h1
    have hr := Rat.natCast_nonneg (a := r)
    push_cast at *
  · have a := Rat.mul_nonneg hr (show 0 ≤ N - i - m by grind)
    have b := Rat.mul_nonneg hr (show 0 ≤ N - i by grind)
    have := cross (a := (N - i) * (m - 2 * (r + 1))) (b := m - 1) (c := N - i - (r + 1)) (d := 1) (by grind) (by decide)
      (by grind)
    rw [show (1 : Rat)⁻¹ = 1 by decide +kernel] at this
    generalize (N - i - (r + 1))⁻¹ = w at *
    grind
  · have a := Rat.mul_nonneg (show 0 ≤ N - i by grind) (show 0 ≤ 2 * (N - i) - m by grind)
    have := cross (a := (N - i) * (m - 2 * (r + 1 + 1))) (b := (N - i) * (m - 2 * (r + 1))) (c := N - i - (r + 1 + 1))
      (d := N - i - (r + 1)) (by grind) (by grind) (by grind)
    generalize (N - i - (r + 1))⁻¹ = w at *
    generalize (N - i - (r + 1 + 1))⁻¹ = w' at *
    grind
  · have a := Rat.mul_nonneg (show 0 ≤ m' - (m - 1) by grind) (show 0 ≤ N - (i + 1) by grind)
    have := mul_div_le (a := (N - i) * (m - 2 * (r + 1 + 1))) (b := m' * (N - (i + 1)) - 2 * (r + 1) * (N - i))
      (w := N - i - (r + 1 + 1)) (by grind) (by grind)
    have e := Rat.mul_inv_cancel (N - (i + 1)) (by grind)
    rw [show N - (i + 1) - (r + 1) = N - i - (r + 1 + 1) by grind, Rat.div_def]
    generalize (N - i - (r + 1 + 1))⁻¹ = w at *
    generalize (N - (i + 1))⁻¹ = v at *
    rw [show 2 * ((r : Rat) + 1) * ((N - (i + 1)) * w) * ((N - i) * v) = 2 * (r + 1) * (N - i) * w * ((N - (i + 1)) * v) by grind, e]
    grind

variable {κ n : Nat}

theorem mass_nil (x0 : BitVec κ) (y : BitVec n) (K) : mass x0 y K [] = K.length := by
  rw [mass, lsum_congr (g := fun _ => 1) fun k _ =>
    ind_true (p := Alive x0 y [] k) (fun _ h => absurd h List.not_mem_nil), lsum_const, Rat.mul_one]

theorem icm_planted (x0 : BitVec κ) (k : BitVec n) (W : BitVec n → Cipher κ n → Rat) :
    icm (fun E => W (E.enc x0 k ^^^ k) E) = avg fun y => cexp [planted x0 y k] (W y) := by
  have := cexp_step WF.nil ⟨true, x0, k⟩ fun a => W (a ^^^ k)
  rw [cexp_nil, expect_lazyE_fresh WF.nil rfl] at this
  refine this.trans ?_
  rw [← Reg.xor_left k, lsum_perm (perm_elems (nodup_unusedG n (used ⟨true, x0, k⟩ [])) fun a => mem_unusedG.2 List.not_mem_nil)]
  simp only [avg, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]
  congr 1
  · refine lsum_congr fun a _ => ?_
    rw [planted, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_comm]; rfl
  · show (2 : Rat) ^ n - (0 : Nat) = _
    simp; grind

theorem em_core {K : List (BitVec n)} (hK : K.Nodup) (hM : (K.length : Rat) = 3 / 4 * 2 ^ n) {p : Nat}
    (hp : 2 * ((p : Rat) + 1) < 3 / 4 * 2 ^ n) (x0 : BitVec κ) (I : BitVec n → Pr κ n (BitVec n))
    (hI : ∀ y, (I y).CallsAt x0 p) :
    icm (fun E => lsum K (fun k => ((I (E.enc x0 k ^^^ k)).given E).expect fun k' =>
      ind (E.enc x0 k' = k' ^^^ (E.enc x0 k ^^^ k))) / K.length) ≤
    min (5 * ((p : Rat) + 1) / (3 * (2 ^ n - (p + 1)))) (((p : Rat) + 1) / (3 / 4 * 2 ^ n - 2 * (p + 1))) + (p + 1) / (2 ^ n - (p + 1)) := by
  have hN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have h0 := Rat.natCast_nonneg (a := p)
  have hlt : p + 1 < 2 ^ n := Rat.natCast_lt_natCast.1 (by push_cast; grind)
  simp only [Rat.div_def _ (K.length : Rat), Rat.mul_comm _ (K.length : Rat)⁻¹]
  rw [← cexp_nil, cexp_mul_left, cexp_lsum, lsum_congr fun k _ => (cexp_nil _).trans
    (icm_planted x0 k fun y E => ((I y).given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y)), ← avg_lsum, ← avg_mul_left]
  refine avg_le fun y => ?_
  have al (k) : Alive x0 y [] k := fun _ h => absurd h List.not_mem_nil
  have h1 := lsum_mono (l := K) fun k _ => win_le (x0 := x0) (y := y) k hlt (I y) [planted x0 y k] p
    (wf_planted WF.nil (al k)) (fun e he _ _ => by rw [List.mem_singleton.1 he]; rfl) (hI y)
    (by have := List.countP_le_length (p := fun e : Ent κ n => decide (e.k = x0)) (l := [planted x0 y k])
        simp only [List.length_singleton] at this; unfold cnt; omega)
  have b1 := sum_miss (x0 := x0) (y := y) hK (affine1 (N := 2 ^ n) (p := p) (by grind)) (by omega) (I y) [] p WF.nil (hI y)
    (by simp [cnt])
  have b2 := sum_miss (x0 := x0) (y := y) hK (affine2 (M := K.length) (p := p) (by grind)) (by omega) (I y) [] p WF.nil
    (hI y) (by simp [cnt])
  simp only [ind_true (al _), Rat.one_mul, mass_nil, List.nil_append, show cnt x0 ([] : Tab κ n) = 0 from rfl] at b1 b2
  simp only [show ∀ a : Rat, 1 - a = 1 + -1 * a from fun _ => by grind, lsum_add, lsum_mul_left, lsum_const] at h1
  generalize lsum K (fun k => miss x0 y k (I y) [planted x0 y k]) = S at *
  generalize lsum K _ = V at *
  have e := Rat.mul_inv_cancel (K.length : Rat) (by grind)
  have hi := Rat.le_of_lt (Rat.inv_pos.2 (show 0 < (K.length : Rat) by grind))
  have e3 : (3 * ((2 : Rat) ^ n - (p + 1)))⁻¹ = 1 / 3 * ((2 : Rat) ^ n - (p + 1))⁻¹ := by
    rw [Rat.inv_mul_rev, Rat.mul_comm, show (3 : Rat)⁻¹ = 1 / 3 by decide +kernel]
  have e4 := Rat.mul_inv_cancel ((2 : Rat) ^ n - (p + 1)) (by grind)
  push_cast at *
  rw [show (2 : Rat) ^ n - 0 = 2 ^ n by grind] at b2
  simp only [Rat.div_def _ (_ - _), Rat.div_def _ (3 * _), e3, ← hM] at h1 ⊢
  generalize ((2 : Rat) ^ n - (p + 1))⁻¹ = w at *
  generalize ((K.length : Rat) - 2 * (p + 1))⁻¹ = c at *
  have f1 : V ≤ K.length * ((p + 1) * c + (p + 1) * w) := by grind
  have f2 : V ≤ K.length * (5 * (p + 1) * (1 / 3 * w) + (p + 1) * w) := by
    generalize (K.length : Rat) = M at *
    subst hM
    generalize (2 : Rat) ^ n = N at *
    have : N * ((N - (p + 1)) * w) = N := by rw [e4, Rat.mul_one]
    grind
  have g1 := Rat.mul_le_mul_of_nonneg_left f1 hi
  have g2 := Rat.mul_le_mul_of_nonneg_left f2 hi
  rw [← Rat.mul_assoc, Rat.mul_comm _ (K.length : Rat), e, Rat.one_mul] at g1 g2
  grind

theorem em_cast {l nx ny : Nat} (h1 : nx = l) (h2 : ny = l) (hl : 2 ≤ l) {p : Nat}
    (hp : 2 * ((p : Rat) + 1) < 3 / 4 * 2 ^ l) (x : BitVec nx) (I : BitVec ny → Pr l nx (BitVec l))
    (hI : ∀ y, (I y).CallsAt (x.setWidth _) p) :
    let F (E : Cipher l nx) (k : BitVec l) : BitVec ny := (E.enc (x.setWidth _) (k.setWidth _) ^^^ k.setWidth _).setWidth _
    icm (fun E => lsum (keyList l) (fun k => ((I (F E k)).given E).expect fun k' => ind (F E k' = F E k)) /
      (keyList l).length) ≤
    min (5 * ((p : Rat) + 1) / (3 * (2 ^ l - (p + 1)))) (((p : Rat) + 1) / (3 / 4 * 2 ^ l - 2 * (p + 1))) + (p + 1) / (2 ^ l - (p + 1)) := by
  subst h1; subst h2
  simp only [BitVec.setWidth_eq] at hI ⊢
  have := em_core (keyList_nodup hl) (keyList_length hl) hp x I hI
  have e (a b c : BitVec ny) : a = b ^^^ c ↔ a ^^^ b = c :=
    ⟨fun h => by rw [h, BitVec.xor_comm b, xor_cancel], fun h => by rw [← h, BitVec.xor_comm, xor_cancel]⟩
  simpa only [e] using this

theorem em_trans {a b c : Rat} (h : a = b) (h' : b ≤ c) : a ≤ c := h ▸ h'

theorem ow_em (C : Ctx) (β : Nat) (hs : C.P.em = true) (h1 : C.P.nx = C.P.lam) (h2 : C.P.ny = C.P.lam) (hl : 2 ≤ C.P.lam)
    (I : PK C.P → Pr C.P.lam C.P.nx C.Key) (p : Nat) (hI : ∀ pk, (I pk).CallsAt (pk.x.setWidth _) p) :
    icm (fun E => { C with owf := C.owfOf β E.enc }.advOW fun pk => (I pk).given E) ≤ C.ideal.ow (p + 1) := by
  simp only [Ctx.ideal, hs, Bool.not_true, Bool.false_eq_true, ite_false, Rat.natCast_add, Rat.natCast_ofNat]
  split
  · rename_i hp
    simp only [Ctx.advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, keyGen_eq]
    rw [← cexp_nil]
    refine em_trans (cexp_avg _ _) (avg_le fun x => Rat.le_trans ?_ (em_cast h1 h2 hl hp x (fun y => I ⟨x, y⟩) fun _ => hI _))
    rw [← cexp_nil]
    refine cexp_mono fun E _ _ => div_le_div_right' Rat.natCast_nonneg (lsum_mono fun k _ => ?_)
    simp only [Ctx.owfOf, hs, ite_true]
    refine expect_mono _ fun k' => ind_mono fun h => ?_
    simp only [Ctx.validKey, Bool.and_eq_true, beq_iff_eq, Ctx.owfOf, hs, ite_true] at h
    exact h.2
  · rw [← cexp_nil]
    refine cexp_le WF.nil fun E _ _ => ?_
    rw [Ctx.advOW, prob_eq]
    exact expect_le _ fun _ => ind_le_one _

end Faest.Ideal.Ow

namespace Faest
open Ideal.Ow

theorem idealOW : IdealOW := fun s T b I p => by
  dsimp only
  split
  · rename_i hs
    have hx : s.params.nx = s.params.lam ∧ s.params.ny = s.params.lam ∧ 2 ≤ s.params.lam := by
      replace hs : s.params.em = true := hs
      clear I T; revert hs; cases s <;> decide
    exact ow_em _ _ hs hx.1 hx.2.1 hx.2.2 I p
  · exact Ideal.Pk.ow_keys s T b (Bool.eq_false_iff.2 ‹_›) I p

end Faest
