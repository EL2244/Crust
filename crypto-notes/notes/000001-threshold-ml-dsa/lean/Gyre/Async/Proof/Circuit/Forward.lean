import Gyre.Async.Proof.Circuit.ForwardCoord
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit.Accepted
open Classical Finset

variable {A : Arith.Mat} {s1 lam xi : Vec 5 Fq} {s2 d lam' t : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {c : Fin 256 → Fq} {v : View}

structure Facts (A : Arith.Mat) (s2 t lam' : Vec 6 Fq) (lam xi y z : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (c : Fin 256 → Fq)
    (v : View) : Prop where
  read : (fun i => (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - lam i) = z
  short : infNorm z < 524288 - 196
  psi : ∀ i, 8 * ((z i).valMinAbs + (lam i).valMinAbs + 523776) + ((lowOf xi i).val : ℤ) = (v.2.1 i).val
  same : A.app z - Arith.scale c t = A.app y - Arith.scale c s2
  nonce : ∀ k, highBits (A.app y k) = v.1 k
  high : ∀ k, highBits ((A.app y - Arith.scale c s2) k) = v.1 k
  small : ∀ k, |lowBits ((A.app y - Arith.scale c s2) k)| < 261888 - 196
  psi' : ∀ k, 16 * (lowBits ((A.app y - Arith.scale c s2) k) + lam' k + 261880) + ((u k).val : Fq) - ((v.1 k).val : Fq)
    = v.2.2 k
  carry : infNorm (Arith.scale c (low t)) < 261888
  few : #{k | highBits ((A.app y - Arith.scale c s2) k + Arith.scale c (low t) k) ≠ v.1 k} ≤ 55

theorem z_facts (h1 : infNorm (Arith.scale c s1) ≤ 196) (hl : Within lam (-288) 287) (hv : v.2.1 = xi + 8 • Arith.scale c s1)
    (ok : accepts t c v) (i : Fin (5 * 256)) : ∃ a : ℤ, -523868 ≤ a ∧ a ≤ 523868 ∧ (yOf xi - lam + Arith.scale c s1) i = a ∧
    8 * (a + (lam i).valMinAbs + 523776) + ((lowOf xi i).val : ℤ) = (v.2.1 i).val := by
  obtain ⟨l, l0, l1, hli⟩ := hl i
  obtain ⟨hz, h8⟩ := z_val (lam := lam) h1 hv ok i
  obtain ⟨lo, hi⟩ := ok.1 i
  unfold q at hi
  refine ⟨((v.2.1 i).val / 8 : ℕ) - 523776 - l, by omega, by omega, ?_, ?_⟩
  · rw [hz, hli, Int.cast_sub, Int.cast_sub, Int.cast_natCast]; rfl
  · rw [centred hli (by omega) (by omega), show (lowOf xi i).val = (xi i).val % 8 from rfl]; omega

theorem facts (happ : AppScale) (h1 : infNorm (Arith.scale c s1) ≤ 196) (h2 : infNorm (Arith.scale c s2) ≤ 196)
    (h0 : infNorm (Arith.scale c (low (A.app s1 + s2))) ≤ 49 * 4096) (hl : Within lam (-288) 287) (hl' : Within lam' (-9) 8)
    (ok : accepts (A.app s1 + s2) c (viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c)) :
    Facts A s2 (A.app s1 + s2) lam' lam xi (yOf xi - lam) (yOf xi - lam + Arith.scale c s1) u c
      (viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c) := by
  have hn := near h2 ok
  have hp : (viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c).2.1 = xi + 8 • Arith.scale c s1 := by rw [viewOf]
  have hz := z_facts h1 hl hp ok
  have hr := fun i => (z_val (lam := lam) h1 hp ok i).1
  generalize viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c = v at *
  have hw (k) : ∃ l : ℤ, -9 ≤ l ∧ l ≤ 8 ∧ lam' k = l ∧
      (A.app (yOf xi - lam) - Arith.scale c s2) k = 523776 * ((v.1 k).val : Fq) + ((vOf v k - l : ℤ) : Fq) := by
    obtain ⟨l, l0, l1, hlk⟩ := hl' k
    exact ⟨l, l0, l1, hlk, by push_cast; linear_combination (hn k).2 - hlk⟩
  have hv (k) : -261683 ≤ vOf v k ∧ vOf v k ≤ 261682 := ok.2.1 k
  refine ⟨funext fun i => (hr i).symm, ?_, fun i => ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
    h0.trans_lt (by norm_num), le_trans (card_le_card fun k hk => ?_) ok.2.2⟩
  · refine (Signs.norm_of_int (B := 523868) fun i => ?_).trans_lt (by norm_num)
    obtain ⟨a, a0, a1, ha, -⟩ := hz i
    exact ⟨a, a0, a1, ha⟩
  · obtain ⟨a, a0, a1, ha, h⟩ := hz i
    rwa [centred ha (by omega) (by omega)]
  · rw [app_add, happ, scale_add]; abel
  · obtain ⟨l, l0, l1, -, h⟩ := hw k
    obtain ⟨s, s0, s1', hs⟩ := Signs.short_int h2 k
    have := hv k
    refine high_of (e := vOf v k - l + s) ?_ (by omega) (by omega)
    rw [Pi.sub_apply] at h
    rw [Int.cast_add]; linear_combination h + hs
  · obtain ⟨l, l0, l1, -, h⟩ := hw k
    have := hv k
    exact high_of h (by omega) (by omega)
  · obtain ⟨l, l0, l1, -, h⟩ := hw k
    have := hv k
    rw [low_of h (by omega) (by omega), abs_lt]; omega
  · obtain ⟨l, l0, l1, hlk, h⟩ := hw k
    have := hv k
    rw [low_of h (by omega) (by omega), (hn k).1, hlk]; push_cast; ring
  · obtain ⟨l, l0, l1, -, h⟩ := hw k
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, by_contra fun no => hk.2 ?_⟩
    change ¬ (261888 < vOf v k + 9 + _ ∨ vOf v k - 8 + _ ≤ -261888) at no
    beta_reduce at no
    refine high_of (e := vOf v k - l + (Arith.scale c (low (A.app s1 + s2)) k).valMinAbs) ?_ (by omega) (by omega)
    rw [Int.cast_add, ZMod.coe_valMinAbs, h, add_assoc]

end Gyre.Async.Circuit.Accepted
