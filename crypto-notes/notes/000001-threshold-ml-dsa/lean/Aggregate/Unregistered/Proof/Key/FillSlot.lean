import Aggregate.Inner.Proof.Unpack.Fill
import Aggregate.Inner.Proof.Unpack.Unpack
import Aggregate.Unregistered.Proof.Key.SigFull
import Aggregate.Unregistered.Proof.Key.UseCut
import Aggregate.Unregistered.Proof.Key.UseSpare
import Aggregate.Unregistered.Proof.Key.WideAll
open Aggregate.Circuit.Ring Aggregate.Iop.Decode

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Decode
open Aggregate.Circuit.Unregistered.KOk (blockL ownRows SixRows IsExpandA VK unpackK)
open Aggregate.Circuit.Unregistered.Use (Lean Blank cut lean_cut cut_ok cut_eq plane_same bits_same z_same yv_same spareIn)

namespace Aggregate.Circuit.Unregistered.Fill

def vOf (y : ℕ) : ℕ := if y = 8380416 then 261887 else y / 32
def vLow (y : ℕ) : ℕ := if 131072 ≤ vOf y then vOf y - 130816 else vOf y

def planeOf (Zv y : ℕ → ℕ → ℕ) (h : ℕ → ℕ → Bool) (π u : ℕ) : Bool :=
  if π < 100 then ranged (Zv (π / 20) u) (π % 20)
  else if π < 244 then
    let k := (π - 100) / 24
    let r := (π - 100) % 24
    if r < 16 then (vLow (y k u)).testBit r else if r < 20 then (y k u % 32).testBit (r - 15)
    else if r = 20 then (y k u % 32).testBit 0 else if r = 21 then decide (y k u = 8380416)
    else if r = 22 then h k u else (vLow (y k u)).testBit 16
  else decide (131072 ≤ vOf (y (π - 244) u))

structure Shows (L : ℕ → W) (Zv y : ℕ → ℕ → ℕ) (h : ℕ → ℕ → Bool) : Prop where
  z : ∀ m < 5, ∀ u < 256, Z L m u = Zv m u
  y : ∀ k < 6, ∀ u < 256, yv L k u = y k u
  h : ∀ k < 6, ∀ u < 256, plane L (122 + 24 * k) u = bit (h k u)
  xk : ∀ k < 6, ∀ u < 256, plane L (121 + 24 * k) u = 1 →
    plane L (120 + 24 * k) u + 2 * bits L (116 + 24 * k) 4 u = 0

theorem bit_testBit (m e : ℕ) : bit (m.testBit e) = ((m / 2 ^ e % 2 : ℕ) : ℤ) := by
  rw [← toNat_bit, Nat.toNat_testBit]

theorem pieces {t : ℕ} (h : t ≤ 8380416) : vLow t < 131072 ∧ ((t % 32 : ℕ) : ℤ) + 32 * (vLow t +
    130816 * bit (decide (131072 ≤ vOf t)) + bit (decide (t = 8380416))) = t := by
  by_cases a : t = 8380416
  · subst a; decide
  have e : vOf t = t / 32 := if_neg a
  rw [vLow, e, decide_eq_false a]
  by_cases b : 131072 ≤ t / 32
  · rw [if_pos b, decide_eq_true b, show bit true = 1 from rfl, show bit false = 0 from rfl]
    constructor <;> omega
  · rw [if_neg b, decide_eq_false b, show bit false = 0 from rfl]
    constructor <;> omega

theorem shows_of {L : ℕ → W} {Zv y : ℕ → ℕ → ℕ} {h : ℕ → ℕ → Bool}
    (hL : ∀ π < 250, ∀ u < 256, plane L π u = bit (planeOf Zv y h π u))
    (hZ : ∀ m u, Zv m u ≤ 1048182) (hy : ∀ k u, y k u ≤ 8380416) : Shows L Zv y h := by
  have row : ∀ k < 6, ∀ r < 24, ∀ u < 256, plane L (100 + 24 * k + r) u =
      bit (if r < 16 then (vLow (y k u)).testBit r else if r < 20 then (y k u % 32).testBit (r - 15)
        else if r = 20 then (y k u % 32).testBit 0 else if r = 21 then decide (y k u = 8380416)
        else if r = 22 then h k u else (vLow (y k u)).testBit 16) := fun k hk r hr u hu => by
    rw [hL _ (by omega) u hu, planeOf, if_neg (by omega), if_pos (by omega),
      show (100 + 24 * k + r - 100) / 24 = k by omega, show (100 + 24 * k + r - 100) % 24 = r by omega]
  have kp : ∀ k < 6, ∀ u < 256,
      plane L (120 + 24 * k) u + 2 * bits L (116 + 24 * k) 4 u = (y k u % 32 : ℕ) := fun k hk u hu => by
    have a := row k hk 20 (by omega) u hu
    rw [bits_of_testBit (m := y k u % 32) (s := 1) 4 fun e he => by
      rw [show 116 + 24 * k + e = 100 + 24 * k + (16 + e) by omega, row k hk _ (by omega) u hu, if_neg (by omega),
        if_pos (by omega), show 16 + e - 15 = 1 + e by omega],
      show 120 + 24 * k = 100 + 24 * k + 20 by omega, a]
    simp only [show ¬ 20 < 16 by omega, lt_irrefl, if_false, if_true, bit_testBit]
    omega
  have xp : ∀ k < 6, ∀ u < 256, plane L (121 + 24 * k) u = bit (decide (y k u = 8380416)) := fun k hk u hu => by
    rw [show 121 + 24 * k = 100 + 24 * k + 21 by omega, row k hk _ (by omega) u hu]; rfl
  refine ⟨fun m hm u hu => ?_, fun k hk u hu => ?_, fun k hk u hu => ?_, fun k hk u hu e => ?_⟩
  · have hp : ∀ e < 20, plane L (20 * m + e) u = bit (ranged (Zv m u) e) := fun e he => by
      rw [hL _ (by omega) u hu, planeOf, if_pos (by omega), show (20 * m + e) / 20 = m by omega,
        show (20 * m + e) % 20 = e by omega]
    have hb := bits_of_testBit (L := L) (π := 20 * m) (u := u) (s := 0)
      (m := if 524288 ≤ Zv m u then Zv m u - 523895 else Zv m u) 19 fun e he => by
        rw [hp e (by omega), ranged, if_neg (by omega), Nat.zero_add]
    have := hZ m u
    rw [Z, hb, hp 19 (by omega), ranged, if_pos rfl]
    by_cases hc : 524288 ≤ Zv m u
    · rw [if_pos hc, decide_eq_true hc, bit, if_pos rfl]; omega
    · rw [if_neg hc, decide_eq_false hc, bit, if_neg (by simp)]; omega
  · have lo := bits_of_testBit (L := L) (π := 100 + 24 * k) (u := u) (s := 0) (m := vLow (y k u)) 16 fun e he => by
      rw [row k hk e (by omega) u hu, if_pos he, Nat.zero_add]
    have mid : plane L (123 + 24 * k) u = bit ((vLow (y k u)).testBit 16) := by
      rw [show 123 + 24 * k = 100 + 24 * k + 23 by omega, row k hk _ (by omega) u hu]; rfl
    have top : plane L (244 + k) u = bit (decide (131072 ≤ vOf (y k u))) := by
      rw [hL _ (by omega) u hu, planeOf, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    have := hy k u
    rw [yv, kp k hk u hu, lo, mid, top, xp k hk u hu, bit_testBit]
    have := pieces this
    omega
  · rw [show 122 + 24 * k = 100 + 24 * k + 22 by omega, row k hk _ (by omega) u hu]; rfl
  · rw [xp k hk u hu, bit] at e
    rw [kp k hk u hu, of_decide_eq_true (by_contra fun g => by rw [if_neg g] at e; omega : decide (y k u = 8380416) = true)]
    rfl

theorem Shows.same {L L' : ℕ → W} {Zv y h} (g : Shows L Zv y h)
    (e : ∀ π < 250, ∀ u < 256, plane L' π u = plane L π u) : Shows L' Zv y h :=
  ⟨fun m hm u hu => (z_same (fun π a => e π (by omega) u hu) hm).trans (g.z m hm u hu),
    fun k hk u hu => (yv_same (fun π _ a => e π a u hu) hk).trans (g.y k hk u hu),
    fun k hk u hu => (e _ (by omega) u hu).trans (g.h k hk u hu), fun k hk u hu a => by
      rw [e _ (by omega) u hu] at a
      rw [e _ (by omega) u hu, bits_same fun i hi => e _ (by omega) u hu]
      exact g.xk k hk u hu a⟩

theorem agrees_of {z : ℕ → W} {w : Fin 6 → Poly}
    (h : ∀ (k : Fin 6) (n : Fin 256), yv (blk z) k n ≡ 32 * w k n - 1 [ZMOD q]) : Agrees z w := by
  intro k n
  have h1 := bits_range (blk z) (100 + 24 * k) 16 n
  have h2 := plane_range (blk z) (123 + 24 * k) n
  have h3 := plane_range (blk z) (244 + k) n
  refine ⟨bits (blk z) (100 + 24 * k) 16 n + 2 ^ 16 * plane (blk z) (123 + 24 * k) n +
    130816 * plane (blk z) (244 + k) n, by omega, by unfold γ2; omega, ?_⟩
  rw [kP_eq z n.2, ← plane_x z n.2]
  have := ((h k n).add_right 1).symm
  unfold yv at this
  convert this using 1
  ring

theorem six_of {eA} (hA : IsExpandA eA) {pk mu : List Octet} {z : ℕ → W} (hpk : pk.length = 1952)
    (hmu : mu.length = 64) (hz : fullCirc.check z) (hH : Holds (rowOf pk mu) z) {zz : Fin 5 → Poly} {c : Poly}
    (h1 : ∀ (m : Fin 5) (n : Fin 256), Z (blockL z) m n - 524091 = zz m n)
    (h2 : ∀ n : Fin 256, plane (blockL z) 250 n - plane (blockL z) 251 n = c n)
    (h3 : ∀ (k : Fin 6) (n : Fin 256),
      yv (blockL z) k n ≡ 32 * line9 (eA (pkDecode pk).1) zz c (pkDecode pk).2 k n - 1 [ZMOD q]) :
    SixRows (ownRows z) (blockL z) := by
  obtain ⟨hx, ht, -⟩ := wide_sound pk mu z hpk hmu hz hH
  refine ⟨fun k => Iop.Decode.coef (line9 (eA (pkDecode pk).1) zz c (pkDecode pk).2 (Fin.ofNat 6 k)), fun k hk u hu => ?_⟩
  lift k to Fin 6 using hk
  lift u to Fin 256 using hu
  beta_reduce
  rw [Fin.ofNat_val_eq_self, coef_val]
  refine ⟨h3 k u, ?_⟩
  have e1 : ∑ m ∈ range 5, mulX 256 (ownRows z (5 * k + m)) (fun n => Z (blockL z) m n - 524091) u =
      ∑ m, Hint.nmul (rep (intt (eA (pkDecode pk).1 k m))) (zz m) u := by
    rw [sum_range]
    refine sum_congr rfl fun m _ => ?_
    have hk := k.2
    have hm := m.2
    obtain ⟨n, -, hn⟩ := hx k hk m hm
    have e : eA (pkDecode pk).1 k m = fun u : Fin 256 => ((aCoef z k m u : ℕ) : Ring.F) := by
      funext u
      rw [hA _ k m _ n hn u, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    rw [← mulX_coef, ownRows, if_pos (by omega), show (5 * k + m : ℕ) / 5 = k by omega,
      show (5 * k + m : ℕ) % 5 = m by omega, e]
    exact mulX_congr u.2 (fun _ _ => rfl) fun x hx => by rw [Iop.Decode.coef, dif_pos hx]; exact h1 m ⟨x, hx⟩
  have e2 : mulX 256 (ownRows z (30 + k)) (fun n => plane (blockL z) 250 n + (q - 1) * plane (blockL z) 251 n) u ≡
      -Hint.nmul c (fun j => 2 ^ d * (pkDecode pk).2 k j) u [ZMOD q] := by
    rw [← mulX_coef, mulX_comm u.2 (Iop.Decode.coef c), ← mulX_neg_left]
    refine mulX_modEq u.2 (fun x hx => ?_) fun x hx => ?_
    · rw [ownRows, if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [Iop.Decode.coef, dif_pos hx, d, ← ht k ⟨x, hx⟩, neg_mul]
      rfl
    · simp only [Iop.Decode.coef, dif_pos hx, ← h2 ⟨x, hx⟩]
      exact Int.modEq_iff_dvd.2 ⟨-plane (blockL z) 251 x, by ring⟩
  rw [e1]
  refine (Int.ModEq.sub_right _ (e2.add_left _)).trans (Int.modEq_iff_dvd.2 ?_)
  have := line9_coeff (eA (pkDecode pk).1) zz c (pkDecode pk).2 k u
  convert this using 1
  ring

theorem unpack_of (eA) (pk mu : List Octet) (z : ℕ → W) {zz : Fin 5 → Poly} {c : Poly} {h : Hint}
    (h1 : ∀ (m : Fin 5) (n : Fin 256), Z (blk z) m n - 524091 = zz m n)
    (h2 : ∀ n : Fin 256, plane (blk z) 250 n - plane (blk z) 251 n = c n) (h3 : hB z = h) :
    unpackK eA pk mu (ofParts (digit (blk z))) = sigEncode (Shake.shake256 (bytesToBits (mu ++ w1Encode fun k n =>
      useHint (h k n) (line9 (eA (pkDecode pk).1) zz c (pkDecode pk).2 k n))) 48) zz h := by
  have hz1 : ∀ (m : Fin 5) (n : Fin 256), part (ofParts (digit (blk z))) m n +
      1024 * part (ofParts (digit (blk z))) (5 + m) n - 524091 = zz m n := by
    intro m n
    have := m.2
    rw [← h1, part_ofParts _ (by omega), part_ofParts _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hz2 : ∀ n : Fin 256, part (ofParts (digit (blk z))) 10 n = hc (blk z) n :=
    fun n => part_ofParts _ (by omega) _
  simp only [unpackK, hz1, hz2, (hc_bits z _).1, (hc_bits z _).2.1, (hc_bits z _).2.2, h3, ← plane_pos, ← plane_neg, h2]

theorem vote_slot {eA} (hA : IsExpandA eA) {pk mu σ : List Octet} (hV : VK eA pk mu σ) :
    ∃ z, Lean z ∧ fullCirc.check z ∧ SixRows (ownRows z) (blockL z) ∧ Holds (rowOf pk mu) z ∧
      unpackK eA pk mu (ofParts (digit (blockL z))) = σ := by
  obtain ⟨hpk, hmu, hσ, cap, h, c, hh, hsib, hz, hct⟩ := hV
  obtain ⟨⟨-, -, hw⟩, enc⟩ := (sigDecode_eq_iff σ hσ (sigDecode σ).1 (sigDecode σ).2.1 h).1 (by rw [← hh])
  generalize (sigDecode σ).1 = ct at *
  generalize (sigDecode σ).2.1 = zz at *
  set w := line9 (eA (pkDecode pk).1) zz c (pkDecode pk).2 with hwd
  have hb : γ1 - β = 524092 := by decide
  let Zv (m u : ℕ) : ℕ := (zz (Fin.ofNat 5 m) (Fin.ofNat 256 u) + 524091).toNat
  let y (k u : ℕ) : ℕ := ((32 * w (Fin.ofNat 6 k) (Fin.ofNat 256 u) - 1) % q).toNat
  let hh (k u : ℕ) : Bool := h (Fin.ofNat 6 k) (Fin.ofNat 256 u)
  obtain ⟨L, hL⟩ := exists_planes (planeOf Zv y hh)
  have s0 : Shows L Zv y hh := shows_of (fun π _ => hL π)
    (fun m u => by have := abs_lt.1 (hz (Fin.ofNat 5 m) (Fin.ofNat 256 u)); simp only [Zv]; omega)
    fun k u => by simp only [y, q]; omega
  have reads : ∀ {z : ℕ → W}, Shows (blk z) Zv y hh →
      (∀ (m : Fin 5) (n : Fin 256), Z (blk z) m n - 524091 = zz m n) ∧
      (∀ (k : Fin 6) (n : Fin 256), yv (blk z) k n ≡ 32 * w k n - 1 [ZMOD q]) ∧ hB z = h := fun s => by
    refine ⟨fun m n => ?_, fun k n => ?_, funext fun k => funext fun n => bit_inj ?_⟩
    · have := abs_lt.1 (hz m n)
      rw [s.z m m.2 n n.2]
      simp only [Zv, Fin.ofNat_val_eq_self]
      omega
    · rw [s.y k k.2 n n.2]
      simp only [y, Fin.ofNat_val_eq_self]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      exact Int.mod_modEq _ _
    · rw [← plane_h, s.h k k.2 n n.2]
      simp only [hh, Fin.ofNat_val_eq_self]
  let z0 (j : ℕ) : W := if j < 8176 then L (j - 7168) else Shake.laneOf mu (j - 8176)
  have s1 : Shows (blk z0) Zv y hh := s0.same fun π a u hu => by
    rw [plane, plane, blk]
    simp only [z0]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have m0 : muIn z0 = mu := by
    rw [muIn, wbytes]
    conv_rhs => rw [← Wide.mu_bytes mu hmu]
    refine Shake.lanesBytes_congr fun i hi => ?_
    simp only [z0]
    rw [if_neg (by omega), show 28 * 256 + 16 * 63 + i - 8176 = i by omega]
  obtain ⟨zs, g1, g2⟩ := sig_complete z0 ⟨fun k n hk hn e => by
      have := s1.xk k hk n hn (by rw [plane_x z0 hn, e]; rfl)
      rw [← kP_eq z0 hn] at this
      exact_mod_cast this,
    by rw [(reads s1).2.2]; exact hw, w, c, agrees_of (reads s1).2.1, by rw [(reads s1).2.2, m0, ← hct]; exact hsib⟩
  have s2 : Shows (blk zs) Zv y hh := s1.same fun π a u hu => by
    rw [plane, plane, blk, blk, g2 _ _ (by omega) (by omega) (by omega)]
  have m1 : muIn zs = mu := by
    rw [← m0, muIn, muIn, wbytes, wbytes]
    exact Shake.lanesBytes_congr fun i hi => BitVec.eq_of_getLsbD_eq fun s _ =>
      g2 _ s (by omega) (by omega) (by omega)
  have means := sig_sound zs g1
  have masks : ∀ n : Fin 256, plane (blk zs) 250 n - plane (blk zs) 251 n = c n := fun n => by
    obtain ⟨c', e, hm⟩ := means.sib
    rw [means.ct w (agrees_of (reads s2).2.1), (reads s2).2.2, m1, ← hct, hsib] at e
    obtain rfl := Option.some.inj e
    have := sibFips_ternary Shake.shake256 ct n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [plane_pos, plane_neg, (hm n).1, (hm n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  obtain ⟨z, k1, k2, k3⟩ := KOkWit.slot_with pk hpk cap zs g1
  rw [m1] at k2
  obtain ⟨d1, -, d2, d3, -⟩ := cut_ok z
  have keep : ∀ π < 256, ∀ u < 256, plane (blockL (cut z)) π u = plane (blk zs) π u := fun π a u hu => by
    rw [plane_same d3 a hu, blockL, k3]
  obtain ⟨r1, r2, r3⟩ := reads (z := cut z ∘ sigWord) (s2.same fun π a => keep π (by omega))
  have r4 : ∀ n : Fin 256, plane (blockL (cut z)) 250 n - plane (blockL (cut z)) 251 n = c n := fun n => by
    rw [keep _ (by omega) n n.2, keep _ (by omega) n n.2, masks]
  exact ⟨cut z, lean_cut z, d1.2 k1, six_of hA hpk hmu (d1.2 k1) ((d2 _).2 k2) r1 r4 r2, (d2 _).2 k2,
    (unpack_of eA pk mu _ r1 r4 r3).trans (by rw [← hwd, ← hct, ← enc])⟩

theorem spare_keeps (L : ℕ → W) : ∃ z, Lean z ∧ fullCirc.check z ∧ Blank z ∧
    (∀ u < 256, ∀ k < 6, yv (blockL z) k u = 8380416) ∧ ∀ x < 400, blockL z x = L x := by
  obtain ⟨zs, h1, h2⟩ := sig_complete _ (Use.spare_inputs L)
  obtain ⟨z, g1, g2, g3⟩ := Use.blank_with zs h1 fun i hi => BitVec.eq_of_getLsbD_eq fun s _ => by
    rw [h2 _ s (by omega) (by omega) (by omega), Use.spare_mu L i hi]
  obtain ⟨d1, -, -, d3, -⟩ := cut_ok z
  have ha := fun a h => cut_eq z (Use.addr_committed (Use.addr_lt a h))
  refine ⟨cut z, lean_cut z, d1.2 g1, ⟨fun a h => ?_, fun p h => ?_⟩, fun u hu k hk => ?_, fun x hx => ?_⟩
  · rw [ha a (List.mem_append_left _ (List.mem_append_left _ h)), g2.1 a h]
  · rw [ha p.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))),
      ha p.2 (List.mem_append_right _ (List.mem_map_of_mem h)), g2.2 p h]
  · rw [← Iop.Inner.FrontProof.spare_y k hk u hu]
    refine yv_same (fun π h h' => ?_) hk
    rw [plane_same d3 (by omega) hu, blockL, g3, plane, plane, blk, blk, h2 _ _ (by omega) (by omega) (by omega),
      spareIn, if_neg (by omega)]
  · rw [d3 x (by omega), blockL, g3, blk]
    refine BitVec.eq_of_getLsbD_eq fun s _ => ?_
    rw [h2 _ s (by omega) (by omega) (by omega), spareIn, if_pos (by omega), Nat.add_sub_cancel_left]

end Aggregate.Circuit.Unregistered.Fill
