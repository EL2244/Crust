import Aggregate.Inner.Proof.RingCheckBase.Wit
import Aggregate.Unregistered.Proof.Key.Sig
import Aggregate.Unregistered.Proof.Key.UseHash
import Aggregate.Unregistered.Proof.Key.WideKeyA
import Aggregate.Unregistered.Proof.KeyTable.OkWit
import Aggregate.Unregistered.Statement.Key.SigFull
import Aggregate.Unregistered.Statement.Key.Use
open Aggregate.Iop.Decode

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Decode
open Aggregate.Circuit.Unregistered.KOk (blockL ownRows SixRows)
open Aggregate.Iop.Inner.FrontProof (spare spare_y)

namespace Aggregate.Circuit.Unregistered.Use

open Aggregate.Circuit.Unregistered.Wide

section Planes
variable {L L' : ℕ → W} {u : ℕ}

theorem bits_same {π n : ℕ} (h : ∀ e < n, plane L (π + e) u = plane L' (π + e) u) : bits L π n u = bits L' π n u :=
  sum_congr rfl fun e he => by rw [h e (mem_range.1 he)]

theorem z_same (h : ∀ π < 100, plane L π u = plane L' π u) {m : ℕ} (hm : m < 5) : Z L m u = Z L' m u := by
  rw [Z, Z, bits_same fun e he => h _ (by omega), h _ (by omega)]

theorem c_same (h : ∀ π < 100, plane L π u = plane L' π u) :
    Iop.Decode.c1 L u = Iop.Decode.c1 L' u ∧ Iop.Decode.c2 L u = Iop.Decode.c2 L' u := by
  simp only [Iop.Decode.c1, Iop.Decode.c2, loD, hiD, z_same h (show 1 < 5 by omega), z_same h (show 2 < 5 by omega),
    z_same h (show 3 < 5 by omega), z_same h (show 4 < 5 by omega)]
  rw [bits_same (π := 20 * 0) fun e he => h _ (by omega), bits_same (π := 20 * 0 + 10) fun e he => h _ (by omega),
    h _ (by omega)]
  exact ⟨rfl, rfl⟩

theorem yv_same (h : ∀ π, 100 ≤ π → π < 250 → plane L π u = plane L' π u) {k : ℕ} (hk : k < 6) :
    yv L k u = yv L' k u := by
  rw [yv, yv, bits_same (π := 116 + 24 * k) fun e he => h _ (by omega) (by omega),
    bits_same (π := 100 + 24 * k) fun e he => h _ (by omega) (by omega), h (120 + 24 * k) (by omega) (by omega),
    h (123 + 24 * k) (by omega) (by omega), h (244 + k) (by omega) (by omega), h (121 + 24 * k) (by omega) (by omega)]

theorem plane_same (h : ∀ x < 1024, L x = L' x) {π : ℕ} (hπ : π < 256) (hu : u < 256) : plane L π u = plane L' π u := by
  rw [plane, plane, h _ (by omega)]

end Planes

def Lean (z : ℕ → W) : Prop := ∀ j, ¬ Committed j → z j = 0

theorem lean_cut (z : ℕ → W) : Lean (cut z) := fun _ h => if_neg h

def spareIn (L : ℕ → W) (j : ℕ) : W := if j < 7568 then L (j - 7168) else spare j

theorem spare_jm : ∀ g < 96, spare (jw g) = 0 ∧ spare (mw g) = 0xAAAAAAAAAAAAAAAA := by decide +kernel

theorem nib_ten : ∀ e : Fin 16, nib (0xAAAAAAAAAAAAAAAA : W) e = ⟨false, true, false, true⟩ ∧
    nib (0 : W) e = ⟨false, false, false, false⟩ := by decide +kernel

theorem spare_nibs (L : ℕ → W) (k n : ℕ) (hk : k < 6) (hn : n < 256) :
    jN (spareIn L) k n = ⟨false, false, false, false⟩ ∧ mN (spareIn L) k n = ⟨false, true, false, true⟩ := by
  obtain ⟨h1, h2⟩ := spare_jm (16 * k + n / 16) (by omega)
  unfold jN mN spareIn
  rw [if_neg (by unfold jw; rw [Sig.lb_eq]; omega), if_neg (by unfold mw; rw [Sig.lb_eq]; omega), h1, h2]
  exact ⟨(nib_ten _).2, (nib_ten _).1⟩

theorem spare_mu (L : ℕ → W) (i : ℕ) (hi : i < 8) : spareIn L (28 * 256 + 16 * 63 + i) = 0 := by
  unfold spareIn
  rw [if_neg (by omega)]
  interval_cases i <;> rfl

theorem w1_zero : w1Encode (fun _ _ => 0) = List.replicate 768 0 := by
  refine List.eq_replicate_iff.2 ⟨w1Encode_length _, fun b hb => ?_⟩
  rw [w1Encode] at hb
  obtain ⟨i, -, hb⟩ := List.mem_flatMap.1 hb
  have hl : ((List.finRange 256).flatMap fun _ => integerToBits (0 : ℤ).toNat (bitlen 15)).length = 128 * 8 := by
    decide +kernel
  rw [simpleBitPack, bitsToBytes_eq _ _ hl] at hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
  rw [KOkWit.number_zero _ fun x hx => ?_]
  · rfl
  · obtain ⟨_, -, hx⟩ := List.mem_flatMap.1 (KOkWit.mem_slice hx)
    exact (by decide : ∀ x ∈ integerToBits (0 : ℤ).toNat (bitlen 15), x = false) x hx

theorem spare_inputs (L : ℕ → W) : SigInputs (spareIn L) := by
  have hk : ∀ k n, k < 6 → n < 256 → kP (spareIn L) k n = 0 := fun k n hk hn => by
    rw [kP, (spare_nibs L k n hk hn).1, (spare_nibs L k n hk hn).2]; rfl
  have hh : hB (spareIn L) = fun _ _ => false := by
    funext k n
    rw [hB, (spare_nibs L k n k.isLt n.isLt).2]
  have hm : muIn (spareIn L) = List.replicate 64 0 := by
    rw [muIn, wbytes, Shake.lanesBytes_congr (g := fun _ => 0) fun i hi => spare_mu L i hi]
    decide +kernel
  obtain ⟨c, hc⟩ := sib_zero
  refine ⟨fun k n h1 h2 _ => hk k n h1 h2, ?_, fun _ _ => 0, c, fun k n => ⟨261887, by norm_num, by decide, ?_⟩, ?_⟩
  · rw [hh]; simp [weight]
  · rw [hk k n k.isLt n.isLt, xB, (spare_nibs L k n k.isLt n.isLt).2]
    beta_reduce
    decide
  · rw [hh, hm, show (fun (_ : Fin 6) (_ : Fin 256) => useHint false 0) = fun _ _ => 0 from
      funext₂ fun _ _ => by decide +kernel, w1_zero,
      ← List.replicate_add]
    exact hc

theorem solve_zero (f : ℕ → W) (hp : ∀ a ∈ pubAt, f (wordAt a) = 0) :
    ∃ S : ℕ → ℕ → W, ∀ b < 30, (∀ j, ¬ Written j → S b j = f (blockWord b j)) ∧ blockCirc.check (S b) := by
  have h : ∀ b, ∃ s : ℕ → W, b < 30 → (∀ j, ¬ Written j → s j = f (blockWord b j)) ∧ blockCirc.check s := by
    intro b
    by_cases h30 : b < 30
    · have hw : ∀ t < 8, (f ∘ blockWord b) (word 30 (120 + t)) = 0 := fun t ht => by
        rw [Function.comp_apply, blockWord_30 b _ (by omega), ← Nat.add_assoc]
        exact hp _ ((mem_pubAt _).2 (Or.inl ⟨b, h30, t, ht, rfl⟩))
      have hr : rhoB (f ∘ blockWord b) = rho0 := by
        rw [rhoB, wbytes, Shake.lanesBytes_congr (g := fun _ => 0) fun i hi => hw i (by omega)]
        decide +kernel
      obtain ⟨a, n, hn, h⟩ := fits_of_test 0 0 fits00
      rw [← hr] at h
      obtain ⟨s, hs⟩ := block_all.2.2 _ 0 0 a n ⟨by omega, by omega, by rw [hw 4 (by omega)]; rfl⟩ h hn
      exact ⟨s, fun _ => hs⟩
    · exact ⟨f, fun h => absurd h h30⟩
  choose S hS using h
  exact ⟨S, hS⟩

def copiesOf (S : ℕ → ℕ → W) (w : ℕ) : W := if IsCopy w then withCopies (fun _ => 0) S w else 0

def Blank (z : ℕ → W) : Prop := (∀ a ∈ pubAt, z (wordAt a) = 0) ∧ ∀ p ∈ copies, z (wordAt p.1) = z (wordAt p.2)

theorem blank_with (zs : ℕ → W) (hzs : sigCirc.check zs) (hmu : ∀ i < 8, zs (28 * 256 + 16 * 63 + i) = 0) :
    ∃ z, fullCirc.check z ∧ Blank z ∧ z ∘ sigWord = zs := by
  obtain ⟨S, hS⟩ := solve_zero (fun _ => 0) fun _ _ => rfl
  have hp : ∀ a ∈ pubAt, copiesOf S (wordAt a) = 0 := fun a ha => if_neg (pub_not_copy a ha)
  obtain ⟨S', hS'⟩ := solve_zero (copiesOf S) hp
  let T : ℕ → ℕ → W := fun b => if b % 8 < 6 then S' b else S b
  have hT : ∀ b < 30, (∀ j, ¬ Written j → T b j = copiesOf S (blockWord b j)) ∧ blockCirc.check (T b) := by
    intro b h30
    by_cases h6 : b % 8 < 6
    · simp only [T, if_pos h6]; exact hS' b h30
    · simp only [T, if_neg h6]
      exact ⟨fun j hj => by
        rw [(hS b h30).1 j hj, copiesOf, if_neg (by unfold IsCopy blockWord; omega)], (hS b h30).2⟩
  have hz : ∀ b < 30, ∀ j, joined T zs (blockWord b j) = T b j := fun b h30 j => congrFun (joined_block T zs b h30) j
  have hkeep : ∀ b < 30, ∀ j, ¬ Written j → joined T zs (blockWord b j) = copiesOf S (blockWord b j) :=
    fun b h30 j hj => (hz b h30 j).trans ((hT b h30).1 j hj)
  refine ⟨joined T zs, (full_iff _).2 ⟨fun b h30 => ?_, ?_⟩, ⟨fun a ha => ?_, fun p hp => ?_⟩, joined_sig T zs⟩
  · rw [joined_block T zs b h30]; exact (hT b h30).2
  · rw [joined_sig]; exact hzs
  · rcases (mem_pubAt a).1 ha with ⟨b, h30, t, ht, rfl⟩ | ⟨k, hk6, y, hy, t, ht, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [← hp _ ha, Nat.add_assoc, ← blockWord_30 b _ (by omega)]
      exact hkeep b h30 _ (not_written_30 _ (by omega) (by omega))
    · rw [← hp _ ha, ← blockWord_31 k y _ (by omega)]
      exact hkeep _ (by omega) _ (not_written_31 _ (by omega))
    · rw [← sigWord_mu i hi, ← hmu i hi]
      exact congrFun (joined_sig T zs) _
  · obtain ⟨k, hk6, y, hy, e, he, rfl⟩ := (mem_copies p).1 hp
    have h30 : 6 + k % 2 + 8 * (k / 2) < 30 := by omega
    have h6 : ¬ (6 + k % 2 + 8 * (k / 2)) % 8 < 6 := by omega
    have h0 : IsCopy (wordAt (lane31 k y (96 + e))) := by unfold IsCopy wordAt lane31; omega
    show joined T zs (wordAt (lane31 k y (96 + e))) = joined T zs (wordAt (lane31 (6 + k % 2) (k / 2) (y + 4 * e)))
    rw [← blockWord_31 (6 + k % 2) (k / 2) _ (by omega), hz _ h30, ← blockWord_31 k y _ (by omega),
      hkeep _ (by omega) _ (not_written_31 _ (by omega)), blockWord_31 k y _ (by omega), copiesOf, if_pos h0,
      withCopies_copy _ S k y e hk6 hy he]
    simp only [T, if_neg h6]

end Aggregate.Circuit.Unregistered.Use
