import MoulinUnaided.Proof.Whole.Flat.OneNum
import MoulinUnaided.Whole.Consistent
open MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.KeyPairs
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming four bottom HitAt swapped)
open Common.Gains (quantum)
open _root_.Common (Gains)
open MoulinUnaided.Whole.Parts.Layouts.Wide (floor_le ratio_le tail_le)
open MoulinUnaided.Whole.Parts.Wide (small_terms cover_le)
open MoulinUnaided.Whole.Committees.Solvers.Wide (root_le)
open MoulinUnaided.Whole.Setting (hidden_front own_le)
open MoulinUnaided.Whole.Lines.KeyPairs (spare)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {n d h M : ℕ} {G : Box.Setup} {l : Places} {k : Kit G} {last : Unit → State G → X Bool}
attribute [local irreducible] Layer.run Game.chance
section
variable (last) (L : Unit → Prog (Lines.Ask G) (Committees.OneWorld.Reply G) (Unit × List ℕ)) (D : Finset (Fin 256))
def tested (nb : ℕ) : ℝ := ∑ c ∈ D, learning 64 LatticeCommit.p 6 142 ((bottom D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (spare last))
  (rules G nb) (HitAt (rules G nb) veils c) (swapped D c)).run L)
theorem tested_nonneg (nb) : 0 ≤ tested last L D nb := sum_nonneg fun _ _ => abs_nonneg _
attribute [local irreducible] learning in
theorem four_le (hn : n + d + h ≤ 2 ^ 258) (hM : M ≤ 2 ^ 76) (ho : own k M ≤ 2 ^ 90) (hb : k.nb ≤ 2 ^ 64) (hc : G.coins ≤ 2 ^ 30) :
    let f := four D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (spare last)) (rules G k.nb) veils L (1 / Moulin.P ^ 3)
      (split (quantum n d h) M k) (48 * M + 300)
    tested last L D k.nb ≤ f ∧ f ≤ tested last L D k.nb + 1 / 2 ^ 93 := by
  obtain ⟨a0, a1, a2, a3⟩ := fresh_le hn hM ho (j := 48 * M + 300 + 2) (by omega) G.coins
  have hb : (k.nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have hc : (G.coins : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hc
  generalize hE : (split (quantum n d h) M k).freshE 1 (48 * M + 300 + 2) G.coins (1 / 2 ^ 512) = E at a0 a1 a2 a3
  intro f
  have e : f = tested last L D k.nb + 256 / 2 ^ 431 +
      256 * (√(G.coins * (1 / Moulin.P ^ 3) + k.nb / 2 ^ 257 + G.coins ^ 2 / 2 ^ 512 + E) + √E) ^ 2 := by
    rw [← a3, ← a2, ← hE]; rfl
  have a4 : E ≤ (1 / 2 ^ 110) ^ 2 := a1.trans ((div_le_div_of_nonneg_right hc (by positivity)).trans (by norm_num))
  have a5 : √E ≤ 1 / 2 ^ 110 := sqrt_le_iff.2 ⟨by positivity, a4⟩
  have a6 : √(G.coins * (1 / Moulin.P ^ 3) + k.nb / 2 ^ 257 + G.coins ^ 2 / 2 ^ 512 + E) ≤ 0.7 / 2 ^ 50 := by
    refine sqrt_le_iff.2 ⟨by positivity, le_trans (b := 2 ^ 30 * (1 / (Moulin.P : ℝ) ^ 3) + 2 ^ 64 / 2 ^ 257 + (2 ^ 30) ^ 2 / 2 ^ 512 +
      (1 / 2 ^ 110) ^ 2) (by gcongr) ?_⟩
    rw [show ((Moulin.P : ℕ) : ℝ) ^ 3 = 4473015916374495204181341739233727610881 by norm_num [Moulin.P]]; norm_num
  simp only [e, add_assoc, le_add_iff_nonneg_right, add_le_add_iff_left]
  refine ⟨by positivity, le_trans (b := 256 / 2 ^ 431 + 256 * (0.7 / 2 ^ 50 + 1 / 2 ^ 110) ^ 2) ?_ (by norm_num)⟩
  simp only [← add_assoc]
  gcongr
end
variable (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (B : Player l k last) (x i : Fin 128)
attribute [local irreducible] four in
theorem side_le (hn : n + d + h ≤ 2 ^ 258) (hM : M ≤ 2 ^ 76) (hb : k.nb ≤ 2 ^ 64) (ho : own k M ≤ 2 ^ 90) (hc : G.coins ≤ 2 ^ 30)
    (w0 : 0 ≤ swapping (eng G) k.nb) (w1 : swapping (eng G) k.nb ≤ 1 / 2 ^ 150) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ named idle B x i ∧ 1.000001 * KeyPairs.side l k.nb last idle (hashless B) x i (split (quantum n d h) M k) (48 * M + 300) y ≤
      0.743 / 2 ^ 66 + 1.001 * (y + 1 / 2 ^ 93) + 1.001 * named idle B x i := by
  let K := ProtocolLayer.bound false (spare last)
  let J := Relaxed.coordinated (SeedLayer.pulled K Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G); let ρ := rules G k.nb
  let L := KeyPairs.lined l k.nb last idle (hashless B) x i; let C := KeyPairs.coinless l k.nb last idle (hashless B) x i
  let P := trapdoorTerm (but x) sidOf (fun no => (recOf no).run) K ρ L
  have ln (a b c e D) : 0 ≤ learning a b c e D := abs_nonneg _
  have P0 : 0 ≤ P := add_nonneg (add_nonneg (sum_nonneg fun _ _ => ln ..) (by positivity))
      (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => ln ..) (by positivity))
  have W0 : 0 ≤ trapdoorTerms ν ρ J C - 128 * ν.cover.card / 2 ^ 294 := (sum_nonneg fun _ _ => ln ..).trans_eq (add_sub_cancel_right _ _).symm
  have H0 : 0 ≤ hidingTerms ν ρ J C - k.nb * 2 ^ (-135 : ℝ) :=
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (ln ..) (sum_nonneg fun _ _ => ln ..))
      (ln ..)) (ln ..)).trans_eq (add_sub_cancel_right _ _).symm
  have T0 := tested_nonneg last L (but x) k.nb
  obtain ⟨g0, g1⟩ := four_le last L (but x) hn hM ho hb hc
  have nm : named idle B x i = P + (trapdoorTerms ν ρ J C - 128 * ν.cover.card / 2 ^ 294 + (hidingTerms ν ρ J C - k.nb * 2 ^ (-135 : ℝ))) +
    tested last L (but x) k.nb := rfl
  generalize hf : four (but x) sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (spare last)) (rules G k.nb) veils L (1 / Moulin.P ^ 3)
      (split (quantum n d h) M k) (48 * M + 300) = f at g0 g1
  obtain ⟨f0, f1⟩ := floor_le hb; obtain ⟨r0, r1⟩ := ratio_le hb
  have t1 := tail_le hb; have u1 := cover_le (but x) hc
  obtain ⟨a0, a1, a2, a3⟩ := fresh_le hn hM ho (j := 2 * (48 * M + 300) + 4) (by omega) 1
  obtain ⟨b0, b1, b2, b3⟩ := fresh_le hn hM ho (j := 48 * M + 300 + 2) (by omega) (3 * k.nb)
  have hb : (k.nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have hc : (G.coins : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hc
  generalize hE : (split (quantum n d h) M k).freshE 1 (2 * (48 * M + 300) + 4) 1 (1 / 2 ^ 512) = E at a0 a1 a2 a3
  generalize hE' : (split (quantum n d h) M k).freshE 1 (48 * M + 300 + 2) (3 * k.nb) (1 / 2 ^ 512) = E' at b0 b1 b2 b3
  have e : KeyPairs.side l k.nb last idle (hashless B) x i (split (quantum n d h) M k) (48 * M + 300) y =
      (√(trapdoorTerms ν ρ J C + soundnessError k.nb + factor k.nb * (hidingTerms ν ρ J C + (y + f)) +
      (P + (swapping (eng G) k.nb + G.coins * E + E' + (G.coins ^ 2 + 9 * k.nb ^ 2) / 2 ^ 512))) + (G.coins * √E + √E')) ^ 2 := by
    simp only [KeyPairs.side, KeyPairs.engine]
    rw [a3, b3, hE, hE', a2, b2, ← hf]
    simp only [J, ν, P, K, L, C, ρ, add_assoc]
  have a4 : E ≤ (1 / 2 ^ 125) ^ 2 := a1.trans (by norm_num)
  have b4 : E' ≤ (1 / 2 ^ 90) ^ 2 := b1.trans ((div_le_div_of_nonneg_right
    (show ((3 * k.nb : ℕ) : ℝ) ≤ 2 ^ 66 by push_cast; linarith) (by positivity)).trans (by norm_num))
  have a5 : √E ≤ 1 / 2 ^ 125 := sqrt_le_iff.2 ⟨by positivity, a4⟩
  have b5 : √E' ≤ 1 / 2 ^ 90 := sqrt_le_iff.2 ⟨by positivity, b4⟩
  rw [e, nm]
  refine ⟨add_nonneg (add_nonneg P0 (add_nonneg W0 H0)) T0, le_trans (root_le P0 W0 H0 (by positivity) u1 (by positivity) t1 (by linarith : 0 ≤ y + f) f0 f1 r0 r1
    (by positivity) ?_ (by positivity) ?_) ?_⟩
  · refine le_trans (b := 1 / 2 ^ 150 + 2 ^ 30 * (1 / 2 ^ 125) ^ 2 + (1 / 2 ^ 90) ^ 2 + ((2 ^ 30) ^ 2 + 9 * (2 ^ 64) ^ 2) / 2 ^ 512) ?_
      (by norm_num)
    gcongr
  · refine le_trans (b := 2 ^ 30 * (1 / 2 ^ 125) + 1 / 2 ^ 90) ?_ (by norm_num)
    gcongr
  · generalize trapdoorTerms ν ρ J C - 128 * ν.cover.card / 2 ^ 294 = W
    generalize hidingTerms ν ρ J C - k.nb * 2 ^ (-135 : ℝ) = H
    linarith only [g1]
omit B x i in
attribute [local irreducible] named in
theorem close_of (z : Sizes.Sized G k) {F : Machine l k last} {e} (cap : Capped F e) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.914 / 2 ^ 66)
    (b : Against l k last fun A v M => Within idle A v M y) : Close idle F.shadow := fun ι L m g => by
  obtain ⟨hR, hh, hb, ho, hc, hnb, hu, hk⟩ := z
  obtain ⟨n, d, h, M, caps, sends, hM, hn, -⟩ := cap
  obtain ⟨-, -, w0, w1⟩ := small_terms hc hR hh hb hnb
  have w := own_le (k := k) hu hk hM
  have b := b.2.2 F n d h M caps sends ι L m g
  generalize F.shadow = A at *
  have T0 := links_nonneg A
  have C0 := chains_nonneg A
  have j : 30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12)) + own k M ≤ 2 ^ 200 :=
    (Nat.add_le_add (Nat.mul_le_mul_left 30 (Nat.mul_le_mul (show 21546 + 7 * (2 * M + 11) ≤ 2 ^ 83 by omega)
      (show 2 * M + 12 ≤ 2 ^ 78 by omega))) w).trans (by norm_num)
  let S (x i) := KeyPairs.side l k.nb last idle (hashless A) x i (split (quantum n d h) M k) (48 * M + 300) y
  have S0 : 0 ≤ ∑ x ∈ lines l, ∑ i, S x i := sum_nonneg fun x _ => sum_nonneg fun i _ => by unfold S KeyPairs.side; exact sq_nonneg _
  have each (x i) : 1.000001 * S x i ≤ 1.659 / 2 ^ 66 + 1.001 * named idle A x i := by
    linarith [(side_le idle A x i hn hM hnb w hc w0 w1 y0).2]
  have all : 1.000001 * ∑ x ∈ lines l, ∑ i, S x i ≤ (l.val + 1) * 128 * (1.659 / 2 ^ 66) +
      1.001 * ∑ x ∈ lines l, ∑ i, named idle A x i := by
    simp only [mul_sum]
    refine (sum_le_sum fun x _ => sum_le_sum fun i _ => each x i).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, card_lines, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_assoc]
  have tiny : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 381 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have hb : (k.nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hnb
  have q0 : (0 : ℝ) ≤ k.nb ^ 2 / 2 ^ 512 := by positivity
  have q1 : 1.000001 * ((k.nb : ℝ) ^ 2 / 2 ^ 512) ≤ 1 / 2 ^ 381 := by
    refine le_trans (b := 1.000001 * ((2 ^ 64) ^ 2 / 2 ^ 512)) ?_ (by norm_num)
    gcongr
  have two : (1 : ℝ) / 2 ^ 381 + 1 / 2 ^ 381 = 1 / 2 ^ 380 := by norm_num
  have t : KeyPairs.below l k.nb last idle (hashless A) (split (quantum n d h) M k) (48 * M + 300) y =
    ∑ x ∈ lines l, ∑ i, S x i := rfl
  rw [t] at b
  have top := (hidden_front ..).trans_le (Moulin.Proof.Part.hidden_le hn j (add_nonneg (add_nonneg C0 q0) S0))
  refine (b.trans (add_le_add le_rfl top)).trans ?_
  have n0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have room : (l.val + 1) * 128 * (1.659 / 2 ^ 66) + 1 / 2 ^ 380 ≤ (l.val + 1) * 128 * (0.83 / 2 ^ 65 : ℝ) := by
    have a : (1 : ℝ) / 2 ^ 380 ≤ 0.001 / 2 ^ 66 := by norm_num
    generalize (1 : ℝ) / 2 ^ 380 = u at *
    linarith
  generalize (1 : ℝ) / 2 ^ 800 = u at *
  generalize (1 : ℝ) / 2 ^ 381 = u' at *
  generalize (1 : ℝ) / 2 ^ 380 = u'' at *
  generalize (k.nb : ℝ) ^ 2 / 2 ^ 512 = v at *
  linarith
theorem figure_of (b : Bound) : Figure := fun G l k idle ok hk hi z => by
  obtain ⟨hR, hh, hb, ho, hc, hnb, -⟩ := id z
  obtain ⟨c0, c1⟩ := Committees.Solvers.Wide.checks_le hR hh hb ho
  obtain ⟨i0, i1, -⟩ := small_terms hc hR hh hb hnb
  have hR : (G.R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have hh : (G.Rh : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hh
  have r0 : (0 : ℝ) ≤ (G.R + G.Rh) / 2 ^ 146 := by positivity
  exact ⟨fun F e cap => close_of idle z cap (by linarith) (by linarith) (b G l k idle ok hk hi).1,
    fun F e cap => close_of idle z cap (by linarith) (by linarith) (b G l k idle ok hk hi).2⟩
end MoulinUnaided.Whole.Real.KeyPairs
