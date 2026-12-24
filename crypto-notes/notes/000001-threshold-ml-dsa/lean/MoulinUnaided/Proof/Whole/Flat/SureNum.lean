import MoulinUnaided.Proof.Whole.Flat.OneNum
import MoulinUnaided.Whole.StrongGame
open Moulin.Proof MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Relaxed MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming)
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (law21 toKey toSis)
open MoulinUnaided.Whole.Parts.Layouts.Wide (floor_le ratio_le tail_le)
open MoulinUnaided.Whole.Parts.Wide (small_terms cover_le)
open MoulinUnaided.Whole.Committees.Solvers.Wide (root_le)
open MoulinUnaided.Whole.Setting (hidden_front)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {n d h M j : ℕ} {G : Box.Setup} {α : Type} {l : Places} {k : Kit G}
  {last : α → State G → FirmUp.Book → X Bool} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}

export MoulinUnaided.Whole.Real (fresh_le card_lines)

attribute [local irreducible] Layer.run Game.chance
section
variable (idle name) (B : Player l k last) (x : Fin 128)
theorem parts_nonneg : let ν := naming (but x) (eng G); let ρ := rules G k.nb
    let J := coordinated (pulled (Firm.booked false last) Store.ring (withTrapdoors (but x)))
    0 ≤ pledged idle name B x ∧
    0 ≤ trapdoorTerms ν ρ J (coinless idle name B x) - 128 * ν.cover.card / 2 ^ 294 ∧
    0 ≤ hidingTerms ν ρ J (coinless idle name B x) - k.nb * 2 ^ (-135 : ℝ) := by
  have l (a b c e D) : 0 ≤ learning a b c e D := abs_nonneg _
  exact ⟨add_nonneg (add_nonneg (sum_nonneg fun _ _ => l ..) (by positivity))
      (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => l ..) (by positivity)),
    (sum_nonneg fun _ _ => l ..).trans_eq (add_sub_cancel_right _ _).symm,
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (l ..) (sum_nonneg fun _ _ => l ..))
      (l ..)) (l ..)).trans_eq (add_sub_cancel_right _ _).symm⟩
omit idle name x in
theorem links_nonneg : 0 ≤ links B := by
  have a : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have b : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) a) (mul_nonneg (Nat.cast_nonneg _) b)) (sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _))
    (abs_nonneg _)) (by positivity)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
omit idle name x in
theorem chains_nonneg : 0 ≤ chains B := Hop.chance_nonneg _ _
theorem side_le (hn : n + d + h ≤ 2 ^ 258) (hM : M ≤ 2 ^ 76) (hb : k.nb ≤ 2 ^ 64) (ho : own k M ≤ 2 ^ 90) (hc : G.coins ≤ 2 ^ 30)
    (w0 : 0 ≤ swapping (eng G) k.nb) (w1 : swapping (eng G) k.nb ≤ 1 / 2 ^ 150) {y : ℝ} (hy : 0 ≤ y) :
    1.000001 * side idle name B x (quantum n d h) M y ≤ 0.743 / 2 ^ 66 + 1.001 * (named idle name B x + y) := by
  obtain ⟨P0, W0, H0⟩ := parts_nonneg idle name B x
  obtain ⟨f0, f1⟩ := floor_le hb; obtain ⟨r0, r1⟩ := ratio_le hb
  have t1 := tail_le hb; have u1 := cover_le (but x) hc
  let J := coordinated (pulled (Firm.booked false last) Store.ring (withTrapdoors (but x))); let ν := naming (but x) (eng G)
  obtain ⟨a0, a1, a2, a3⟩ := fresh_le hn hM ho (j := 48 * M + 300) (by omega) 1
  obtain ⟨b0, b1, b2, b3⟩ := fresh_le hn hM ho (j := 24 * M + 150) (by omega) (3 * k.nb)
  have hb : (k.nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have hc : (G.coins : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hc
  generalize hE : (split (quantum n d h) M k).freshE 1 (48 * M + 300) 1 (1 / 2 ^ 512) = E at a0 a1 a2 a3
  generalize hE' : (split (quantum n d h) M k).freshE 1 (24 * M + 150) (3 * k.nb) (1 / 2 ^ 512) = E' at b0 b1 b2 b3
  have e : side idle name B x (quantum n d h) M y = (√(trapdoorTerms ν (rules G k.nb) J (coinless idle name B x) + soundnessError k.nb +
      factor k.nb * (hidingTerms ν (rules G k.nb) J (coinless idle name B x) + y) +
      (pledged idle name B x + (swapping (eng G) k.nb + G.coins * E + E' + (G.coins ^ 2 + 9 * k.nb ^ 2) / 2 ^ 512))) + (G.coins * √E + √E')) ^ 2 := by
    simp only [side, engine]
    rw [a3, b3, hE, hE', a2, b2]
    simp only [J, ν, add_assoc]
  have a4 : E ≤ (1 / 2 ^ 125) ^ 2 := a1.trans (by norm_num)
  have b4 : E' ≤ (1 / 2 ^ 90) ^ 2 := b1.trans ((div_le_div_of_nonneg_right
    (show ((3 * k.nb : ℕ) : ℝ) ≤ 2 ^ 66 by push_cast; linarith) (by positivity)).trans (by norm_num))
  have a5 : √E ≤ 1 / 2 ^ 125 := sqrt_le_iff.2 ⟨by positivity, a4⟩
  have b5 : √E' ≤ 1 / 2 ^ 90 := sqrt_le_iff.2 ⟨by positivity, b4⟩
  rw [e]
  refine root_le P0 W0 H0 (by positivity) u1 (by positivity) t1 hy f0 f1 r0 r1 (by positivity) ?_ (by positivity) ?_
  · refine le_trans (b := 1 / 2 ^ 150 + 2 ^ 30 * (1 / 2 ^ 125) ^ 2 + (1 / 2 ^ 90) ^ 2 + ((2 ^ 30) ^ 2 + 9 * (2 ^ 64) ^ 2) / 2 ^ 512) ?_
      (by norm_num)
    gcongr
  · refine le_trans (b := 2 ^ 30 * (1 / 2 ^ 125) + 1 / 2 ^ 90) ?_ (by norm_num)
    gcongr
end
attribute [local irreducible] side named in
theorem within_le (hn : n + d + h ≤ 2 ^ 258) (hM : M ≤ 2 ^ 76) (hb : k.nb ≤ 2 ^ 64) (ho : own k M ≤ 2 ^ 90) (hc : G.coins ≤ 2 ^ 30)
    (w0 : 0 ≤ swapping (eng G) k.nb) (w1 : swapping (eng G) k.nb ≤ 1 / 2 ^ 150) {A : Player l k last}
    {y Y : Fin 128 → ℝ} {z e : ℝ} (hz : 0.744 / 2 ^ 66 + 1.001 * z ≤ 0.83 / 2 ^ 65 + e)
    (hy : ∀ x ∈ lines l, 0 ≤ y x ∧ y x ≤ z + Y x ∧ 0 ≤ Y x) (w : Within idle name A (quantum n d h) M y) (ι L : Type)
    (m : Draws.Marking ι L (game l k last)) (g) : (m.seeded g).chance A ≤ Draws.seeds g (m.solver.run A) +
      (l.val + 1) * (0.83 / 2 ^ 65 + e) + 1.001 * (priced idle name A + ∑ x ∈ lines l, Y x) := by
  have T0 := links_nonneg A
  have C0 := chains_nonneg A
  have p : priced idle name A = links A + chains A + ∑ x ∈ lines l, named idle name A x := rfl
  have n0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have j : 30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12)) + own k M ≤ 2 ^ 200 :=
    (Nat.add_le_add (Nat.mul_le_mul_left 30 (Nat.mul_le_mul (show 21546 + 7 * (2 * M + 11) ≤ 2 ^ 83 by omega)
      (show 2 * M + 12 ≤ 2 ^ 78 by omega))) ho).trans (by norm_num)
  let S (x) := side idle name A x (quantum n d h) M (y x)
  have S0 : 0 ≤ ∑ x ∈ lines l, S x := sum_nonneg fun x _ => by unfold S side; exact sq_nonneg _
  have each (x) (hx : x ∈ lines l) : 1.000001 * S x ≤ (0.743 / 2 ^ 66 + 1.001 * z) + 1.001 * (named idle name A x + Y x) := by
    linarith [side_le idle name A x hn hM hb ho hc w0 w1 (hy x hx).1, (hy x hx).2.1]
  have all : 1.000001 * ∑ x ∈ lines l, S x ≤ (l.val + 1) * (0.743 / 2 ^ 66 + 1.001 * z) +
      1.001 * (∑ x ∈ lines l, named idle name A x + ∑ x ∈ lines l, Y x) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_lines, nsmul_eq_mul, Nat.cast_succ]
  have tiny : (1 : ℝ) / 2 ^ 800 ≤ 0.0005 / 2 ^ 66 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (show 200 ≤ 800 by norm_num))).trans (by norm_num)
  have hb : (k.nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have q0 : (0 : ℝ) ≤ k.nb ^ 2 / 2 ^ 512 := by positivity
  have q1 : 1.000001 * ((k.nb : ℝ) ^ 2 / 2 ^ 512) ≤ 0.0005 / 2 ^ 66 := by
    refine le_trans (b := 1.000001 * ((2 ^ 64) ^ 2 / 2 ^ 512)) ?_ (by norm_num)
    gcongr
  have room : (l.val + 1) * (0.743 / 2 ^ 66 + 1.001 * z) + 0.0005 / 2 ^ 66 + 0.0005 / 2 ^ 66 ≤ (l.val + 1) * (0.83 / 2 ^ 65 + e) := by
    have a := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ l.val + 1 by linarith)
    have b : (0 : ℝ) ≤ l.val * (0.0005 / 2 ^ 66) := by positivity
    linarith
  have t : total idle name A (quantum n d h) M y = chains A + k.nb ^ 2 / 2 ^ 512 + ∑ x ∈ lines l, S x := rfl
  have top := (hidden_front ..).trans_le (Part.hidden_le hn j (t ▸ add_nonneg (add_nonneg C0 q0) S0))
  refine ((w ι L m g).trans (add_le_add le_rfl top)).trans ?_
  rw [t, p]
  generalize (1 : ℝ) / 2 ^ 800 = u at *
  generalize (k.nb : ℝ) ^ 2 / 2 ^ 512 = v at *
  linarith
end MoulinUnaided.Whole.Real.Listed
