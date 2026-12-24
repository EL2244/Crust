import Refine.Nilas.Proof.Seeded.Quantum
import Refine.Nilas.Proof.Game.Rows
import Refine.Nilas.Proof.Game.BoundU
/-! # The bounds in the game on the streams, with numbers

The sums are those of `Proof/Game/Rows.lean` and `RowsU.lean`, with the calls of one more layer. -/
set_option exponentiation.threshold 16000
noncomputable section
namespace Refine.Nilas.AnyKeys
open Common ShortLived ShortLived.Rows _root_.Nilas _root_.Nilas.U _root_.Nilas.Rows Finset Real
variable {w : Row} (hw : w ∈ rows) (T : ℕ) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n R U : ℕ)
  (𝒜 : Adversary (rowParams w T) I)
include hw in
theorem quantum_under {q d h qS m qI C N e : ℕ} (hC : h + own (rowParams w T) n qS m qI + 2 * e + 30000 * (U + 1) ≤ C) (hN : q + C ≤ N)
    (hd : d ≤ q) (hU : U ≤ 2 ^ 40) (hN' : N ≤ 2 ^ 256) :
    _root_.Nilas.U.rulesSide (rowParams w T) I U w.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n R qS m qI 𝒜
      ((Rules.quantum q d h).under (max · 1) e) ≤
      outside (rowParams w T) I n m 𝒜 + 1.002 * AnyKeys.lattice w T I n R U 𝒜 + N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 +
        R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496 := by
  simp only [_root_.Nilas.U.rulesSide]
  generalize own (rowParams w T) n qS m qI = o at *
  have hN0 : q + h + (o + 1 * e) ≤ N := by omega
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  generalize handles (rowParams w T) U = H at *
  have k0 : (rowParams w T).cap ≤ 4640 := cap_le w hw
  have uc : U * (rowParams w T).cap ≤ U * 4640 := Nat.mul_le_mul_left _ k0
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + o + 2 * e : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show q + h + o + 2 * e ≤ 2 ^ 256 by omega)
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast (show U ≤ N by omega)
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ R * n := by positivity
  have n3 : (64000 : ℝ) ≤ N ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) c4 3)
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have g1 : ((Rules.quantum q d h).under (max · 1) e).factor 1 o (2 ^ 512) ≤ 27 * N ^ 3 / 2 ^ 512 := factor_le (d := d) hN0
  have g2 : ((Rules.quantum q d h).under (max · 1) e).collide 1 o (1 / 2 ^ 512) ≤ 15 * N ^ 3 / 2 ^ 512 := collide_le hN0 hd
  have g3 : ((Rules.quantum q d h).under (max · 1) e).hideX 1 o (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN0 (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ ((Rules.quantum q d h).under (max · 1) e).hideX 1 o (H / 2 ^ 384) := by
    simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum]; positivity
  have g4 : ((Rules.quantum q d h).under (max · 1) e).hideE 1 o (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le (d := d) hN0 (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : ∀ X ≤ 2 ^ 60, (((Rules.quantum q d h).under (max · 1) e).under (fun k => max k 2) o).set 1 X (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := fun X hX => by
    have : (X : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hX
    refine set_le (d := d) (k := max (max 1 2) 1) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      rw [show max (max 1 2) 1 = 2 from rfl, show (fun k => max k 2) 1 = 2 from rfl]
      push_cast; linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have g8 : ((rowParams w T).cap * (U * (rowParams w T).cap) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 40 * 4640) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hX : h + (5 * U * (rowParams w T).cap + 2 + 1 * o + 2 * e) ≤ C := by nlinarith
  have D0 : (0 : ℝ) ≤ (d + C) * N ^ 2 := by positivity
  have g9 : (((Rules.quantum q d h).under (max · 1) e).under (fun k => max k 2) o).collide 1 (5 * U * (rowParams w T).cap + 2) (1 / 2 ^ 512) +
      max 0 ((((Rules.quantum q d h).under (max · 1) e).under (fun k => max k 2) o).search 1 (5 * U * (rowParams w T).cap + 2) (U / 2 ^ 512)) ≤
      381 * ((d + C) * N ^ 2) / 2 ^ 512 := by
    have a := collide_two hX hN hd
    have s := search_two (μ := U / 2 ^ 512) hX hN hd (by positivity) (by omega)
    have s' : (20 * ((d + C) * N * (U / 2 ^ 512)) : ℝ) ≤ 20 * ((d + C) * N * (N / 2 ^ 512)) := by gcongr
    have e' : (20 * ((d + C) * N * (N / 2 ^ 512)) : ℝ) = 20 * ((d + C) * N ^ 2) / 2 ^ 512 := by ring
    have t : max 0 ((Rules.quantum q d h).search 2 (5 * U * (rowParams w T).cap + 2 + 1 * o + 2 * e) (U / 2 ^ 512)) ≤
        20 * ((d + C) * N ^ 2) / 2 ^ 512 := max_le (by positivity) (by linarith)
    exact (add_le_add a t).trans (le_of_eq (by ring))
  have p := AnyKeys.lattice_nonneg T I n R U 𝒜
  have nD : (n : ℝ) ≤ n * ((d + C) * N ^ 2) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ d + C by omega)) (one_le_pow₀ (by linarith)))
  have m0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine (add_le_add le_rfl (root_le (y := (1 + 1 / 2 ^ 23) * AnyKeys.lattice w T I n R U 𝒜 +
    U * (2 * (1 / 2 ^ 800 + 2 * (1 / 2 ^ 361))) + R * n * (1.01 / 2 ^ 150) + n * (129 * (1 / 2 ^ 600 + 381 * ((d + C) * N ^ 2) / 2 ^ 512)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512) ?_ (by positivity) g3')).trans ?_
  · exact add_le_add (add_le_add (add_le_add (AnyKeys.lattices_le hw T I n R U 𝒜 hU (add_le_add g8 (g6 _ (by
        have := Nat.mul_le_mul hU (show 6 * (rowParams w T).cap + 2 ≤ 27842 by omega)
        have := Nat.mul_le_mul hU k0
        first | omega | (rw [Nat.mul_assoc]; omega))))
      (by positivity) g9 (by positivity)) g4) g1) g5
  have e1 : (n * (129 * (1 / 2 ^ 600 + 381 * ((d + C) * N ^ 2) / 2 ^ 512)) : ℝ) =
      129 / 2 ^ 600 * n + 49149 / 2 ^ 512 * (n * ((d + C) * N ^ 2)) := by ring
  rw [e1]
  linarith
end Refine.Nilas.AnyKeys

namespace Refine.Nilas.Seeded
open Common ShortLived ShortLived.Rows Nilas.Rows Finset Real
open Refine.Nilas.Code
section
variable {Y : Setting} (ok : Y.Ok) (n U : ℕ) (B : Nilas.Adversary Y.P Y.I)
include ok
theorem quantum_under {q d h qS m qI N t : ℕ} (hN : q + h + (Nilas.own Y.P n qS m qI + t) ≤ N) (hd : d ≤ q) (hU : U ≤ N)
    (hN' : N ≤ 2 ^ 256) :
    Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS U m qI B ((Rules.quantum q d h).under (max · 1) t) ≤
      Nilas.outside Y.P Y.I n m B + 1.006 * stockTerms n U B + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 := by
  have hm : m ≤ Nilas.own Y.P n qS m qI ∧ 40 ≤ Nilas.own Y.P n qS m qI := by
    unfold Nilas.own; constructor <;> nlinarith [Nat.zero_le (Y.P.T * qI), Nat.zero_le (m * qI)]
  simp only [Nilas.rulesSide]
  set o := Nilas.own Y.P n qS m qI
  obtain ⟨h0, h1⟩ := handles_le ok U
  set H := Nilas.handles Y.P U
  have c1 := cap_le ok
  have c0 : (0 : ℝ) ≤ Y.P.cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + t) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN1 : q + h + (o + 1 * t) ≤ N := by omega
  have g1 : ((Rules.quantum q d h).under (max · 1) t).factor 1 o (2 ^ 512) ≤ 27 * N ^ 3 / 2 ^ 512 := factor_le (d := d) hN1
  have g2 : ((Rules.quantum q d h).under (max · 1) t).collide 1 o (1 / 2 ^ 512) ≤ 15 * N ^ 3 / 2 ^ 512 := collide_le hN1 hd
  have g3 : ((Rules.quantum q d h).under (max · 1) t).hideX 1 o (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN1 (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ ((Rules.quantum q d h).under (max · 1) t).hideX 1 o (H / 2 ^ 384) := by
    simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum]; positivity
  have g4 : ((Rules.quantum q d h).under (max · 1) t).hideE 1 o (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le (d := d) hN1 (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under (max · 1) t).under (fun k => max k 2) o).set 1 (4 * Y.P.cap + 8 * m + 4) Y.P.cap
      (Y.P.cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max (max 1 2) 1) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      rw [show max (max 1 2) 1 = 2 from rfl, show (fun k => max k 2) 1 = 2 from rfl]
      push_cast; linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := sum_row ok n U B g6
  have p := stockTerms_nonneg n U B
  refine (add_le_add le_rfl (root_le (y := 1.004 * stockTerms n U B + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512) (by linarith) (by positivity) g3')).trans ?_
  linarith
end
theorem within_of (hc : CarriedRules) {Y : Setting} (C : Calls Y) (weak : Bool) {n qS U w q d h : ℕ} (A : Attacker Y) (ok : Y.Ok)
    (hS : Streams C.toOutside) (caps : A.Caps Move.isOracle 1 q d h) (hM : Moves A.shadow qS U w) {b : ℝ}
    (hb : Code.Moves (toCode weak A.shadow) qS U w →
      ((Rules.quantum q d h).under (max · 1) (qS + 2)).Bounds Code.Move.isOracle (toCode weak A.shadow) →
      Code.chance C.toOutside n (toCode weak A.shadow) ≤ ENNReal.ofReal b + n / 2 ^ 256) : Within weak C.toOutside n U q d h A b := by
  obtain ⟨h1, h2, h3⟩ := hc Y C weak n qS U w A.shadow (Rules.quantum q d h) ok hS hM ((Hop.rulesMeet _ _ _ _ _).2 A q d h caps)
    (by simp only [Rules.quantum, Gains.quantum]; positivity) (by simp only [Rules.quantum, Gains.quantum]; positivity)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, by finiteness⟩) (hb h2 h3)
  unfold Within Common.Near at *
  refine h1.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add h4 (le_of_eq ?_))) (le_of_eq ?_))
  · simp only [Rules.quantum, Gains.quantum]; push_cast; ring
  · simp only [Rules.quantum, Gains.quantum]; push_cast; rw [one_mul]; ring
theorem seededAtRowsQuantum_of (hc : CarriedRules) (hs : SecureRules) : SeededAtRowsQuantum :=
  fun Y C weak n qS U w qI _ _ _ _ A ok hI hS caps hM hN hd hU hN' => within_of hc C weak A ok hS caps hM fun m v =>
    (hs Y C n qS U w qI _ _ ok hI m v).trans (add_le_add_left (ENNReal.ofReal_le_ofReal (quantum_under ok n U _ hN hd hU hN')) _)
theorem toCode_few {Y : Setting} (weak : Bool) (R : ℕ) (A : Adversary Y) : toCode weak (few R A) = Code.few R (toCode weak A) := by
  funext i
  have e (B : Adversary Y) : toCode weak B i = (·.1.1) <$> ((B i).serve (relay weak) ⟨[], fun _ => [], []⟩).serve
      (keeps fun _ => unif Fresh) fun _ => none :=
    (congrArg (Prod.fst <$> ·) (Common.serve_map _ _ (fun r : Output × Book => r.1) _)).trans (Functor.map_map ..)
  rw [Code.few, e, e, few, Common.serve_map, Common.serve_map, Functor.map_map, Functor.map_map]
theorem fewQ_eq {Y : Setting} (R : ℕ) (A : Attacker Y) :
    fewQ R A = ⟨A.S, A.start, fun i => Nilas.U.Dropped.tmap (Output.drop R) (A.tree i)⟩ := by simp only [fewQ, ending_eq]
theorem fewQ_shadow {Y : Setting} (R : ℕ) (A : Attacker Y) : (fewQ R A).shadow = few R A.shadow := by
  rw [fewQ_eq]; exact funext fun _ => Nilas.U.Dropped.tmap_shadow _ _ _
theorem seededStock_of (hc : Carried) (hr : CarriedRules) (hs : SecureStock) (hu : SecureStockU) (rs : SecureRules) (ru : SecureU)
    (hf : ListsTested) : SeededStock := by
  intro Y G Λ S weak n R qS U w qI ok hK hI hS hU hR B
  have join {x y a b c : ENNReal} (h1 : x ≤ y + n / 2 ^ 256 + c) (h2 : y ≤ a + n / 2 ^ 256) (e : b = 2 * n / 2 ^ 256 + c) : x ≤ a + b := by
    rw [e, two_mul (n : ENNReal), ENNReal.add_div (a := (n : ENNReal)), ← add_assoc, ← add_assoc]
    exact h1.trans (by gcongr)
  refine ⟨fun A q hM hq hN => ?_, fun A q d h C N caps hM hC hN hd hN' => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hc Y (S.calls hK) weak n q qS U w A ok hS hM hq
    have b := (hu Y G Λ S n R qS U w qI ok hK hI hU).1 _ _ h2 hN
    rw [hf Y R _ n _ hR, ← toCode_few] at b
    exact ⟨join h1 ((hs Y G Λ S n qS U w qI ok hK hI).1 _ _ h2 hN hU).1 rfl, join h1 b rfl⟩
  · refine within_of hr (S.calls hK) weak A ok hS caps hM fun m v => (rs Y (S.calls hK) n qS U w qI _ _ ok hI m v).trans
      (add_le_add_left (ENNReal.ofReal_le_ofReal ((quantum_under ok n U _ (N := N) (by omega) hd (by omega) hN').trans ?_)) _)
    exact add_le_add_left (add_le_add_left (outside_le hK n U w _ _ _) _) _
  · rw [fewQ_shadow]
    refine within_of hr (S.calls hK) weak A ok hS caps hM fun m v => ?_
    have b := (ru Y (S.calls hK) n R qS U w qI _ ok hI).2 _ m v
    rw [← toCode_few] at b
    refine (hf Y R _ n _ hR).ge.trans (b.trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      ((AnyKeys.quantum_under (List.mem_of_find?_eq_some ok) Y.T Y.I n R U _ hC hN hd hU hN').trans ?_)) _))
    have out := outside_le hK n U w 0 (fun a => Fips204.matrixOf (S.G' a) Mldsa.used) (toCode weak (few R A.shadow))
    simp only [mainTerms, zero_mul, add_zero] at out
    exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left out _) _) _) _) _
end Refine.Nilas.Seeded
