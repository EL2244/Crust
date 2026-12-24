import Rime.Mldsa87.Masked.Proof.Bound.Small
import Rime.Mldsa87.Masked.Proof.HashBytes.SmallGain
import Rime.Mldsa87.Masked.Statement.BytesNumber
noncomputable section
set_option exponentiation.threshold 1500
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Real Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Wide
open Rime.Mldsa87.MaskedForm.Bound (Low Capped chosen chosen_ok hop_le good_le width_le work_le run_le root_le sum_le over_le square_le masked_small)
variable {v : Gains} {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
theorem terms_small (L : Bound.Low v (3 * 2 ^ 140)) (hn : G.n ≤ 8) (cap : Capped G.W) {w N : ℕ} (hw : w ≤ 10000) (hN : N ≤ 2 ^ 93)
    (host : ∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ 1 / 2 ^ 102)
    (kem : ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T 0).run A))) ≤ 1 / 2 ^ 102)
    (fn : ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T 0).run A)) ()) ≤ 1 / 2 ^ 102)
    {x : ℕ → ℝ} (h : x 0 ≤ 158 / 2 ^ 76) : solvers.terms T c C' ld w A v N x ≤ 203 / 2 ^ 76 := by
  obtain ⟨hR, hi, -⟩ := cap
  have W := work_le hn hw
  have M : calls G w N ≤ 2 ^ 117 := (Nat.mul_le_mul W (show N + 2 ≤ 2 ^ 93 + 2 by omega)).trans (by norm_num)
  have n : calls G w (calls G w N) ≤ 2 ^ 141 := (Nat.mul_le_mul W (show calls G w N + 2 ≤ 2 ^ 117 + 2 by omega)).trans (by norm_num)
  have L' : Bound.Low (v.under id (calls G w N)) (2 ^ 141) := L.under (fun _ h => h) (by omega)
  have r := run_le L' hn hi M n h kem fn
  have o : 1 ≤ 16 := by norm_num
  have c₁ := L.collide 1 o (calls G w N) (by omega) (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ host (by norm_num) (good_le hn)
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L' o n 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o (show calls G w N ≤ _ by omega) 126 u.1 u.2
  have a₁ := (over_le (Nat.mul_le_mul hi M) (s := 2 ^ 256) (c := 1 / 2 ^ 114) (by norm_num) (by norm_num)).2
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₄ := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 1 / 2 ^ 56) (by norm_num) ((add_le_add (add_le_add (add_le_add a₁ a₂) e₁) a₃).trans (by norm_num)) x₁ y₁
  simp only [Solvers.terms, hR, sum_range_one]
  exact (root_le (A := 1422 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c₁ s) r) t) (add_le_add e₂ a₄)).trans (by norm_num)) x₂ y₂).trans (by norm_num)
theorem heading_small (L : Bound.Low v (3 * 2 ^ 140)) (hn : G.n ≤ 8) {n : ℕ} (hB : n ≤ 3 * 2 ^ 140)
    (S : ∀ μ, 0 ≤ μ → v.search 1 n μ ≤ 2 ^ 157 * μ)
    (H : ∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) ≤ 1 / 2 ^ 102) :
    Whole.heading A v n ≤ 1 / 2 ^ 85 := by
  have o : 1 ≤ 16 := by norm_num
  have s₁ := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (72 / 2 ^ 512) by positivity) (S (72 / 2 ^ 512) (by norm_num))
  have s₂ := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (72 / 2 ^ 256) by positivity) (S (72 / 2 ^ 256) (by norm_num))
  have c := L.collide 1 o n hB (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H (by norm_num) (good_le hn)
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o hB 126 u.1 u.2
  have a := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 11 / 10 / 2 ^ 43) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c s₂) s) e₂) a).trans (by norm_num)) x₂ y₂
  exact (add_le_add s₁ t).trans (by norm_num)
theorem hidden_small (L : Wider v (3 * 2 ^ 140)) {n : ℕ} (hB : n ≤ 3 * 2 ^ 140) {x : ℝ} (h : x ≤ 204 / 2 ^ 76) :
    Wide.hidden v n x ≤ 1 / 2 ^ 67 := by
  obtain ⟨x₁, y₁, e₁⟩ := hop_le (L.low id fun _ h => h.trans (by norm_num)) (show 1 ≤ 16 by norm_num) hB 700 (μ := 1 / 2 ^ 1400)
    (by positivity) (by norm_num)
  exact (root_le (A := 143 / 10 / 2 ^ 38) (by norm_num) ((add_le_add h e₁).trans (by norm_num)) x₁ y₁).trans (by norm_num)
theorem weight_le (whole : Bool) (k : ℕ) : Wide.weight whole k ≤ k + 1 := by unfold Wide.weight; split_ifs <;> omega
theorem small_of (Q : Quantum) (pl : Num.Plain) : Small := by
  intro ρ hl W w whole C' ld A q d h N wired f cap ⟨w', a, s⟩ hP c H
  obtain ⟨k, n8, t1, -⟩ := Bound.sizesMasked ρ hl
  have hN := w'.2.2.2.2
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; change #C'.1 < ρ.t; omega)
  have u := Q ρ hl W C' ld (chosen ρ) f chosen_ok w whole wired A q d h N a s
  have L := wider_looks w'
  have wl := weight_le whole
  have Lt : Bound.Low (typedGains whole (looks q d h)) (3 * 2 ^ 140) :=
    L.low (fun k => Wide.weight whole (k + 1)) fun k hk => (wl _).trans (by omega)
  have St (n : ℕ) (hn : n ≤ 3 * 2 ^ 140) (μ : ℝ) (hμ : 0 ≤ μ) : (typedGains whole (looks q d h)).search 1 n μ ≤ 2 ^ 157 * μ :=
    L.search _ ((wl _).trans (by norm_num)) n hn μ hμ
  have hw := Bound.workMasked hl
  have Ld : Bound.Low (dealtGains whole (Masked.setting ρ W) (Share.work ρ) (looks q d h) N) (2 ^ 141) :=
    (L.low (Wide.weight whole) fun k hk => (wl _).trans (by omega)).under (fun _ h => max_le h (width_le (G := Masked.setting ρ W) n8))
      (by have := Nat.mul_le_mul (show Share.work ρ + 1 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega); omega)
  have z : 0 < W.qG := by rw [cap.1]; norm_num
  obtain ⟨kem, fn, ms, box⟩ := H.2 0 z
  have M : calls (Masked.setting ρ W) (Share.work ρ) N ≤ 2 ^ 117 :=
    (Nat.mul_le_mul (work_le (G := Masked.setting ρ W) n8 hw) (show N + 2 ≤ 2 ^ 93 + 2 by omega)).trans (by norm_num)
  have b (more : ℝ) (m : more ≤ 1 / 2 ^ 200) : terms w whole C' ld (chosen ρ) c A.shadow (looks q d h) N more ≤ 1 / 2 ^ 67 := by
    refine hidden_small L (by omega) ((add_le_add (add_le_add (terms_small Lt n8 cap hw hN (fun i => (H.1 i).1) kem fn ?_) m)
      (heading_small Lt n8 (by omega) (St _ (by omega)) fun i => (H.1 i).2)).trans (by norm_num))
    refine (add_le_add (masked_small pl Ld hl cap few hP (by omega) box) (show _ ≤ (1 : ℝ) / 2 ^ 75 from ?_)).trans (by norm_num)
    split_ifs with e
    exacts [ms e, by norm_num]
  have y := St ((16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)) (1 / 2 ^ 512) (by norm_num)
  exact ⟨(u.1 c).trans (b 0 (by norm_num)), fun e => by
    subst e; exact u.2.trans (b _ (max_le (by norm_num) (y.trans (by norm_num))))⟩
end Rime.Mldsa87.MaskedForm.Joined
