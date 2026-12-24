import Rime.Mldsa87.Proof.Bound.SmallKey
import Rime.Mldsa87.Proof.HashBytes.WideSpec
noncomputable section
set_option exponentiation.threshold 1500
namespace Rime.Mldsa87.Joined
open Classical Real Finset Shared.Games Common Rime.Mldsa87.Keygen
open Rime.Bound (root_le sum_le over_le square_le sqrt_le)
open Rime.Mldsa87.Bound (Low Capped HardKey hop_le good_le width_le work_le)
variable {v : Gains} {B : ℕ}
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
theorem run_le (L : Bound.Low v 16 B) (hn : G.n ≤ 5) (hi : G.W.qRun ≤ 2 ^ 24) {M n r : ℕ} (hM : M ≤ 2 ^ 113) (hB : n ≤ B) {x : ℝ} (hx : x ≤ 3001 / 1000 / 2 ^ 66)
    (k : ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T .released C' ld).run ((upper C' ld T r).run A))) ≤ 1 / 2 ^ 102)
    (p : ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T .released C' ld).run ((upper C' ld T r).run A)) ()) ≤ 1 / 2 ^ 102) :
    solvers.run T .released C' ld A v M n r x ≤ 32 / 10 / 2 ^ 66 := by
  have n2 : G.n ^ 2 ≤ 25 := Nat.pow_le_pow_left hn 2
  have s₁ := sum_le (range (G.n ^ 2)) (m := 25) (fun j => sum_le univ (m := 2 ^ 24) (k j) (by norm_num) (by simpa using hi))
    (by norm_num) (by simpa using n2)
  have s₂ := sum_le (univ : Finset (HiddenKey G)) (m := 31) p (by norm_num) (by
    have g := good_le hn
    have : Fintype.card {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ≤ 5 * 5 :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul g g)
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit] at g ⊢; omega)
  have f : (#G.W.C + 1 : ℝ) * v.factor (width G) n (2 ^ 512) ≤ 6 * (2 ^ 426 / (2 ^ 512 : ℕ)) := by
    have : (#G.W.C : ℝ) ≤ 5 := by have := card_le_univ G.W.C; simp only [Fintype.card_fin] at this; exact_mod_cast this.trans hn
    exact (mul_le_mul_of_nonneg_left (L.factor _ ((width_le hn).trans (by norm_num)) n hB _) (by positivity)).trans (by gcongr; linarith)
  have a₁ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₂ := (over_le (show G.W.qRun * M + 1 ≤ 2 ^ 138 by have := Nat.mul_le_mul hi hM; omega) (s := 2 ^ 256) (c := 1 / 2 ^ 118)
    (by norm_num) (by norm_num)).2
  have o : 1 ≤ 16 := by norm_num
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L o hB 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num); hop_le L o hB 126 u.1 u.2
  obtain ⟨x₃, y₃, e₃⟩ := let u := over_le n2 (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L o hB 244 u.1 u.2
  obtain ⟨x₄, y₄, e₄⟩ := let u := over_le hi (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 116) by norm_num); hop_le L o hB 116 u.1 u.2
  obtain ⟨x₅, y₅, e₅⟩ := let u := over_le (le_refl 1) (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 192) by norm_num); hop_le L o hB 192 u.1 u.2
  have b₁ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₂ := square_le (show G.n ^ 2 + G.n + 1 ≤ 31 by omega) (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₃ := square_le n2 (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₄ := square_le hi (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₅ := square_le (le_refl 1) (s := 2 * 2 ^ 384) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  simp only [Solvers.run, solvers, hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (root_le (A := 1735 / 1000 / 2 ^ 33) (X := 1002 / 1000 / 2 ^ 38) (by norm_num) ?_
    (add_nonneg x₁ (add_nonneg x₁ (add_nonneg x₂ (add_nonneg x₃ (add_nonneg x₃ (add_nonneg x₄ x₅)))))) ?_).trans (by norm_num)
  · exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx s₁) s₂) f) a₁) a₂) (add_le_add (add_le_add e₁ b₁)
      (add_le_add (add_le_add e₁ b₁) (add_le_add (add_le_add e₂ b₂) (add_le_add (add_le_add e₃ b₃) (add_le_add (add_le_add e₃ b₃)
        (add_le_add (add_le_add e₄ b₄) (add_le_add e₅ b₅)))))))).trans (by norm_num)
  · exact (add_le_add y₁ (add_le_add y₁ (add_le_add y₂ (add_le_add y₃ (add_le_add y₃ (add_le_add y₄ y₅)))))).trans (by norm_num)
theorem whole_small (L : Bound.Low v 16 (2 ^ 140)) (hn : G.n ≤ 5) (cap : Capped G.W) {w N : ℕ} (hw : w ≤ 2 ^ 12) (hN : N ≤ 2 ^ 93)
    (H : HardKey T C' ld A (1 / 2 ^ 102)) {x : ℕ → ℝ} (h : x 0 ≤ 3001 / 1000 / 2 ^ 66) :
    solvers.terms T .released C' ld w A v N x ≤ 1 / 2 ^ 64 := by
  obtain ⟨hR, hi, -⟩ := cap
  have W := work_le hn hw
  have M : calls G w N ≤ 2 ^ 113 := (Nat.mul_le_mul W (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
  have n : calls G w (calls G w N) ≤ 2 ^ 139 := (Nat.mul_le_mul W (show calls G w N + 2 ≤ 2 ^ 114 by omega)).trans (by norm_num)
  have L' : Bound.Low (v.under id (calls G w N)) 16 (2 ^ 139) := L.under (fun _ h => h) (by omega)
  have z : 0 < G.W.qG := by omega
  have r := run_le L' hn hi M n h (H.2 0 z).1 (H.2 0 z).2
  have o : 1 ≤ 16 := by norm_num
  have c₁ := L.collide 1 o (calls G w N) (by omega) (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H.1 (by norm_num) (good_le hn)
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L' o n 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o (show calls G w N ≤ _ by omega) 126 u.1 u.2
  have a₁ := (over_le (Nat.mul_le_mul hi M) (s := 2 ^ 256) (c := 1 / 2 ^ 118) (by norm_num) (by norm_num)).2
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₄ := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 1 / 2 ^ 58) (by norm_num) ((add_le_add (add_le_add (add_le_add a₁ a₂) e₁) a₃).trans (by norm_num)) x₁ y₁
  simp only [Solvers.terms, hR, sum_range_one]
  exact (root_le (A := 18 / 10 / 2 ^ 33) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c₁ s) r) t) (add_le_add e₂ a₄)).trans (by norm_num)) x₂ y₂).trans (by norm_num)
theorem heading_small (L : Bound.Low v 16 (2 ^ 140)) (hn : G.n ≤ 5) {n : ℕ} (hB : n ≤ 2 ^ 140)
    (H : ∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) ≤ 1 / 2 ^ 102) :
    Whole.heading A v n ≤ 1 / 2 ^ 86 := by
  have o : 1 ≤ 16 := by norm_num
  have s₁ := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (72 / 2 ^ 512) by positivity) (L.search 1 o n hB (72 / 2 ^ 512) (by norm_num))
  have s₂ := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (72 / 2 ^ 256) by positivity) (L.search 1 o n hB (72 / 2 ^ 256) (by norm_num))
  have c := L.collide 1 o n hB (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H (by norm_num) (good_le hn)
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o hB 126 u.1 u.2
  have a := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 11 / 10 / 2 ^ 44) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c s₂) s) e₂) a).trans (by norm_num)) x₂ y₂
  exact (add_le_add s₁ t).trans (by norm_num)
theorem hidden_small (L : Bound.Low v 16 (2 ^ 140)) {n : ℕ} (hB : n ≤ 2 ^ 140) {x : ℝ} (h : x ≤ 1 / 2 ^ 64 + 1 / 2 ^ 86) :
    Wide.hidden v n x ≤ 1 / 2 ^ 63 := by
  obtain ⟨x₁, y₁, e₁⟩ := hop_le L (show 1 ≤ 16 by norm_num) hB 700 (μ := 1 / 2 ^ 1400) (by positivity) (by norm_num)
  exact (root_le (A := 11 / 10 / 2 ^ 32) (by norm_num) ((add_le_add h e₁).trans (by norm_num)) x₁ y₁).trans (by norm_num)
end Rime.Mldsa87.Joined
