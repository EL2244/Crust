import Rime.Proof.Bound.SmallGain
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Bound
open Classical Real Finset Shared.Games Common Rime.Keygen
variable {v : Gains} {B : ℕ} {κ : ℝ}
theorem hop_le (L : Low v B) {k n : ℕ} (hk : k ≤ 8) (hn : n ≤ B) {μ : ℝ} (j : ℕ) (h0 : 0 ≤ μ) (h : μ ≤ 1 / 2 ^ (2 * j)) :
    0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 / 2 ^ j ∧ v.hideE k n μ ≤ 2 ^ 141 / 2 ^ (2 * j) :=
  ⟨(L.hideX k hk n μ h0).1, (L.hideX k hk n μ h0).2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ j) (by positivity)
    (h.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (le_of_eq (by ring))),
    (L.hideE k hk n hn μ h0).2.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (le_of_eq (by ring)))⟩
theorem sum_le {ι : Type} (s : Finset ι) {f : ι → ℝ} {ε : ℝ} {m : ℕ} (h : ∀ i, f i ≤ ε) (h0 : 0 ≤ ε) (hm : #s ≤ m) : ∑ i ∈ s, f i ≤ m * ε :=
  (sum_le_card_nsmul s f ε fun i _ => h i).trans (by rw [nsmul_eq_mul]; gcongr)
theorem over_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) / s ≤ c) : (0 : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ c :=
  ⟨by positivity, le_trans (by gcongr) hc⟩
theorem square_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) ^ 2 / s ≤ c) : (a : ℝ) ^ 2 / s ≤ c := le_trans (by gcongr) hc
variable {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
theorem good_le (hn : G.n ≤ 5) : #(univ : Finset (HonestParty G)) ≤ 5 := (Fintype.card_subtype_le _).trans (by simpa using hn)
theorem width_le (hn : G.n ≤ 5) : width G ≤ 8 := by have := card_le_univ G.W.C; simp only [Fintype.card_fin] at this; unfold Keygen.width; omega
theorem work_le (hn : G.n ≤ 5) {w : ℕ} (hw : w ≤ 2 ^ 14) : work G w ≤ 2 ^ 19 := by
  have p : (pieceSets G).length ≤ 2 ^ 5 :=
    (List.length_filterMap_le _ _).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have : (G.width + 1) ^ 2 ≤ 38 ^ 2 := Nat.pow_le_pow_left (by unfold Setting.width; omega) 2
  unfold work; omega
theorem run_le (hκ : 1 ≤ κ) (L : Low v B) (hn : G.n ≤ 5) (hi : G.W.qRun ≤ 2 ^ 24) {M n r : ℕ} (hM : M ≤ 2 ^ 113) (hB : n ≤ B) {x : ℝ}
    (hx : x ≤ κ * (1387 / 10 / 2 ^ 76))
    (k : ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) ≤ κ * (1 / 2 ^ 102))
    (p : ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) ≤ κ * (1 / 2 ^ 102)) :
    solvers.run T c C' ld A v M n r x ≤ κ * (171 / 2 ^ 76) := by
  have n2 : G.n ^ 2 ≤ 25 := Nat.pow_le_pow_left hn 2
  have s₁ := sum_le (range (G.n ^ 2)) (m := 25) (fun j => sum_le univ (m := 2 ^ 24) (k j) (by linarith only [hκ]) (by simpa using hi))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hκ])) (by simpa using n2)
  have s₂ := sum_le (univ : Finset (HiddenKey G)) (m := 31) p (by linarith only [hκ]) (by
    have g := good_le hn
    have : Fintype.card {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ≤ 5 * 5 :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul g g)
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit] at g ⊢; omega)
  have f : (#G.W.C + 1 : ℝ) * v.factor (width G) n (2 ^ 512) ≤ 6 * (2 ^ 426 / (2 ^ 512 : ℕ)) := by
    have : (#G.W.C : ℝ) ≤ 5 := by have := card_le_univ G.W.C; simp only [Fintype.card_fin] at this; exact_mod_cast this.trans hn
    exact (mul_le_mul_of_nonneg_left (L.factor _ (width_le hn) n hB _) (by positivity)).trans (by gcongr; linarith)
  have a₁ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₂ := (over_le (show G.W.qRun * M + 1 ≤ 2 ^ 138 by have := Nat.mul_le_mul hi hM; omega) (s := 2 ^ 256) (c := 1 / 2 ^ 118)
    (by norm_num) (by norm_num)).2
  have o : 1 ≤ 8 := by norm_num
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
  refine (root_at hκ (A := 1205 / 100 / 2 ^ 38) (X := 1002 / 1000 / 2 ^ 38) (by norm_num) ?_
    (add_nonneg x₁ (add_nonneg x₁ (add_nonneg x₂ (add_nonneg x₃ (add_nonneg x₃ (add_nonneg x₄ x₅)))))) ?_).trans (by linarith only [hκ])
  · exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx s₁) s₂) f) a₁) a₂) (add_le_add (add_le_add e₁ b₁)
      (add_le_add (add_le_add e₁ b₁) (add_le_add (add_le_add e₂ b₂) (add_le_add (add_le_add e₃ b₃) (add_le_add (add_le_add e₃ b₃)
        (add_le_add (add_le_add e₄ b₄) (add_le_add e₅ b₅)))))))).trans (by push_cast; linarith only [hκ])
  · exact (add_le_add y₁ (add_le_add y₁ (add_le_add y₂ (add_le_add y₃ (add_le_add y₃ (add_le_add y₄ y₅)))))).trans (by norm_num)
theorem msis_le (hκ : 1 ≤ κ) (H : HardKey T c C' ld A (κ * (1 / 2 ^ 102)) (κ * (1 / 2 ^ 73))) {r : ℕ} (hr : r < G.W.qG) :
    (if c = .strong then Strong.msis ((Sess.toMsis T C').run ((toDealt T C' ld r).run A)) else 0) ≤ κ * (1 / 2 ^ 73) := by
  split_ifs with h
  exacts [(H.2 r hr).2.2 h, by linarith only [hκ]]
theorem whole_small (hκ : 1 ≤ κ) (L : Low v (2 ^ 140)) (hn : G.n ≤ 5) (cap : Capped G.W) {w N : ℕ} (hw : w ≤ 2 ^ 14) (hN : N ≤ 2 ^ 93)
    (H : HardKey T c C' ld A (κ * (1 / 2 ^ 102)) (κ * (1 / 2 ^ 73))) {rest} (h : ∀ r < G.W.qG, ∀ v', Low v' (2 ^ 139) →
      rest (c = .weak) ((toDealt T C' ld r).run A) v' (N + 2) ≤ κ * (1307 / 10 / 2 ^ 76)) :
    whole solvers T w c C' ld A v N rest ≤ κ * (172 / 2 ^ 76) := by
  obtain ⟨hR, hi, -⟩ := cap
  have W := work_le hn hw
  have M : calls G w N ≤ 2 ^ 113 := (Nat.mul_le_mul W (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
  have n : calls G w (calls G w N) ≤ 2 ^ 139 := (Nat.mul_le_mul W (show calls G w N + 2 ≤ 2 ^ 114 by omega)).trans (by norm_num)
  have L' : Low (v.under id (calls G w N)) (2 ^ 139) := L.under (fun _ h => h) (by omega)
  have L₁ : Low (v.under (max · (width G)) ((w + 1) * (N + 2))) (2 ^ 139) := L.under (fun _ h => max_le h (width_le hn))
    (by have := Nat.mul_le_mul (show w + 1 ≤ 2 ^ 15 by omega) (show N + 2 ≤ 2 ^ 94 by omega); omega)
  have z : 0 < G.W.qG := by omega
  have r := run_le hκ L' hn hi M n ((add_le_add (h 0 z _ L₁) (msis_le hκ H z)).trans (by linarith only [hκ])) (H.2 0 z).1 (H.2 0 z).2.1
  have o : 1 ≤ 8 := by norm_num
  have c₁ := L.collide 1 o (calls G w N) (by omega) (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H.1 (by linarith only [hκ]) (good_le hn)
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L' o n 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o (show calls G w N ≤ _ by omega) 126 u.1 u.2
  have a₁ := (over_le (Nat.mul_le_mul hi M) (s := 2 ^ 256) (c := 1 / 2 ^ 118) (by norm_num) (by norm_num)).2
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₄ := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 1 / 2 ^ 58) (by norm_num) ((add_le_add (add_le_add (add_le_add a₁ a₂) e₁) a₃).trans (by norm_num)) x₁ y₁
  simp only [whole, Solvers.terms, hR, sum_range_one]
  exact (root_at hκ (A := 1308 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c₁ s) r) t) (add_le_add e₂ a₄)).trans
      (by push_cast; linarith only [hκ])) x₂ y₂).trans (by linarith only [hκ])
end Rime.Bound
