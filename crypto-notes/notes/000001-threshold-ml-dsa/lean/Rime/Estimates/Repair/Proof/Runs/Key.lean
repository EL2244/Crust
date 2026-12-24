import Rime.Estimates.Repair.Proof.Bound.Small
import Rime.Estimates.Repair.Statement.Runs
open Common.Hop Rime.Estimates.Bound Rime.Estimates.Repair.Bound
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Runs
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Num (sqrt_le root_le exp_le rpow_near)
open Rime.Bound (root_at)
open Rime.Estimates.Bound (Low Few hop_le sum_le over_le square_le good_le row_caps work_small masked chosen HardBox)
open Rime.Estimates.Repair.Bound (Exact Cheap HardKey Route whole work_le)
theorem scale {g : ℕ} {κ : ℝ} (hg : 1 ≤ g) (hκ : 1 ≤ κ) : 1 ≤ (g : ℝ) * κ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) hκ
theorem root_split {κ σ a a₁ a₀ A x X : ℝ} (hκ : 1 ≤ κ) (hσ : κ ≤ σ) (h₁ : 0 ≤ a₁) (h₀ : 0 ≤ a₀) (hA : 0 ≤ A) (hs : a₁ + a₀ ≤ A ^ 2)
    (h : a ≤ σ * a₁ + κ * a₀) (x0 : 0 ≤ x) (hx : x ≤ X) : (√a + x) ^ 2 ≤ σ * (a₁ + 2 * X * A) + κ * (a₀ + X ^ 2) := by
  have s1 := hκ.trans hσ
  have s0 : 0 ≤ σ := by linarith
  have k0 : 0 ≤ κ := by linarith
  have b0 : 0 ≤ σ * a₁ + κ * a₀ := by positivity
  have r : √a ≤ √(σ * a₁ + κ * a₀) := sqrt_le_sqrt h
  have u : √(σ * a₁ + κ * a₀) ≤ σ * A := sqrt_le (by positivity) (by
    have e₁ : κ * a₀ ≤ σ * a₀ := mul_le_mul_of_nonneg_right hσ h₀
    have e₂ : σ * (a₁ + a₀) ≤ σ * A ^ 2 := mul_le_mul_of_nonneg_left hs s0
    have e₃ : σ * A ^ 2 ≤ σ * (σ * A ^ 2) := le_mul_of_one_le_left (by positivity) s1
    nlinarith)
  have X0 := x0.trans hx
  refine (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) x0) (add_le_add r hx) 2).trans ?_
  rw [add_sq, sq_sqrt b0]
  have := mul_le_mul_of_nonneg_right u X0
  have : X ^ 2 ≤ κ * X ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hκ
  nlinarith
theorem le_scale {g : ℕ} {κ : ℝ} (hg : 1 ≤ g) (hκ : 1 ≤ κ) : κ ≤ (g : ℝ) * κ :=
  le_mul_of_one_le_left (by linarith) (by exact_mod_cast hg)
variable {v : Gains} {κ : ℝ}
theorem masked_end (hκ : 1 ≤ κ) (L : Bound.Low v (2 ^ 138) (2 ^ 141)) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} {g : ℕ} (cap : Capped W g)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) {weak B N} (hN : N ≤ 2 ^ 94)
    (hG : Piece.problem ρ.dist ρ.family ((Rest.Core.toGrid (Rest.Core.Many.frame ρ W 512) (.claim weak)).run
      ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B))) ≤ κ * (1 / 2 ^ 73))
    (hS : ∀ v', Bound.Low v' (2 ^ 137) (2 ^ 141) → Rest.Core.endAdv (Rest.Core.Many.frame ρ W 512) v'
      ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B)) ≤ κ * (1 / 2 ^ 73) + 1 / 2 ^ 86) :
    masked C' chosen weak B v N ≤ κ * (7074 / 100 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨n10, -, -, k⟩ := row_caps ρ hl
  have n : Rest.Share.mine ρ N ≤ 2 ^ 111 := (Nat.mul_le_mul (work_small hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  have L' := L.under (B' := 2 ^ 137) (c := (max · 2)) (n₀ := Rest.Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega)
  obtain ⟨y₀, y⟩ := Num.many_end hκ L'.mild (by norm_num) hl hq few hG (hS _ L')
  have o : 1 ≤ 8 := by norm_num
  have b : Rest.Share.mine ρ N ≤ 2 ^ 138 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num)
    hop_le L (by norm_num) o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Rest.Share.drawn ρ W : ℝ) ≤ 2 ^ 68 * 1000 * 10 := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul ht k) n10
  have e : exp (1280 * Rest.Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 12 / 1000) :=
    exp_le ((show _ ≤ 1280 * (2 ^ 68 * 1000 * 10) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) y₀ y (by linarith only [hκ]) (by norm_num) (by norm_num)
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_at hκ (A := 841 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by linarith only [hκ])
variable [M : Caps] {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T} {A₀ : Still.Attacker T}
omit M in
theorem run_le (hκ : 1 ≤ κ) {S : Still.Keygen.Solvers} {B : ℕ} {E : ℝ} (L : Bound.Low v B E) (hE : E ≤ 3 * 2 ^ 142) (X : Exact v) (f : Few G)
    (hi : G.W.qRun ≤ 2 ^ 24) (hc : #(cover C') ≤ 56) {M n r : ℕ} (hB : n ≤ B) (u : S.toll G v M n ≤ 13 / 10 / 2 ^ 76) {x : ℝ}
    (hx : x ≤ κ * (7875 / 100 / 2 ^ 76))
    (k : ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run ((Still.Keygen.upper C' ld T r).run A₀))) ≤ κ * (1 / 2 ^ 102))
    (p : ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run ((Still.Keygen.upper C' ld T r).run A₀)) ()) ≤ κ * (1 / 2 ^ 102)) :
    S.run T c C' ld A₀ v M n r x ≤ κ * (1473 / 10 / 2 ^ 76) := by
  have κ0 : 0 ≤ κ := by linarith
  have hn := f.n
  have n2 : G.n ^ 2 ≤ 100 := Nat.pow_le_pow_left hn 2
  have o : 1 ≤ 8 := by norm_num
  have s₁ := sum_le (range (G.n ^ 2)) (m := 100) (fun j => sum_le univ (m := 2 ^ 24) (k j) (by positivity) (by simpa using hi))
    (by positivity) (by simpa using n2)
  have s₂ := sum_le (univ : Finset (HiddenKey G)) (m := 111) p (by positivity) (by
    have g := good_le hn
    have : Fintype.card {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ≤ 10 * 10 :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul g g)
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit] at g ⊢; omega)
  have eE (μ c : ℝ) (h0 : 0 ≤ μ) (h : μ ≤ c) : v.hideE 1 n μ ≤ 3 * 2 ^ 142 * c :=
    (L.hideE 1 o n hB μ h0).2.trans (mul_le_mul hE h h0 (by norm_num))
  have xL (μ : ℝ) (j : ℕ) (h0 : 0 ≤ μ) (h : μ ≤ 1 / 2 ^ (2 * j)) : v.hideX 1 n μ ≤ 2 ^ 78 / 2 ^ j :=
    (L.hideX 1 o n μ h0).2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ j) (by positivity)
      (h.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (le_of_eq (by ring)))
  have x0 (μ : ℝ) (h0 : 0 ≤ μ) : 0 ≤ v.hideX 1 n μ := (L.hideX 1 o n μ h0).1
  have w₁ := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num)
  have w₂ := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
  have w₃ := over_le n2 (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 252) by norm_num)
  have w₄ := over_le (Nat.mul_le_mul hc hi) (s := 2 ^ 256) (by norm_num) (show _ ≤ (1871 / 1000 / 2 ^ 114 : ℝ) ^ 2 by norm_num)
  have w₅ := over_le (le_refl 1) (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 192) by norm_num)
  have y₄ : v.hideX 1 n ((#(cover C') * G.W.qRun : ℕ) / 2 ^ 256) ≤ 1871 / 1000 / 2 ^ 38 :=
    (X n _ w₄.1).trans ((mul_le_mul_of_nonneg_left (sqrt_le (by positivity) w₄.2) (by norm_num)).trans (le_of_eq (by ring)))
  have b₁ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₂ := square_le (show G.n ^ 2 + G.n + 1 ≤ 111 by omega) (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₃ := square_le n2 (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₄ := square_le (Nat.mul_le_mul hc hi) (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 190) (by norm_num) (by norm_num)
  have b₅ := square_le (le_refl 1) (s := 2 * 2 ^ 384) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₁ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  simp only [Still.Keygen.Solvers.run, Still.Keygen.hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (root_at hκ (A := 1026 / 100 / 2 ^ 38) (X := 1873 / 1000 / 2 ^ 38) (by norm_num) ?_
    (add_nonneg (x0 _ w₁.1) (add_nonneg (x0 _ w₁.1) (add_nonneg (x0 _ w₂.1) (add_nonneg (x0 _ w₃.1)
      (add_nonneg (x0 _ w₄.1) (x0 _ w₅.1)))))) ?_).trans (by linarith only [hκ])
  · exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx s₁) s₂) u) a₁)
      (add_le_add (add_le_add (eE _ _ w₁.1 w₁.2) b₁) (add_le_add (add_le_add (eE _ _ w₁.1 w₁.2) b₁)
        (add_le_add (add_le_add (eE _ _ w₂.1 w₂.2) b₂) (add_le_add (add_le_add (eE _ _ w₃.1 w₃.2) b₃)
          (add_le_add (add_le_add (eE _ _ w₄.1 w₄.2) b₄) (add_le_add (eE _ _ w₅.1 w₅.2) b₅))))))).trans (by push_cast; linarith only [hκ])
  · exact (add_le_add (xL _ 244 w₁.1 w₁.2) (add_le_add (xL _ 244 w₁.1 w₁.2) (add_le_add (xL _ 126 w₂.1 w₂.2)
      (add_le_add (xL _ 252 w₃.1 w₃.2) (add_le_add y₄ (xL _ 192 w₅.1 w₅.2)))))).trans (by norm_num)
theorem low_le (hκ : 1 ≤ κ) {S : Still.Keygen.Solvers} {B : ℕ} (L : Bound.Low v B (3 * 2 ^ 142)) (X : Exact v) (f : Few G) {g : ℕ} (hg : 1 ≤ g) (cap : Capped G.W g)
    (hc : #(cover C') ≤ 56) (toll : ∀ v' B', Bound.Low v' B' (3 * 2 ^ 142) → ∀ M n, M ≤ 2 ^ 119 → n + 2 ^ 127 ≤ B' → S.toll G v' M n ≤ 13 / 10 / 2 ^ 76)
    {w N : ℕ} (hw : Still.Keygen.work G w ≤ 28801088) (hN : N ≤ 2 ^ 94 + 4)
    (hB : Still.Keygen.calls G w (Still.Keygen.calls G w N) + 2 ^ 127 + 8 * Still.Keygen.calls G w N ≤ B)
    (H : ∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.toEuf T).run A₀)) ≤ κ * (1 / 2 ^ 102)) {x : ℕ → ℝ}
    (hx : ∀ r < G.W.qG, x r ≤ κ * (7875 / 100 / 2 ^ 76))
    (k : ∀ r < G.W.qG, ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run ((Still.Keygen.upper C' ld T r).run A₀))) ≤ κ * (1 / 2 ^ 102))
    (p : ∀ r < G.W.qG, ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run ((Still.Keygen.upper C' ld T r).run A₀)) ()) ≤ κ * (1 / 2 ^ 102)) :
    S.terms T c C' ld w A₀ v N x ≤ g * κ * (14734 / 100 / 2 ^ 76) := by
  have κ0 : 0 ≤ κ := by linarith
  obtain ⟨hR, hi, -⟩ := cap
  have hn := f.n
  have o : 1 ≤ 8 := by norm_num
  have hM : Still.Keygen.calls G w N ≤ 2 ^ 119 := by
    have := Nat.mul_le_mul hw (show N + 2 ≤ 2 ^ 94 + 6 by omega); unfold Still.Keygen.calls; omega
  have L' : Bound.Low (v.under id (Still.Keygen.calls G w N)) (Still.Keygen.calls G w (Still.Keygen.calls G w N) + 2 ^ 127)
      (3 * 2 ^ 142) := L.under (fun _ h => h) hB
  have r : ∑ r ∈ range G.W.qG, S.run T c C' ld A₀ (v.under id (Still.Keygen.calls G w N)) (Still.Keygen.calls G w N)
      (Still.Keygen.calls G w (Still.Keygen.calls G w N)) r (x r) ≤ g * κ * (1473 / 10 / 2 ^ 76) := by
    refine (sum_le_card_nsmul _ _ (κ * (1473 / 10 / 2 ^ 76)) fun r hr => ?_).trans ?_
    · have z := mem_range.1 hr
      exact run_le hκ L' le_rfl (X.under _) f hi hc (Nat.le_add_right _ _) (toll _ _ L' _ _ hM le_rfl) (hx r z) (k r z) (p r z)
    · rw [card_range, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)
  have hσ := le_scale hg hκ
  have c₁ := L.collide 1 o (Still.Keygen.calls G w N) (by omega) (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H (by positivity) (good_le hn)
  have m₁ := over_le (Nat.mul_le_mul hi hM) (s := 2 ^ 256) (c := 1 / 2 ^ 113) (by norm_num) (by norm_num)
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have w₁ := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num)
  have e₁ := (L'.hideE 1 o _ (Nat.le_add_right _ _) _ w₁.1).2.trans (mul_le_mul_of_nonneg_left w₁.2 (by norm_num))
  have y₁ := (L'.hideX 1 o (Still.Keygen.calls G w (Still.Keygen.calls G w N)) _ w₁.1)
  have y₁' : (v.under id (Still.Keygen.calls G w N)).hideX 1 (Still.Keygen.calls G w (Still.Keygen.calls G w N))
      (G.W.qRun / 2 ^ 512) ≤ 1 / 2 ^ 166 :=
    y₁.2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 244) (by positivity)
      (w₁.2.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (by norm_num))
  have t := root_le (A := 1 / 2 ^ 56) (by norm_num) ((add_le_add (add_le_add (add_le_add m₁.2 a₂) e₁) a₃).trans (by norm_num)) y₁.1 y₁'
  simp only [Still.Keygen.Solvers.terms]
  refine (add_le_add (add_le_add (add_le_add c₁ s) r) t).trans ?_
  generalize (g : ℝ) * κ = σ at hσ ⊢
  push_cast; linarith only [hσ, hκ]

variable {p : Route}
theorem msis_le (hκ : 1 ≤ κ) {ε : ℝ} (H : HardKey p T c C' ld A ε (κ * (1 / 2 ^ 73))) {r : ℕ} (hr : r < G.W.qG) :
    (if c = .strong then Strong.msis ((Sess.toMsis T C').run ((p.S.toDealt T C' ld r).run A)) else 0) ≤ κ * (1 / 2 ^ 73) := by
  split_ifs with h
  exacts [(H.2.2 r hr).2.2 h, by linarith only [hκ]]
theorem hardKey_mono {ε ε' δ : ℝ} (e : ε ≤ ε') (H : HardKey p T c C' ld A ε δ) : HardKey p T c C' ld A ε' δ :=
  ⟨fun i => (H.1 i).trans e, fun i j => ⟨(H.2.1 i j).1.trans e, (H.2.1 i j).2.trans e⟩, fun r hr =>
    ⟨fun j i => ((H.2.2 r hr).1 j i).trans e, fun i => ((H.2.2 r hr).2.1 i).trans e, (H.2.2 r hr).2.2⟩⟩
theorem whole_small (hκ : 1 ≤ κ) (L : Bound.Low v (3 * 2 ^ 142 - 2 ^ 128) (3 * 2 ^ 142)) (L₀ : Bound.Low v (2 ^ 140) (2 ^ 141)) (X : Exact v)
    (f : Few G) (hp : p.width G ≤ 8) (toll : Cheap p.S) {g : ℕ} (hg : 1 ≤ g) (cap : Capped G.W g) (mv : Bound.Moved) (hc : #(cover C') ≤ 56)
    {w N : ℕ} (hw : w ≤ 2 ^ 16) (hN : N ≤ 2 ^ 93) (H : HardKey p T c C' ld A (κ * (1 / 2 ^ 102)) (κ * (1 / 2 ^ 73))) {rest}
    (h : ∀ r < G.W.qG, ∀ v', Bound.Low v' (2 ^ 139) (2 ^ 141) → rest (c = .weak) ((p.S.toDealt T C' ld r).run A) v' (N + 2) ≤
      κ * (7075 / 100 / 2 ^ 76)) :
    Bound.whole p T w c C' ld A v N rest ≤ g * κ * (1723 / 10 / 2 ^ 76) + κ * (129 / 2 ^ 76) := by
  have κ0 : 0 ≤ κ := by linarith
  have cap' := cap
  obtain ⟨hR, hi, -⟩ := cap
  obtain ⟨hNn, hNe, hNg, hNb, hNt⟩ := mv
  have hn := f.n
  have W := work_le f hw
  have o : 1 ≤ 8 := by norm_num
  have hn₀ : (8 * G.n + 16) * (N + 2) ≤ 96 * (2 ^ 93 + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hM : Still.Keygen.calls G w (2 * (N + 2)) ≤ 28801088 * (2 ^ 94 + 6) := by
    have := Nat.mul_le_mul W (show 2 * (N + 2) + 2 ≤ 2 ^ 94 + 6 by omega); unfold Still.Keygen.calls; omega
  have hK : Still.Keygen.calls G w (Still.Keygen.calls G w (2 * (N + 2))) ≤ 28801088 * (28801088 * (2 ^ 94 + 6) + 2) := by
    have := Nat.mul_le_mul W (show Still.Keygen.calls G w (2 * (N + 2)) + 2 ≤ 28801088 * (2 ^ 94 + 6) + 2 by omega)
    show Still.Keygen.work G w * (Still.Keygen.calls G w (2 * (N + 2)) + 2) ≤ _
    exact this
  have hC : Keygen.calls G w N ≤ 3 * 28801088 * (2 ^ 93 + 2) := by
    have := Nat.mul_le_mul (show Keygen.work G w ≤ 3 * 28801088 by unfold Keygen.work; omega)
      (show N + 2 ≤ 2 ^ 93 + 2 by omega)
    unfold Keygen.calls; omega
  have L₁ := L.under (c := id) (n₀ := (8 * G.n + 16) * (N + 2))
    (B' := Still.Keygen.calls G w (Still.Keygen.calls G w (2 * (N + 2))) + 2 ^ 127 + 8 * Still.Keygen.calls G w (2 * (N + 2)))
    (fun _ h => h) (by omega)
  have L₂ : Bound.Low (v.under (max · (p.width G)) ((w + 1) * (N + 2))) (2 ^ 139) (2 ^ 141) := L₀.under (fun _ h => max_le h hp)
    (by have := Nat.mul_le_mul (show w + 1 ≤ 2 ^ 17 by omega) (show N + 2 ≤ 2 ^ 94 by omega); omega)
  have lo := low_le hκ (S := p.S.low) (A₀ := (Moves.toStill T).run A) L₁ (X.under _) f hg cap' hc
    (fun v' B' L' M n hM hn => toll G v' M n B' f hi L' hM hn) W (by omega) le_rfl
    (fun i => by have := H.1 i; rwa [Keygen.Solvers.toEuf, composes] at this)
    (fun r hr => (add_le_add (h r hr _ L₂) (msis_le hκ H hr)).trans (by linarith only [hκ]))
    (fun r hr j i => by have := (H.2.2 r hr).1 j i; rwa [Keygen.upper, composes] at this)
    (fun r hr i => by have := (H.2.2 r hr).2.1 i; rwa [Keygen.upper, composes] at this)
  have s := sum_le (range M.keys) (m := 2 ^ 24) (fun i => sum_le (range M.perKey) (m := 2 ^ 8)
    (fun j => add_le_add (H.2.1 i j).1 (H.2.1 i j).2) (by positivity) (by simpa using hNb)) (by positivity) (by simpa using hNe)
  have c₁ := L.collide 1 o _ (hC.trans (by norm_num)) (1 / 2 ^ 512) (by norm_num)
  have g₁ := over_le (show M.messages + M.restores ≤ 2 ^ 25 by omega) (s := 2 ^ 256) (c := 1 / 2 ^ 231) (by norm_num) (by norm_num)
  have g₂ := square_le (show N + 1 ≤ 2 ^ 94 by omega) (s := 2 ^ 512) (c := 1 / 2 ^ 320) (by norm_num) (by norm_num)
  have u₁ := over_le (show G.n + M.devices ≤ 2 ^ 25 by omega) (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 / 2 ^ 115 : ℝ) ^ 2 by norm_num)
  have u₂ := over_le hNg (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 / 2 ^ 116 : ℝ) ^ 2 by norm_num)
  have u₃ := over_le hNg (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 / 2 ^ 244 : ℝ) ^ 2 by norm_num)
  have eE (μ c : ℝ) (h0 : 0 ≤ μ) (h : μ ≤ c) : v.hideE 1 (Keygen.calls G w N) μ ≤ 3 * 2 ^ 142 * c :=
    (L.hideE 1 o _ (hC.trans (by norm_num)) μ h0).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have xE (μ A : ℝ) (h0 : 0 ≤ μ) (hA : 0 ≤ A) (h : μ ≤ A ^ 2) : v.hideX 1 (Keygen.calls G w N) μ ≤ 2 ^ 76 * A :=
    (X _ μ h0).trans (mul_le_mul_of_nonneg_left (sqrt_le hA h) (by norm_num))
  have x0 (μ : ℝ) (h0 : 0 ≤ μ) : 0 ≤ v.hideX 1 (Keygen.calls G w N) μ := (L.hideX 1 o _ μ h0).1
  have d₁ := square_le (show G.n + M.devices ≤ 2 ^ 25 by omega) (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d₂ := square_le hNg (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d₃ := square_le hNg (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  simp only [Bound.whole, Keygen.Solvers.terms, Keygen.hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hσ := le_scale hg hκ
  generalize (g : ℝ) * κ = σ at hσ lo ⊢
  refine (root_split hκ hσ (a₁ := 14734 / 100 / 2 ^ 76) (a₀ := 1281 / 10 / 2 ^ 76) (A := 166 / 10 / 2 ^ 38) (X := 751 / 1000 / 2 ^ 38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (add_nonneg (x0 _ u₁.1) (add_nonneg (x0 _ u₂.1) (x0 _ u₃.1))) ?_).trans (by linarith only [hσ, hκ])
  · exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add lo c₁) s) g₁.2) g₂)
      (add_le_add (add_le_add (eE _ _ u₁.1 u₁.2) d₁) (add_le_add (add_le_add (eE _ _ u₂.1 u₂.2) d₂)
        (add_le_add (eE _ _ u₃.1 u₃.2) d₃)))).trans (by push_cast; linarith only [hσ, hκ])
  · exact (add_le_add (xE _ _ u₁.1 (by norm_num) u₁.2) (add_le_add (xE _ _ u₂.1 (by norm_num) u₂.2)
      (xE _ _ u₃.1 (by norm_num) u₃.2))).trans (by norm_num)
end Rime.Estimates.Repair.Runs
