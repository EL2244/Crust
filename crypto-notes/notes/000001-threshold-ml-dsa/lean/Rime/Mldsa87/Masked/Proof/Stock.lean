import Rime.Mldsa87.Masked.Proof.Bound.Fit
import Rime.Mldsa87.Masked.Proof.Bound.Small
import Rime.Mldsa87.Masked.Proof.Box.Pass
import Rime.Mldsa87.Masked.Statement.Stock
import Rime.Mldsa87.Masked.Witness.Live.Toy
import Rime.Mldsa87.Witness.Live.Win
open Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Constants Rime.Mldsa87.MaskedForm.Core Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Bound.Stock
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Core
variable {v : Gains} {B : ℕ}
theorem stock_sizes : ∀ ρ ∈ allowed, ρ.dist = .uniform → ρ.t * ρ.K ≤ 430 := by decide +kernel
theorem stock_entries : ∀ x ∈ Num.entries, x.1.dist = .uniform → (∀ y ∈ x.2.lam, y.1 ≤ 37100) ∧ x.2.flip ≤ 3453 :=
  Num.entries_of fun x h _ _ _ u => ((by decide +kernel : ∀ x ∈ rows.zip Num.table, x.1.dist ≠ .uniform ∨ x.2.lam.all (·.1 ≤ 37100) ∧ x.2.flip ≤ 3453) x h).elim
    (absurd u) fun k => ⟨fun y m => of_decide_eq_true (List.all_eq_true.1 k.1 y m), k.2⟩
theorem end_le (L : Low v B) (hB : 2 ^ 90 ≤ B) {F : Core.Frame} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480) {E}
    (h : selfTarget ((toSis F).run E) ≤ 1 / 2 ^ 75 ∨ forge (fun _ => unif _) (rename ((toMu F).run E)) ≤ 1 / 2 ^ 75) :
    endAdv F v E ≤ 201 / 100 / 2 ^ 76 := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (h.trans (by norm_num))
  · have f := (L.under (B' := 2) (n₀ := 16 * ((F.tries + 1) * F.na) + 16) (c := id) (fun _ h => h) (by
      have := (Nat.mul_le_mul (show F.tries + 1 ≤ 2 ^ 9 by omega) hn).trans (show 2 ^ 9 * 2 ^ 72 ≤ 2 ^ 81 by norm_num)
      generalize (F.tries + 1) * F.na = m at this ⊢
      exact le_trans (by norm_num at this ⊢; linarith) hB)).factor 2
      (by norm_num) 2 le_rfl (2 ^ 512)
    exact (min_le_right _ _).trans ((add_le_add h f).trans (by norm_num))
theorem unset_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {F : Core.Frame} {φ : Figures} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480)
    (he : φ.e = ec) (hc : φ.cell = Constants.cell) {E} (st : endAdv F v E ≤ 201 / 100 / 2 ^ 76) :
    0 ≤ unsetBound F φ v E ∧ unsetBound F φ v E ≤ 203 / 100 / 2 ^ 76 := by
  refine ⟨by unfold unsetBound; exact add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sqrt_nonneg _))) (sq_nonneg _)), ?_⟩
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 81 := by rw [ht]; omega
  obtain ⟨a, b, c⟩ := fresh_le L hB hm
  simp only [unsetBound, he, hc]
  generalize F.na * (F.tries + 1) = m at *
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have μ0 : 0 ≤ 2 * (m : ℝ) * ec * Constants.cell := by rw [mul_assoc]; exact mul_nonneg (by positivity) tiny.1
  have μ : 2 * (m : ℝ) * ec * Constants.cell ≤ 1 / 2 ^ 417 := by
    rw [mul_assoc]; exact (mul_le_mul (mul_le_mul_of_nonneg_left m' zero_le_two) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  obtain ⟨x0, x1⟩ := L.hideX 1 (by norm_num) 8 _ μ0
  obtain ⟨e0, e1⟩ := L.hideE 1 (by norm_num) 8 (by omega) _ μ0
  have x2 := x1.trans (mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 198) (by norm_num) (μ.trans (by norm_num))) (by norm_num))
  have e2 := e1.trans (mul_le_mul_of_nonneg_left μ (by norm_num))
  rw [abs_of_nonneg x0, abs_of_nonneg e0]
  generalize v.hideX 1 8 _ = x at *
  generalize v.hideE 1 8 _ = e at *
  have r := root_le (A := 142 / 100 / 2 ^ 38) (by norm_num) ((add_le_add st c).trans (by norm_num)) a b
  have s : √(1 + e) ≤ 2 := sqrt_le zero_le_two (by linarith [show (2 : ℝ) ^ 141 * (1 / 2 ^ 417) ≤ 1 by norm_num])
  have t : x * √(1 + e) ≤ 2 ^ 78 * (1 / 2 ^ 198) * 2 := mul_le_mul x2 s (sqrt_nonneg _) (by norm_num)
  have u : x ^ 2 ≤ (2 ^ 78 * (1 / 2 ^ 198)) ^ 2 := pow_le_pow_left₀ x0 x2 2
  refine (add_le_add r (add_le_add (add_le_add e2 (show 2 * x * √(1 + e) ≤ 2 * (2 ^ 78 * (1 / 2 ^ 198) * 2) by linarith)) u)).trans ?_
  norm_num
theorem ending_le {flip : ℕ} (hf : flip ≤ 3453) {x U : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 75) (u0 : 0 ≤ U) (u1 : U ≤ 203 / 100 / 2 ^ 76) (weak) :
    0 ≤ Num.ending flip x U weak ∧ Num.ending flip x U weak ≤ 902 / 100 / 2 ^ 76 := by
  have f : (flip : ℝ) ≤ 3453 := by exact_mod_cast hf
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (1 / 2 ^ 75 + 1 / 2 ^ 249 + (1 + 1 / 2 ^ 35) *
      (3453 / 1000 * ((1 + 1 / 2 ^ 19) * (203 / 100 / 2 ^ 76)) + 1 / 2 ^ 437)) by gcongr).trans (by norm_num)⟩
  · simp only [Num.ending, if_true]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (1 / 2 ^ 75 + 1 / 2 ^ 249 + 203 / 100 / 2 ^ 76) by gcongr).trans (by norm_num)⟩
theorem plain_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {P X : ℝ} {k Λ o m : ℕ} (hP : P = 1) (ho : o = 1024) (hk : k ≤ 431) (hΛ : Λ ≤ 37100)
    (hm : m ≤ 2 ^ 72) (x0 : 0 ≤ X) (x1 : X ≤ 903 / 100 / 2 ^ 76) : Num.plain P k Λ o X v m ≤ 139 / 10 / 2 ^ 76 := by
  subst hP ho
  obtain ⟨a, b, c⟩ := fresh_le L hB (hm.trans (by norm_num))
  have k' : (k : ℝ) ≤ 431 := by exact_mod_cast hk
  have Λ' : (Λ : ℝ) ≤ 37100 := by exact_mod_cast hΛ
  have e₁ : exp (k / 94000) ≤ 1 / (1 - 431 / 94000) := exp_le (by linarith) (by norm_num) (by norm_num)
  have e₂ : exp (Λ / 100 / (1024 : ℕ)) ≤ 1445 / 1000 :=
    (exp_parts (y := 2265 / 100000) 16 (by push_cast; linarith) (by norm_num) (by norm_num)).trans (by norm_num)
  have r₁ := rpow_by (η := 1 / (1024 : ℕ)) (E := 1052 / 1000) 73 x0 x1 (by norm_num) (by norm_num) (by norm_num)
    ((exp_parts (y := 309 / 100000) 16 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  have r₂ := root_le (A := 371 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (mul_le_mul e₂ r₁ (rpow_nonneg x0 _) (by norm_num)) c).trans (by norm_num)) a b
  have r₃ := rpow_by (c := 1377 / 100 / 2 ^ 76) (η := 1 / 16384) 73 (sq_nonneg _) (r₂.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (exp_le (y := 31 / 10000) (by norm_num) (by norm_num) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul e₁ r₃ (rpow_nonneg (sq_nonneg _) _) (by norm_num)))
    (by norm_num)).trans (by norm_num)
theorem many_le (pl : Num.Plain) (L : Low v B) (hB : 2 ^ 90 ≤ B) {ρ : Row} (hl : ρ ∈ allowed) (st : ρ.dist = .uniform) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64)
    (hC : W.C.card < ρ.t) {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (H : StockBox (Many.frame ρ W 480) weak ((Many.toIdeal C').run D) (1 / 2 ^ 75)) :
    let y := Many.bound C' (figMasked ρ (chosen ρ).a) (ec - 1) (fR (ofRow ρ) (chosen ρ).a (ofRow ρ).bmax) 480 v D weak
    0 ≤ y ∧ y ≤ 139 / 10 / 2 ^ 76 := by
  obtain ⟨k, -, -, t⟩ := sizesMasked ρ hl
  have P := passRate_stock st W
  have hB' : 2 ^ 85 ≤ B := by omega
  have most := stock_sizes ρ hl st
  obtain ⟨x, hx⟩ := Num.entry_of ρ hl
  obtain ⟨l, f⟩ := stock_entries _ hx st
  have o : Num.order (_, x).1 false = 1024 := if_pos st
  have n := (Nat.mul_le_mul hq k).trans (show 2 ^ 64 * 240 ≤ 2 ^ 72 by norm_num)
  obtain ⟨u0, u1⟩ := unset_le (F := Many.frame _ W 480) (φ := figMasked _ (Num.order _ false)) L hB' n rfl rfl rfl (end_le L hB n rfl H.2)
  have m (d : PieceDist) (e : d = .uniform) (E) (h : mlweAt stockKey E ≤ 1 / 2 ^ 75) : mlweAt d.exact E ≤ 1 / 2 ^ 75 := by
    rw [e, PieceDist.exact]; exact h
  obtain ⟨e0, e1⟩ := ending_le f (abs_nonneg _) (m _ st _ H.1) u0 u1 weak
  obtain ⟨len, pl⟩ := pl.2 _ hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L hB' (n.trans (by norm_num))).1
  replace most := (Nat.mul_le_mul_right _ (min_le_left _ _ : Many.most _ W ≤ _)).trans most
  refine ⟨mul_nonneg (by rw [P]; norm_num) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))), ?_⟩
  rw [chosen_order]
  exact this.trans (plain_le L hB' P o (Nat.succ_le_succ most) (l _ (List.getElem_mem c)) n (mul_nonneg (by norm_num) e0)
    ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by norm_num)))
section
variable {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
def Exact (v : Gains) : Prop := ∀ n μ, 0 ≤ μ → v.hideX 1 n μ ≤ 2 ^ 76 * √μ
theorem exact_looks {q d h N : ℕ} (w : Within q d h N) : Exact (looks q d h) := fun n μ hμ => by
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w.2.2.1
  show 2 * √(((1 : ℕ) : ℝ) * d * q * μ) ≤ 2 ^ 76 * √μ
  have s : √(((1 : ℕ) : ℝ) * d * q * μ) ≤ √(2 ^ 150 * μ) :=
    Real.sqrt_le_sqrt (by rw [Nat.cast_one, one_mul]; exact mul_le_mul_of_nonneg_right dq hμ)
  have r : √((2 : ℝ) ^ 150) = 2 ^ 75 := by
    rw [show (2 : ℝ) ^ 150 = (2 ^ 75) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 150 by norm_num) μ, r] at s
  linarith [Real.sqrt_nonneg μ]
theorem Exact.under (X : Exact v) (n₀ : ℕ) : Exact (v.under id n₀) := fun n μ hμ => X (n + 1 * n₀) μ hμ
theorem stock_n : ∀ ρ ∈ allowed, ρ.dist = .uniform → ρ.n ≤ 5 := by decide +kernel
theorem run_le (L : Low v B) (X : Exact v) (h5 : G.n ≤ 5) (hi : G.W.qRun ≤ 2 ^ 24) {M n r : ℕ} (hM : M ≤ 2 ^ 117) (hB : n ≤ B) {x : ℝ} (hx : x ≤ 17 / 2 ^ 76)
    (k : ∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((Keygen.upper C' ld T r).run A))) ≤ 1 / 2 ^ 102)
    (p : ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((Keygen.upper C' ld T r).run A)) ()) ≤ 1 / 2 ^ 102) :
    solvers.run T c C' ld A v M n r x ≤ 27 / 2 ^ 76 := by
  have hn : G.n ≤ 8 := h5.trans (by norm_num)
  have n2 : G.n ^ 2 ≤ 25 := Nat.pow_le_pow_left h5 2
  have s₁ := sum_le (range (G.n ^ 2)) (m := 25) (fun j => sum_le univ (m := 2 ^ 24) (k j) (by norm_num) (by simpa using hi))
    (by norm_num) (by simpa using n2)
  have s₂ := sum_le (univ : Finset (HiddenKey G)) (m := 73) p (by norm_num) (by
    have g := good_le hn
    have : Fintype.card {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ≤ 8 * 8 :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul g g)
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit] at g ⊢; omega)
  have f : (#G.W.C + 1 : ℝ) * v.factor (width G) n (2 ^ 512) ≤ 9 * (2 ^ 429 / (2 ^ 512 : ℕ)) := by
    have : (#G.W.C : ℝ) ≤ 8 := by have := card_le_univ G.W.C; simp only [Fintype.card_fin] at this; exact_mod_cast this.trans hn
    exact (mul_le_mul_of_nonneg_left (L.factor _ (width_le hn) n hB _) (by positivity)).trans (by gcongr; linarith)
  have a₁ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₂ := (over_le (show G.W.qRun * M + 1 ≤ 2 ^ 142 by have := Nat.mul_le_mul hi hM; omega) (s := 2 ^ 256) (c := 1 / 2 ^ 114)
    (by norm_num) (by norm_num)).2
  have o : 1 ≤ 16 := by norm_num
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L o hB 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num); hop_le L o hB 126 u.1 u.2
  obtain ⟨x₃, y₃, e₃⟩ := let u := over_le n2 (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L o hB 244 u.1 u.2
  obtain ⟨x₄, -, e₄⟩ := let u := over_le hi (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 116) by norm_num); hop_le L o hB 116 u.1 u.2
  have y₄ := let u := over_le hi (s := 2 ^ 256) (by norm_num) (show _ ≤ ((1 : ℝ) / 2 ^ 116) ^ 2 by norm_num)
    (X n _ u.1).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by norm_num, u.2⟩) (by norm_num))
  obtain ⟨x₅, y₅, e₅⟩ := let u := over_le (le_refl 1) (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 192) by norm_num); hop_le L o hB 192 u.1 u.2
  have b₁ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₂ := square_le (show G.n ^ 2 + G.n + 1 ≤ 73 by omega) (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₃ := square_le n2 (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₄ := square_le hi (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have b₅ := square_le (le_refl 1) (s := 2 * 2 ^ 384) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  simp only [Solvers.run, solvers, hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (root_le (A := 484 / 100 / 2 ^ 38) (X := 252 / 1000 / 2 ^ 38) (by norm_num) ?_
    (add_nonneg x₁ (add_nonneg x₁ (add_nonneg x₂ (add_nonneg x₃ (add_nonneg x₃ (add_nonneg x₄ x₅)))))) ?_).trans (by norm_num)
  · exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx s₁) s₂) f) a₁) a₂) (add_le_add (add_le_add e₁ b₁)
      (add_le_add (add_le_add e₁ b₁) (add_le_add (add_le_add e₂ b₂) (add_le_add (add_le_add e₃ b₃) (add_le_add (add_le_add e₃ b₃)
        (add_le_add (add_le_add e₄ b₄) (add_le_add e₅ b₅)))))))).trans (by norm_num)
  · exact (add_le_add y₁ (add_le_add y₁ (add_le_add y₂ (add_le_add y₃ (add_le_add y₃ (add_le_add y₄ y₅)))))).trans (by norm_num)
theorem whole_small (L : Low v (3 * 2 ^ 140)) (X : Exact v) (h5 : G.n ≤ 5) (cap : Capped G.W) {w N : ℕ} (hw : w ≤ 10000) (hN : N ≤ 2 ^ 93)
    (H : HardKey T c C' ld A (1 / 2 ^ 102) (1 / 2 ^ 75)) {rest} (h : ∀ r < G.W.qG, ∀ v', Low v' (2 ^ 141) →
      rest (c = .weak) ((toDealt T C' ld r).run A) v' (N + 2) ≤ 15 / 2 ^ 76) : whole solvers T w c C' ld A v N rest ≤ 28 / 2 ^ 76 := by
  obtain ⟨hR, hi, -⟩ := cap
  have hn : G.n ≤ 8 := h5.trans (by norm_num)
  have W := work_le hn hw
  have M : calls G w N ≤ 2 ^ 117 := (Nat.mul_le_mul W (show N + 2 ≤ 2 ^ 93 + 2 by omega)).trans (by norm_num)
  have n : calls G w (calls G w N) ≤ 2 ^ 141 := (Nat.mul_le_mul W (show calls G w N + 2 ≤ 2 ^ 117 + 2 by omega)).trans (by norm_num)
  have L' : Low (v.under id (calls G w N)) (2 ^ 141) := L.under (fun _ h => h) (by omega)
  have L₁ : Low (v.under (max · (width G)) ((w + 1) * (N + 2))) (2 ^ 141) := L.under (fun _ h => max_le h (width_le hn))
    (by have := Nat.mul_le_mul (show w + 1 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega); omega)
  have z : 0 < G.W.qG := by omega
  have r := run_le L' (X.under _) h5 hi M n ((add_le_add (h 0 z _ L₁) (msis_le H z)).trans (by norm_num)) (H.2 0 z).1 (H.2 0 z).2.1
  have o : 1 ≤ 16 := by norm_num
  have c₁ := L.collide 1 o (calls G w N) (by omega) (1 / 2 ^ 512) (by norm_num)
  have s := sum_le univ H.1 (by norm_num) (good_le hn)
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 244) by norm_num); hop_le L' o n 244 u.1 u.2
  obtain ⟨x₂, y₂, e₂⟩ := let u := over_le hn (s := 2 ^ 256) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 126) by norm_num)
    hop_le L o (show calls G w N ≤ _ by omega) 126 u.1 u.2
  have a₁ := (over_le (Nat.mul_le_mul hi M) (s := 2 ^ 256) (c := 1 / 2 ^ 114) (by norm_num) (by norm_num)).2
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₄ := square_le hn (s := 2 * 2 ^ 256) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have t := root_le (A := 1 / 2 ^ 56) (by norm_num) ((add_le_add (add_le_add (add_le_add a₁ a₂) e₁) a₃).trans (by norm_num)) x₁ y₁
  simp only [whole, Solvers.terms, hR, sum_range_one]
  exact (root_le (A := 521 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (add_le_add (add_le_add (add_le_add c₁ s) r) t) (add_le_add e₂ a₄)).trans (by norm_num)) x₂ y₂).trans (by norm_num)
end
theorem masked_small (pl : Num.Plain) (L : Low v (2 ^ 141)) {ρ : Row} (hl : ρ ∈ allowed) (st : ρ.dist = .uniform) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : StockBox (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) (1 / 2 ^ 75)) :
    masked C' (chosen ρ) weak B v N ≤ 15 / 2 ^ 76 := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n8, -⟩ := sizesMasked ρ hl
  have n : Share.mine ρ N ≤ 2 ^ 109 := (Nat.mul_le_mul (workMasked hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := many_le (B := 2 ^ 140) pl
    (L.under (c := (max · 2)) (n₀ := Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega)) (by norm_num) hl st hq few box
  have o : 1 ≤ 16 := by norm_num
  have b : Share.mine ρ N ≤ 2 ^ 141 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Share.drawn ρ W : ℝ) ≤ 1920 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul ht k) n8).trans (by norm_num)
  have e : exp (1792 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 33 / 10000) :=
    exp_le ((show _ ≤ 1792 * (1920 * 2 ^ 68) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_by (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) 73 y₀ y (by norm_num) (by norm_num) (by norm_num)
    (exp_le (y := 2 / 10000) (by norm_num) (by norm_num) (by norm_num))
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_le (A := 375 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by norm_num)) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by norm_num)
theorem sized (Q : Quantum) (pl : Num.Plain) : SizedStock := by
  intro ρ hl st W C' ld A q d h N f cap ⟨w, a, s⟩ c H H'
  obtain ⟨k, n8, t1, -⟩ := sizesMasked ρ hl
  have hN := w.2.2.2.2
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; change #C'.1 < ρ.t; omega)
  have u := Q ρ hl W C' ld (chosen ρ) f chosen_ok A q d h N a s
  have b : termsMasked solvers C' (chosen ρ) c ld A.shadow (looks q d h) N ≤ 28 / 2 ^ 76 :=
    whole_small (low_looks w) (exact_looks w) (stock_n ρ hl st) cap (workMasked hl) hN H fun r hr v' L => masked_small pl L hl st cap few (by omega) (H' r hr)
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by norm_num)), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by norm_num))⟩

theorem kept_two (m : ℕ) : Strings.kept (fun _ _ => 34) m = .replicate 1088 2 := by
  simp only [Strings.kept]; decide +kernel
theorem bounded_zero : stockPiece (fun _ _ => 34) = some 0 := by
  have g (j : ℕ) (h : j < 256) : (List.replicate 1088 2).getD j 0 = 2 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  rw [stockPiece, if_pos fun m _ => by rw [kept_two, List.length_replicate]; norm_num]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;>
    · simp only [kept_two, g _ (Nat.mod_lt _ (by norm_num))]; rfl
def stockF : Prf := fun _ p _ _ => if p = 7 then fun _ => 34 else 0
attribute [local irreducible] keyCheck
open Rime.Mldsa87.Live (toyWorld lead_some toy_verifies) in
theorem met : MetStock := fun ρ hl st => by
  obtain ⟨-, n8, t1, -⟩ := sizesMasked ρ hl
  have tn := (row_sizes ρ hl).2.1
  have z := Live.keyCheck_zero ρ.nb ρ.nom _ _ (Live.piece_rows ρ hl).2.1
  let h : Fin ρ.n := ⟨0, by omega⟩
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (s := univ.erase h) (n := ρ.t - 1)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have f : (Live.rowToy ρ C h stockF).Fit :=
    ⟨fun K lab => by
      rw [show stockF.use K (.piece lab) = fun _ _ => 34 by funext i; simp [Prf.use, stockF]]
      show ρ.dist.draw _ = _
      rw [st]; exact bounded_zero,
    fun K c lab => by funext i; simp [Prf.use, stockF, Block.cut], t1, tn, n8.trans (by decide),
    fun _ _ => z, by show ρ.keeps 0 = true; simp only [Row.keeps, z, Bool.or_true]⟩
  obtain ⟨ld, e⟩ := lead_some (G := (Live.rowToy ρ C h stockF).G) f.one f.le ⟨C, hc⟩
  exact ⟨toyWorld ρ.n C h stockF, hc, by show 1 ≤ 99; decide, by show 1 ≤ 99; decide, ⟨C, hc⟩, ld,
    ⟨fun m => (mem_erase.1 (hC m)).1 rfl, subset_rfl, e, by show 99 ≤ _; norm_num, toy_verifies⟩,
    Live.metBy (y := Live.rowToy ρ C h stockF) f (Masked.signer ρ _) (Live.masked_given ρ _)⟩
end Rime.Mldsa87.MaskedForm.Bound.Stock
