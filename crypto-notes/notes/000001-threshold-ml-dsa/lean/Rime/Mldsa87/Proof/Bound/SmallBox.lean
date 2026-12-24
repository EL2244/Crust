import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Bound.Plain
import Rime.Mldsa87.Proof.Bound.SmallCore
import Rime.Mldsa87.Proof.Bound.SmallGain
import Rime.Mldsa87.Proof.MarkNum
open Rime.Lemmas.OneRound Rime.Mldsa87.Stamped
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Mldsa87.Bound
open Real Finset Shared.Games Shared.GamesRime Common
open Rime.Bound (sqrt_le root_le exp_le rpow_near)
open Rime.Lemmas.OneRound.Mark (level total cap)
theorem level_le : level (1 / 2 ^ 240) ≤ 16737 / 100 := by
  unfold level; rw [one_div_one_div, log_pow]; push_cast; linarith [log_two_lt_d9]
theorem level_nonneg : 0 ≤ level (1 / 2 ^ 240) := by
  unfold level; rw [one_div_one_div]; linarith [log_nonneg (show (1 : ℝ) ≤ 2 ^ 240 by norm_num)]
theorem total_le : (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)).total ≤ 2 ^ 164 := by
  have n := (Mark.numbers (2 ^ 76) (1 / 2 ^ 240) (by positivity) (by positivity) (by norm_num)).2.2.2.2.2.2.1
  exact n.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left level_le (by norm_num)) (by positivity)).trans (by norm_num))
theorem err_le : 0 ≤ (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)).err ∧ (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)).err ≤ 1 / 2 ^ 83 := by
  have η : (1 : ℝ) / ((2 ^ 1280 + 1 : ℕ) : ℝ) ≤ 1 / 2 ^ 1280 := one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have c := (Mark.cheap (2 ^ 76) (1 / 2 ^ 240) _ (by norm_num) (by norm_num) η).1
  have l := level_le; have l0 := level_nonneg
  have p : 0 ≤ 96 * ((2 : ℝ) ^ 76) ^ 2 * (1 / ((2 ^ 1280 + 1 : ℕ) : ℝ)) * exp ((level (1 / 2 ^ 240) + 3) / 3) := by positivity
  simp only [rates, cap, zero_add]
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul (mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 24.33 by norm_num)) c p (by positivity)
  calc _ ≤ ((2 : ℝ) ^ 76) ^ 2 * (24.33 * (16737 / 100) * (1 / 2 ^ 640) + 21.7 * (1 / 2 ^ 240)) := by gcongr
    _ ≤ _ := by norm_num
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (setting ρ W)} {O : Opener ρ Cn}
theorem far_small (cl : Close O) (hK : ρ.K ≤ 40) : 0 ≤ (ρ.K : ℝ) * O.far ∧ (ρ.K : ℝ) * O.far ≤ 1 / 2 ^ (2 * 188) ∧
    0 ≤ (ρ.K : ℝ) * O.farSum ∧ (ρ.K : ℝ) * O.farSum ≤ 1 / 2 ^ (2 * 188) := by
  have K' : (ρ.K : ℝ) ≤ 40 := by exact_mod_cast hK
  have f0 : 0 ≤ O.far := ENNReal.toReal_nonneg
  have s0 : 0 ≤ O.farSum := ENNReal.toReal_nonneg
  exact ⟨by positivity, (mul_le_mul K' cl.2.2.1 f0 (by norm_num)).trans (by norm_num), by positivity,
    (mul_le_mul K' cl.2.2.2.1 s0 (by norm_num)).trans (by norm_num)⟩
theorem box_small {e : Num.Sheet} (he : Num.Listed e) (hW : W.qS ≤ 2 ^ 64 ∧ W.qC ≤ 2 ^ 68) (he' : e.row = ρ) {w}
    (B : Box.Caller ρ W) {v : Gains} {g : More} {N : ℕ} (L : Low v 14 (2 ^ 138)) (LM : LowM g 14 (2 ^ 138)) (hN : N ≤ 2 ^ 97)
    (cl : Close O) (hP : 1 / 2 ≤ Box.passRate (setting ρ W)) {y} (hy : y ∈ e.loss[#W.C]?)
    (hk : mlweAt ρ.dist.exact ((Ideal.toKey W.qC O).run ((Box.toIdeal C' O).run B)) ≤ 1 / 2 ^ 80)
    (hs : selfTarget ((Ideal.toSis W.qC O).run ((Box.toIdeal C' O).run B)) ≤ 1 / 2 ^ 80)
    (hA : mlwe w.one.Z w.two.Z ((Tokens.toMarks W.qC O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280))).run ((Box.toTokens C').run B)) ≤
      1 / 2 ^ 250)
    (hS : ∀ b, mlwe w.one.P w.two.P ((Tokens.toMates W.qC O w b).run ((Box.toTokens C').run B)) ≤ 1 / 2 ^ 210)
    (hn : mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever W.qC O).run ((Box.toTokens C').run B)) ≤ 1 / 2 ^ 155)
    (hu : mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols W.qC O).run ((Box.toTokens C').run B)) ≤ 1 / 2 ^ 155) :
    Box.bound C' O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)) e.high B v g N ≤ 21 / 10 / 2 ^ 66 := by
  subst he'
  obtain ⟨hK, hm, -, w8, e12, hf, hd, h2, -, -, hΛ⟩ := row_facts e he
  obtain ⟨f0, f1, s0, s1⟩ := far_small cl hK
  have n₁ : (4 * e.row.K + 1) * (N + 2) ≤ 2 ^ 106 :=
    (Nat.mul_le_mul (show 4 * e.row.K + 1 ≤ 2 ^ 8 by omega) (show N + 2 ≤ 2 ^ 98 by omega)).trans (by norm_num)
  have n₂ : (e.row.K + 1) * (N + 2) ≤ 2 ^ 106 :=
    (Nat.mul_le_mul (show e.row.K + 1 ≤ 2 ^ 8 by omega) (show N + 2 ≤ 2 ^ 98 by omega)).trans (by norm_num)
  have L₁ := L.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1)) (n₀ := (4 * e.row.K + 1) * (N + 2))
    (fun k hk => max_le hk (by norm_num)) (by omega)
  have M₁ := LM.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1)) (n₀ := (4 * e.row.K + 1) * (N + 2))
    (fun k hk => max_le hk (by norm_num)) (by omega)
  have L₂ : Low (Box.gainsT (ρ := e.row) v N) 14 (2 ^ 137) := L.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1))
    (n₀ := (e.row.K + 1) * (N + 2)) (fun k hk => max_le hk (by norm_num)) (by omega)
  have M₂ : LowM (Box.moreT (ρ := e.row) g N) 14 (2 ^ 137) := LM.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1))
    (n₀ := (e.row.K + 1) * (N + 2)) (fun k hk => max_le hk (by norm_num)) (by omega)
  have nI : Ideal.mine e.row (N + 2) ≤ 2 ^ 137 :=
    (Nat.mul_le_mul (show 4 * (e.row.K + 1) ≤ 2 ^ 8 by omega) (show N + 2 + 2 ≤ 2 ^ 98 by omega)).trans (by norm_num)
  have two : 2 ≤ 14 := by norm_num
  have one : 1 ≤ 14 := by norm_num
  have T' : (W.qC : ℝ) ≤ 2 ^ 68 := by exact_mod_cast hW.2
  have K' : (e.row.K : ℝ) ≤ 40 := by exact_mod_cast hK
  have sq : √((1 : ℝ) / 2 ^ (2 * 188)) = 1 / 2 ^ 188 := by rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
  have root : ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 / 2 ^ (2 * 188) → (2 : ℝ) ^ 78 * √μ ≤ 2 ^ 78 / 2 ^ 188 := fun h0 h1 => by
    rw [div_eq_mul_one_div, ← sq]; exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h1) (by norm_num)
  have lin : ∀ {μ : ℝ}, μ ≤ 1 / 2 ^ (2 * 188) → (2 : ℝ) ^ 141 * μ ≤ 2 ^ 141 / 2 ^ (2 * 188) := fun h1 => by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have xT1 : Tokens.xT O (Box.gainsT (ρ := e.row) v N) (Box.moreT (ρ := e.row) g N) (N + 2) ≤ 1 / 2 ^ 109 := by
    have a := (L₂.hideX 1 one (N + 2 + 2) _ f0).2
    have c := M₂.backX 1 one (N + 2 + 2) _ f0
    unfold Tokens.xT
    linarith [root f0 f1, show (2 : ℝ) ^ 78 / 2 ^ 188 + 2 ^ 78 / 2 ^ 188 ≤ 1 / 2 ^ 109 by norm_num]
  have eT1 : Tokens.eT O (Box.gainsT (ρ := e.row) v N) (Box.moreT (ρ := e.row) g N) (N + 2) ≤ 1 / 2 ^ 234 := by
    have a := L₂.hideE 1 one (N + 2 + 2) (by omega) _ f0
    have c := M₂.backE 1 one (N + 2 + 2) (by omega) _ f0
    unfold Tokens.eT
    linarith [lin f1, show (2 : ℝ) ^ 141 / 2 ^ (2 * 188) + 2 ^ 141 / 2 ^ (2 * 188) ≤ 1 / 2 ^ 234 by norm_num]
  have pT := Num.pairT (O := O) L₂.plus M₂.back (N + 2)
  have μ0 : (0 : ℝ) ≤ e.row.K / 2 ^ 535 := by positivity
  have μ1 : (W.qC : ℝ) * (e.row.K / 2 ^ 535) ≤ 2 ^ 68 * (40 / 2 ^ 535) :=
    mul_le_mul T' (div_le_div_of_nonneg_right K' (by positivity)) μ0 (by positivity)
  obtain ⟨-, fx1, fe1⟩ := L₁.fresh 2 two _ nI W.qC _ μ0
  have fX := fx1.trans (sqrt_le (A := 1 / 2 ^ 160) (by norm_num)
    (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left μ1 (by norm_num)).trans (by norm_num)))
  have xP : Ideal.xP O (v.under (max · 1) ((4 * e.row.K + 1) * (N + 2))) (g.under (max · 1) ((4 * e.row.K + 1) * (N + 2)))
      (N + 2) W.qC ≤ 1 / 2 ^ 108 := by
    have a := (L₁.hideX 2 two (Ideal.mine e.row (N + 2)) _ s0).2
    have c := M₁.backX 2 two (Ideal.mine e.row (N + 2)) _ s0
    unfold Ideal.xP
    linarith [root s0 s1, show (1 : ℝ) / 2 ^ 160 + 2 ^ 78 / 2 ^ 188 + 2 ^ 78 / 2 ^ 188 ≤ 1 / 2 ^ 108 by norm_num]
  have eP : Ideal.eP O (v.under (max · 1) ((4 * e.row.K + 1) * (N + 2))) (g.under (max · 1) ((4 * e.row.K + 1) * (N + 2)))
      (N + 2) W.qC ≤ 1 / 2 ^ 233 := by
    have a := L₁.hideE 2 two _ nI _ s0
    have c := M₁.backE 2 two _ nI _ s0
    have u : (2 : ℝ) ^ 141 * W.qC * (e.row.K / 2 ^ 535) ≤ 2 ^ 141 * (2 ^ 68 * (40 / 2 ^ 535)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left μ1 (by norm_num)
    unfold Ideal.eP
    linarith [lin s1, show (2 : ℝ) ^ 141 * (2 ^ 68 * (40 / 2 ^ 535)) + 2 ^ 141 / 2 ^ (2 * 188) + 2 ^ 141 / 2 ^ (2 * 188) ≤
      1 / 2 ^ 233 by norm_num]
  have sh : Ideal.shared e.row (v.under (max · 1) ((4 * e.row.K + 1) * (N + 2))) (N + 2) ≤ 1 / 2 ^ 367 := by
    unfold Ideal.shared
    have μ : (0 : ℝ) ≤ e.row.K ^ 2 / 2 ^ 536 := by positivity
    have K2 : (e.row.K : ℝ) ^ 2 / 2 ^ 536 ≤ 40 ^ 2 / 2 ^ 536 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) K' 2) (by positivity)
    exact max_le (by norm_num) ((L₁.search 2 two _ nI _ μ).trans ((mul_le_mul_of_nonneg_left K2 (by norm_num)).trans (by norm_num)))
  have Z1 := ending_small hf hk hs (Num.pairP (O := O) L₁.plus M₁.back (N + 2) W.qC) xP eP sh
  have tk := tok_small (O := O) w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)) ((Box.toTokens C').run B) _ _ (N + 2) cl.1 cl.2.1 e12 w8 hK hm
    hW.2 total_le err_le.1 err_le.2 hA hS hn hu pT.1 xT1 pT.2 eT1 cl.2.2.2.2
  have lo := mul_le_mul (mul_le_mul T' K' (by positivity) (by positivity)) cl.2.2.2.2 ENNReal.toReal_nonneg (by positivity)
  have t0 : 0 ≤ (W.qC : ℝ) * e.row.K * O.lost + Tokens.tok O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)) ((Box.toTokens C').run B)
      (Box.gainsT v N) (Box.moreT g N) (N + 2) :=
    add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (Num.tok_nonneg w ((Box.toTokens C').run B) cl.1 err_le.1 L₂.plus M₂.back (N + 2))
  have pl := Num.plain_holds e he W hW.1 hW.2 C' Cn O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)) B v g N cl.1 err_le.1 L.plus LM.back y hy
    (e.high, y.2) (by simp)
  exact pl.trans (plain_small hP hd h2 (hΛ y (List.mem_of_getElem? hy)) (add_nonneg (sq_nonneg _) (le_max_left _ _)) Z1 pT.1 xT1 pT.2 eT1
    t0 ((add_le_add lo tk).trans (by norm_num)))
theorem sessions_small {e : Num.Sheet} (he : Num.Listed e) (cap : Capped W) (he' : e.row = ρ) {w} {B : Share.Player ρ W}
    {v : Gains} {g : More} {N : ℕ} (L : Low v 15 (2 ^ 139)) (LM : LowM g 15 (2 ^ 139)) (hN : N ≤ 2 ^ 95) (cl : Close O)
    (hP : 1 / 2 ≤ Box.passRate (setting ρ W)) (hC : #W.C < ρ.t)
    (hk : mlweAt ρ.dist.exact ((Ideal.toKey W.qC O).run ((Box.toIdeal C' O).run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 80)
    (hs : selfTarget ((Ideal.toSis W.qC O).run ((Box.toIdeal C' O).run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 80)
    (hA : mlwe w.one.Z w.two.Z ((Tokens.toMarks W.qC O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280))).run
      ((Box.toTokens C').run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 250)
    (hS : ∀ b, mlwe w.one.P w.two.P ((Tokens.toMates W.qC O w b).run ((Box.toTokens C').run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 210)
    (hn : mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever W.qC O).run ((Box.toTokens C').run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 155)
    (hu : mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols W.qC O).run ((Box.toTokens C').run ((Share.toBox C').run B))) ≤ 1 / 2 ^ 155) :
    sessions C' (chosen e.high O w) B v g N ≤ 3 / 2 ^ 66 := by
  subst he'
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨hK, -, hn5, -, -, -, -, -, -, hw, -⟩ := row_facts e he
  obtain ⟨-, -, -, -, len, -⟩ := Num.holds e he
  have ly : #W.C < e.loss.length := len ▸ hC
  have nS : Share.mine e.row N ≤ 2 ^ 109 := (Nat.mul_le_mul hw (show N + 2 ≤ 2 ^ 97 by omega)).trans (by norm_num)
  have Lb := L.under (κ' := 14) (B' := 2 ^ 138) (c := Share.profile) (n₀ := Share.mine e.row N)
    (fun k hk => by unfold Share.profile; omega) (by omega)
  have Mb := LM.under (κ' := 14) (B' := 2 ^ 138) (c := Share.profile) (n₀ := Share.mine e.row N)
    (fun k hk => by unfold Share.profile; omega) (by omega)
  have Y := box_small (C' := C') he ⟨hq, ht⟩ rfl ((Share.toBox C').run B) Lb Mb (show N + 2 ≤ 2 ^ 97 by omega) cl hP
    (List.getElem?_eq_getElem ly) hk hs hA hS hn hu
  have b : Share.mine e.row N ≤ 2 ^ 139 := by omega
  have two : 2 ≤ 15 := by norm_num
  have one : 1 ≤ 15 := by norm_num
  have T' : (W.qC : ℝ) ≤ 2 ^ 68 := by exact_mod_cast ht
  have O' : (W.qOff : ℝ) ≤ 2 ^ 92 := by exact_mod_cast ho
  obtain ⟨p0, p1, p2⟩ := LM.part 2 two _ b
  obtain ⟨f0, f1, f2⟩ := L.fresh 2 two _ b W.qC (1 / 2 ^ 512) (by norm_num)
  have fm : (2 : ℝ) ^ 141 * W.qC * (1 / 2 ^ 512) ≤ 1 / 2 ^ 303 := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T' (by norm_num)) (by norm_num)).trans (by norm_num)
  have fX := f1.trans (sqrt_le (A := 1 / 2 ^ 151) (by norm_num) (fm.trans (by norm_num)))
  have fE := f2.trans fm
  have m := (Num.near e he W hq ht).2.2.2
  have E : exp (1792 * Share.drawn e.row W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1.001 := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact m
  obtain ⟨x₁, y₁, e₁⟩ := hop_le L one b 158 (by positivity) (show (W.qC : ℝ) / 2 ^ 384 ≤ 1 / 2 ^ (2 * 158) by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith)
  have st : Share.stops e.row W v (Share.mine e.row N) ≤ 1 / 2 ^ 87 := by
    unfold Share.stops
    have c := L.collide 2 two _ b (1 / 2 ^ 512) (by norm_num)
    have s := L.search 2 two _ b (1 / 2 ^ 512) (by norm_num)
    have t' : ((e.row.t + 1) * (W.qC : ℝ)) ^ 2 / 2 ^ 513 ≤ (5 * 2 ^ 68) ^ 2 / 2 ^ 513 := by
      have : (e.row.t : ℝ) ≤ 4 := by exact_mod_cast (Num.sizes e he).2.2.1
      gcongr; linarith
    have := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (1 / 2 ^ 512) by positivity) s
    linarith [show (2 : ℝ) ^ 424 * (1 / 2 ^ 512) + 2 ^ 157 * (1 / 2 ^ 512) + (5 * 2 ^ 68) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 87 by norm_num]
  unfold sessions chosen; dsimp only
  generalize Box.bound C' O w (rates (2 ^ 76) (1 / 2 ^ 240) (2 ^ 1280)) (e.high : ℝ) ((Share.toBox C').run B) _ _ (N + 2) = y at Y
  have P1 := root_le (A := 14492 / 10000 / 2 ^ 33) (by norm_num) ((add_le_add Y p2).trans (by norm_num)) p0 p1
  have P2 := root_le (A := 14496 / 10000 / 2 ^ 33) (by norm_num) ((add_le_add P1 fE).trans (by norm_num)) f0 fX
  have P3 := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) (sq_nonneg _) (P2.trans (by norm_num : _ ≤ (2102 / 1000 / 2 ^ 66 : ℝ))) (by norm_num)
    (by norm_num) (by norm_num)
  have P4 : Share.stops e.row W v (Share.mine e.row N) + exp (1792 * Share.drawn e.row W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) *
      Share.past (v.freshX 2 (Share.mine e.row N) W.qC (1 / 2 ^ 512)) (v.freshE 2 (Share.mine e.row N) W.qC (1 / 2 ^ 512))
        (Share.past (g.partX 2 (Share.mine e.row N) (2 ^ 440)) (g.partE 2 (Share.mine e.row N) (2 ^ 440)) y) ^ (1 - 1 / ((2 ^ 18 : ℕ) : ℝ))
      ≤ 2106 / 1000 / 2 ^ 66 := by
    unfold Share.past at P3 ⊢
    exact (add_le_add st (mul_le_mul E P3 (rpow_nonneg (sq_nonneg _) _) (by norm_num))).trans (by norm_num)
  have P5 := root_le (A := 14516 / 10000 / 2 ^ 33) (by norm_num) ((add_le_add P4 fE).trans (by norm_num)) f0 fX
  have F := L.factor 1 one _ b (2 ^ 512)
  have P7 := root_le (A := 14523 / 10000 / 2 ^ 33) (by norm_num) ((add_le_add (add_le_add F P5) e₁).trans (by norm_num)) x₁ y₁
  have c₁ := L.collide 1 one _ b (1 / 2 ^ 512) (by norm_num)
  have a₁ : (W.qOff : ℝ) ^ 2 / 2 ^ 385 ≤ (2 ^ 92) ^ 2 / 2 ^ 385 := by gcongr
  have a₂ : (W.qC : ℝ) ^ 2 / 2 ^ 385 ≤ (2 ^ 68) ^ 2 / 2 ^ 385 := by gcongr
  unfold Share.past at P5 P7 ⊢
  linarith [show (2 : ℝ) ^ 424 * (1 / 2 ^ 512) + (2 ^ 92) ^ 2 / 2 ^ 385 + (2 ^ 68) ^ 2 / 2 ^ 385 +
    (14523 / 10000 / 2 ^ 33 + 2 ^ 78 / 2 ^ 158) ^ 2 ≤ 3 / 2 ^ 66 by norm_num]
end Rime.Mldsa87.Bound
