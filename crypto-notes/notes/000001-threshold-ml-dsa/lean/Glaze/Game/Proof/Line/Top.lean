import Glaze.Game.Proof.Line.Plan
import Glaze.Game.Proof.InNumbers
import Glaze.Game.Statement.LineClosed
/-! # The claims, from the law and the code of a round -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Heavy Classical
open Finset hiding image
open Cost Cost.Val
open Cost.Nilas (lib)
open Data (code)
open scoped ENNReal
variable {α : Type}

theorem copied : Copied := ⟨rfl, rfl, rfl, rfl⟩

instance : Inj (Twist .spec) := ⟨fun x y h => by
  have := Inj.out (α := (Fin 257 → Fin 129 → Spec.Words) × (Fin 257 → Fin 257 → Fin (2 ^ 26)) × ZMod 32 × ZMod 32) h
  cases x; cases y; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl⟩

theorem resembles_of {p p' : PMF (Option α)} {ε : ℝ≥0∞} (h : Common.excess p p' ≤ ε) :
    ∑' x, (p (some x) - p' (some x)) ≤ ε ∧ ∑' x, p' (some x) ≤ ∑' x, p (some x) + ε := by
  have a (p p' : PMF (Option α)) : ∑' x, (p (some x) - p' (some x)) ≤ Common.excess p p' :=
    ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective α) fun o => p o - p' o
  refine ⟨(a p p').trans h, le_trans ?_ (add_le_add_right ((a p' p).trans ((excess_comm ..).trans_le h)) _)⟩
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => le_add_tsub
theorem resembles {p p' : PMF (Option α)} (h : Common.excess p p' ≤ 2⁻¹ ^ 220) : Resembles p' p := by
  have s : (2⁻¹ ^ 220 : ℝ≥0∞) ≤ 2⁻¹ ^ 212 := pow_le_pow_right_of_le_one' (by simp) (by norm_num)
  have o (x : ℝ≥0∞) : x ≤ (1 + 2⁻¹ ^ 11) * x := le_mul_of_one_le_left' le_self_add
  exact ⟨(ENNReal.tsum_le_tsum fun x => tsub_le_tsub_left (o _) _).trans ((resembles_of h).1.trans s),
    (resembles_of h).2.trans (add_le_add (o _) s)⟩

theorem round (law : RoundNear) (made : RoundCode) {ρ : Row} (hρ : ρ ∈ rows) : IsRound ρ (made ρ hρ).code :=
  ⟨⟨Sized.out.trans (by norm_num), fun C h e c h1 hm hT f r hr =>
    let ⟨a, b⟩ := (ran_of ((made ρ hρ).spec C e c h ⟨hρ, h1, hm, hT, f⟩)).2 r hr; ⟨a, b.trans (by omega)⟩⟩, fun C h e c h1 hm hT f => by
    have e' : gives coins (made ρ hρ).code C e c h _ = roundBy C e c h := (ran_of ((made ρ hρ).spec C e c h ⟨hρ, h1, hm, hT, f⟩)).1
    have l := law ρ C e c h ⟨hρ, h1, hm, hT, f⟩
    rw [e', statDist_comm]
    exact ⟨resembles l, (statDist_le_iff (by positivity)).2 (l.trans_eq (small_eq 220))⟩⟩

/-- Rounds within `2⁻²²⁰` cover at the remainder of the exact rounds. -/
theorem covers {ρ : Row} (hρ : ρ ∈ rows) {once : _ → _ → _ → _ → _} (last : _ → _ → _ → _ → _)
    (near : ∀ C h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c → Common.excess (oneRound (ρ := ρ) C e c h) (once C e c h) ≤ 2⁻¹ ^ 220) {n : ℕ} (hn : n = 2 ^ 20) :
    CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) fun C e c h => loop (once C e c h) (last C e c h) n := ⟨by positivity, fun C h e c h1 hm hT f => by
  obtain ⟨M, le, u⟩ := under_all hρ C e c h1 hm hT
  have r := resembles_of (near C h e c h1 hm hT f)
  have ab : ENNReal.ofReal (2⁻¹ ^ 11) + .ofReal (1 - 2⁻¹ ^ 11) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  have ε : M * 2⁻¹ ^ 220 ≤ .ofReal (2⁻¹ ^ 280) := (mul_le_mul_left le _).trans (by
    rw [small_eq, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨spill, cover, sum⟩ := covers_of (W := .ofReal (1 + 0.274 / 2 ^ 72 - 1)) (s := once C e c h) (m := M * 1)
    (u.rest_of (k := 1) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) (by simpa only [one_mul] using r.1)) (by
      rw [mul_one]
      refine (mul_le_mul_right r.2 _).trans ?_
      rw [mul_add]
      refine (add_le_add (u.accepted.trans (room hρ C e c h1 hm hT)) ε).trans ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)) ab (by
      rw [mul_one]
      refine (mul_le_mul_left le _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num) (last C e c h) n
  refine ⟨spill, cover, sum.trans ((add_le_add_right (add_le_add (lost_le le) ε) _).trans ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_sub_cancel_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have b : (1 - 2⁻¹ ^ 11 : ℝ) ^ 2 ^ 11 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, show ((2 ^ 11 : ℕ) : ℝ) * -(2⁻¹ ^ 11) = -1 by norm_num, Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have := pow_le_pow_left₀ (by positivity) b 512
  rw [← pow_mul, show 2 ^ 11 * 512 = n by omega] at this
  generalize (1 - 2⁻¹ ^ 11 : ℝ) ^ n = x at *
  nlinarith⟩

/-! ## The claims at a covering sampler -/
section
variable {ρ : Row} (h : ρ ∈ rows) {E : Library} {M : Cost.Code} (cover : CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded E ρ ⊤ M).heavy)
  (L) {Qa Qs q qM : ℕ} (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64) (cap : (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 180)
include h cover a s cap
theorem coded_specified : ∃ r, 1 ≤ r ∧ r ≤ 1.55 ∧ (coded E ρ L M).Specified { Numbers.proved Qa Qs q qM with R := r } :=
  let ⟨r, one, le, sp⟩ := written_specified h L a s cap; ⟨r, one, le, sp.row, sp.rotation, sp.dealer, cover, sp.caps⟩
theorem overCoins : OverCoins (coded E ρ L M) (.proved Qa Qs q qM) := by
  intro C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := coded_specified h cover L a s cap
  refine ⟨(Whole.printed _ C _ Qr U j A sp sub cnt cap).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _), fun o k =>
    Law.calls_mono ((Whole.unforgeable _ C _ Qr U j A sp sub cnt).2 o k) ?_⟩
  simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem continuousEnd : ContinuousEnd (coded E ρ L M) (.proved Qa Qs q qM) := by
  intro lt C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := coded_specified h cover L a s cap
  exact (Whole.printedContinuous _ C _ Qr U j A sp sub cnt cap lt).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem allParts : AllParts (coded E ρ L M) (.proved Qa Qs q qM) := by
  intro P oneKey d C R Qr Φ r U j A m q' meets sub hB hA
  obtain ⟨x, one, le, sp⟩ := coded_specified h cover L a s cap
  have e : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 42 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine (All.Main.secure _ P _ oneKey d C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity) e meets sub hB hA
    cap).1.trans (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) ?_))
  exact Fixed.redrawn_mono _ _ _ (inPrint_nonneg _ (zero_le_one.trans one) _ _) (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem allPrinted : AllPrinted (coded E ρ L M) (.proved Qa Qs q qM) := by
  intro P oneKey C R Qr Φ r U j A m q' meets sub hB hA B
  obtain ⟨x, one, le, sp⟩ := coded_specified h cover L a s cap
  refine ⟨(All.Main.printed _ P oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp meets sub hB hA cap).trans
    (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) (add_le_add_right ?_ _))), fun o k =>
    Law.calls_mono ((All.Main.secure _ P _ oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity)
      (by norm_num) meets sub hB hA cap).2 o k) ?_⟩
  · rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
  · simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver in
theorem allInNumbers : AllInNumbers (coded E ρ L M) (.proved Qa Qs q qM) := by
  intro P oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag
  have main := (allPrinted h cover L a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).1
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' ρ.N ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20) _ h) tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  rw [total_split] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  have e : (coded E ρ L M).ρ.N = ρ.N := rfl
  rw [e] at main
  simp only [mul_add] at main fig m2 ⊢
  linarith
end
theorem serving {ρ : Row} (h : ρ ∈ rows) {E : Library} {M : Cost.Code} (cover : CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded E ρ ⊤ M).heavy) : Serving E ρ M :=
  fun L _ _ _ _ a s cap => ⟨let ⟨r, _, le, sp⟩ := coded_specified h cover L a s cap; ⟨r, le, sp⟩, overCoins h cover L a s cap,
    continuousEnd h cover L a s cap, allParts h cover L a s cap, allPrinted h cover L a s cap, allInNumbers h cover L a s cap⟩

/-! ## The loop -/
/-- A list of equal values. -/
theorem ev_copies [Data α] {E : Library} {v : Val} {x : α} {c : Cost.Code} {m : ℕ} (n : ℕ) (hn : n < 2 ^ 10) (h : ∀ v, Ev E v x (fun x w => w = code x) c m) :
    Ev E v (fun _ : Fin n => x) (fun (x : Fin n → α) w => w = code x) (upTo n (.num 0) (.pair c .snd)) (n * (m + 60) + 60) := by
  have s : n.size ≤ 10 := Nat.size_le.2 hn
  refine (Ev.upTo (n := n) (x := (0 : ℕ)) (m := m + 2) (fun i s => s = code (List.replicate i x)) (ev_num 0 1) (fun _ u => u.1) (fun i hi s e => ?_)
    fun s e => by rw [e]; exact congrArg code (List.ofFn_const n x).symm).le ?_
  · exact (((h _).two (ev_snd (r := fun (_ : Unit) w => w = s) (x := ()) rfl)).as fun _ ⟨_, _, a, b, d⟩ => by rw [a, b, d, e]; rfl).le (by omega)
  · nlinarith
theorem ev_both [Data α] {β : Type} [Data β] {E : Library} {v : Val} {x : α} {y : β} {c c' : Cost.Code} {m m' : ℕ} (h : Ev E v x (fun x w => w = code x) c m)
    (h' : Ev E v y (fun x w => w = code x) c' m') : Ev E v (x, y) (fun x w => w = code x) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, a, b, d⟩ => by rw [a, b, d]; rfl
theorem last_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 500 fun k => ∀ E v, Ev E v (default : Drawn ρ) (fun x w => w = code x) k (2 ^ 30) := by
  have n : ρ.N ≤ 20 := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20) _ hρ
  have z {α : Type} [Data α] {x : α} (e : code x = num 0) (E v) : Ev E v x (fun x w => w = code x) (.num 0) 1 := ⟨_, _, rfl, e.symm, le_rfl⟩
  have t (E v) : Ev E v (default : Twist .spec) (fun x w => w = code x) _ _ :=
    (ev_both (ev_copies 257 (by norm_num) fun _ => ev_copies 129 (by norm_num) fun _ => ev_both (z (x := (0 : Fin (2 ^ 64))) rfl E _) (z (x := (0 : Fin (2 ^ 64))) rfl E _))
      (ev_both (ev_copies 257 (by norm_num) fun _ => ev_copies 257 (by norm_num) fun _ => z (x := (0 : Fin (2 ^ 26))) rfl E _)
        (ev_both (z (x := (0 : ZMod 32)) rfl E v) (z (x := (0 : ZMod 32)) rfl E v)))).as fun _ h => h
  refine ⟨_, fun E v => ((ev_both (ev_copies ρ.N (by omega) (t E)) (ev_both (z (x := (0 : ℕ)) rfl E v) (z (x := (0 : ℕ)) rfl E v))).as
    (e' := (default : Drawn ρ)) fun _ h => h).le (by nlinarith), Sized.out.trans ?_⟩
  have := Nat.size_le_size n
  have : Nat.size 20 = 5 ∧ Nat.size 129 = 8 ∧ Nat.size 257 = 9 := by decide +kernel
  simp only [Nat.size_zero, Nat.size_one]; omega

theorem programs (law : RoundNear) (made : RoundCode) : Programs := fun ρ hρ => by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 20 := ⟨_, rfl⟩
  have sn : n.size = 21 := by rw [hn, Nat.size_pow]
  have key (C : Finset (Party ρ)) h e c h1 hm hT f : Plays (input C e c h) (loop (roundBy C e c h) (pure default) n) (fun x w => w = code x)
      (loopCode n (made ρ hρ).code (last_made hρ).code) (2 ^ 80 + 2 ^ 38 * (input C e c h).size) := fun Q R J =>
    (ex_loop (((made ρ hρ).spec C e c h ⟨hρ, h1, hm, hT, f⟩ Q R J).mono (fun x w u => by subst u; cases x; exacts [rfl, ⟨rfl, rfl⟩]) le_rfl)
      ((last_made hρ).spec lib _)).mono (fun _ _ => id) (by rw [sn, hn]; omega)
  have cover : CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded coins ρ ⊤ (loopCode n (made ρ hρ).code (last_made hρ).code)).heavy := by
    have := covers hρ (once := fun C e c h => roundBy C e c h) (fun _ _ _ _ => pure default) (fun C h e c h1 hm hT f => law ρ C e c h ⟨hρ, h1, hm, hT, f⟩) hn
    refine ⟨this.1, fun C h e c h1 hm hT f => ?_⟩
    have e' : (coded coins ρ ⊤ (loopCode n (made ρ hρ).code (last_made hρ).code)).heavy C e c h = _ := (ran_of (key C h e c h1 hm hT f)).1
    rw [e']; exact this.2 C h e c h1 hm hT f
  refine ⟨_, ⟨Sized.out.trans (by rw [sn]; norm_num), fun C h e c h1 hm hT f => (ran_of (key C h e c h1 hm hT f)).2⟩,
    ⟨_, round law made hρ, fun C h e c h1 hm hT f => ?_⟩, cover⟩
  have e' : gives coins (made ρ hρ).code C e c h _ = roundBy C e c h := (ran_of ((made ρ hρ).spec C e c h ⟨hρ, h1, hm, hT, f⟩)).1
  exact (ran_of (key C h e c h1 hm hT f)).1.trans (congrArg₂ (fun p k => loop p (pure (default : Drawn ρ)) k) e'.symm hn)

theorem closes (p : Programs) : Closes := fun ρ hρ => let ⟨M, s⟩ := p ρ hρ; ⟨M, s, serving hρ s.2.2⟩

theorem word_zero (t : Fin 257) : Spec.kept t 0 = 0 := by
  by_contra h
  have a : (0 : Fin 129 → Spec.Words) ∈ (Spec.kept t).support := h
  have b := support_given_subset a
  rw [PMF.mem_support_iff, each_apply] at b
  have c := Finset.prod_ne_zero_iff.1 b 0 (mem_univ _)
  rw [given, dif_pos ⟨(⟨2 ^ 28, by norm_num⟩, 0), (show 2 ^ 28 ≤ 2 ^ 28 from le_rfl), by simp [Common.unif]⟩] at c
  have d := ((PMF.mem_support_filter_iff _).1 c).1
  simp at d
theorem twist_default : Rotation.spec.twist (default : Twist .spec) = 0 := by
  by_contra h
  have a : (default : Twist .spec) ∈ Rotation.spec.twist.support := h
  simp only [Rotation.twist, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
  obtain ⟨w, hw, _, _, _, _, _, _, e⟩ := a
  have e' : w = fun _ _ => 0 := (congrArg Twist.word e).symm
  subst e'
  have : Rotation.spec.law (fun _ _ => 0) = ∏ t, Spec.kept t 0 := indep_apply _ _
  exact hw (this.trans (prod_eq_zero (mem_univ 0) (word_zero 0)))
theorem constantFails : ¬ CoversUpTo (ρ := rows[11]) (R := .spec) (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (fun _ _ _ _ => pure default) := fun h => by
  refine plainFails' (CoversUpTo.mono (s := 2⁻¹ ^ 272) ⟨h.1, fun C k e c a b d f => ?_⟩ (by norm_num))
  obtain ⟨spill, cover, sum⟩ := h.2 C k e c a b d f
  refine ⟨spill, fun x => ?_, sum⟩
  by_cases q : x = default
  · subst q
    have : tossed rows[11] .spec (default : Drawn rows[11]).1 = 0 := by
      rw [tossed, indep_apply]
      exact prod_eq_zero (mem_univ ⟨0, by decide⟩) twist_default
    rw [weight, this, zero_mul]; exact zero_le
  · have := cover x
    simp only [pure, PMF.pure_apply, if_neg q, mul_zero, zero_add] at this
    exact this.trans le_add_self
theorem failingFails : FailingFails := by
  have g (C : Finset (Party rows[11])) e c h : ran coins (.num 0) C e c h = PMF.pure (num 0, 1) := rfl
  refine ⟨⟨by decide, fun C h e c _ _ _ _ r hr => ?_⟩, fun ⟨_, all⟩ => ?_, constantFails⟩
  · rw [g, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨⟨none, rfl⟩, by simp⟩
  have e' (C : Finset (Party rows[11])) e c h : gives coins (.num 0) C e c h (Option (Drawn rows[11])) = pure none := by
    rw [gives, g, PMF.pure_map]; exact congrArg PMF.pure (decode_code (none : Option (Drawn rows[11])))
  have l (p : PMF (Drawn rows[11])) : ∀ r, loop (pure none) p r = p := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => exact (PMF.pure_bind ..).trans ih
  have := tolerates' _ (List.getElem_mem _) (fun _ _ _ _ => pure none) (fun _ _ _ h => plain rows[11] .spec h)
    (fun C h e c h1 hm hT f => e' C e c h ▸ (all C h e c h1 hm hT f).1) (2 ^ 20)
  simp only [l] at this
  exact plainFails' (CoversUpTo.mono this ((capped' le_rfl).trans (by norm_num)))
theorem size_fn [Data α] {b : ℕ} : ∀ {n : ℕ} {f : Fin n → α}, (∀ i, (code (f i)).size ≤ b) → (code (List.ofFn f)).size ≤ n * (b + 1) + 1
  | 0, _, _ => by simp [code, Val.size]
  | n + 1, f, h => by
    have := size_fn (f := fun i => f i.succ) fun i => h i.succ
    have := h 0
    rw [List.ofFn_succ]
    change (code (f 0)).size + (code (List.ofFn fun i => f i.succ)).size + 1 ≤ _
    rw [Nat.succ_mul]; omega
theorem size_int {z : ℤ} {k : ℕ} (h : |z| < 2 ^ k) : (code z).size ≤ k + 4 :=
  Cost.Ladder.code_int (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)
theorem leafFits : ∀ ρ ∈ rows, ∀ (C : Finset (Party ρ)) h (e : Party ρ → Option Entry) c, h ≤ ρ.m → Fit c →
    (∀ l, ∀ x ∈ e l, (∀ t, |x.κ t| < 2 ^ 43) ∧ ∀ t, |x.a t| < 2 ^ 43) → (input C e c h).size ≤ 2 ^ 19 := fun ρ hρ C h e c hm f he => by
  obtain ⟨n, m⟩ := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20 ∧ ρ.m ≤ 7) _ hρ
  have a := size_fn (f := fun l => l ∈ C) (b := 2) fun l => Small.out _
  have b := size_fn (f := e) (b := 19000) fun l => by
    cases hx : e l with
    | none => exact (show (num 0).size ≤ 19000 by decide)
    | some x =>
      have k := size_fn (f := x.κ) (b := 47) fun t => size_int ((he l x hx).1 t)
      have a := size_fn (f := x.a) (b := 47) fun t => size_int ((he l x hx).2 t)
      have j : x.j.val.size ≤ 5 := Nat.size_le.2 x.j.val_lt
      have j' : x.j'.val.size ≤ 5 := Nat.size_le.2 x.j'.val_lt
      change Nat.size 1 + 1 + ((code (List.ofFn x.κ)).size + ((code (List.ofFn x.a)).size + (x.j.val.size + 1 + (x.j'.val.size + 1) + 1) + 1) + 1) + 1 ≤ _
      rw [Nat.size_one]; omega
  have d := size_fn (f := c) (b := 5) fun t => size_int ((f.2.2 t).trans_lt (by norm_num))
  have s : h.size ≤ 3 := Nat.size_le.2 (by omega)
  change (code (List.ofFn fun l => l ∈ C)).size + ((code (List.ofFn e)).size + ((code (List.ofFn c)).size + (h.size + 1) + 1) + 1) + 1 ≤ _
  omega
theorem leafRange (w : Spot → Score) : (∀ t, |(leafOf w).1.κ t| < 2 ^ 43) ∧ ∀ t, |(leafOf w).1.a t| < 2 ^ 43 := by
  have z (x : Score) : |x.valMinAbs| < 2 ^ 43 := by
    have := ZMod.natAbs_valMinAbs_le x
    rw [Int.abs_eq_natAbs]
    have p : prime / 2 < 2 ^ 43 := by decide +kernel
    exact_mod_cast this.trans_lt p
  exact ⟨fun _ => z _, fun _ => z _⟩
theorem inputFits : InputFits := ⟨leafRange, leafFits⟩
theorem team_counts (Γ : Setting) (hρ : Γ.ρ ∈ rows) (U : PieceSet Γ.ρ) (A : Team Γ) :
    1 ≤ #(A.1.1 \ U.1) ∧ #(A.1.1 \ U.1) ≤ Γ.ρ.m ∧ #(A.1.1 \ U.1) + #(A.1.1 ∩ U.1) = Γ.ρ.T := by
  have t : 1 ≤ Γ.ρ.T ∧ Γ.ρ.T ≤ Γ.ρ.N := (by decide +kernel : ∀ ρ ∈ rows, 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N) _ hρ
  have a := A.1.2.1
  have u := U.2
  have s := Finset.card_sdiff_add_card_inter A.1.1 U.1
  have i : #(A.1.1 ∩ U.1) ≤ #U.1 := card_le_card inter_subset_right
  have d : #(A.1.1 \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) le_rfl)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at d
  unfold Row.m
  omega
theorem pickFits (R : JointTest.Rules) (k x) (c : Fin 64 → Chal) (j) (h : R.pick k x c = some j) : Fit (c j) := by
  unfold JointTest.Rules.pick at h
  simp only at h
  split_ifs at h
  · have := List.mem_of_mem_head? h
    simpa using (List.mem_filter.1 this).2
  · have := List.argmin_mem h
    simpa using (List.mem_filter.1 this).2

theorem occur : Occur := ⟨fun Γ U A h => team_counts Γ h U A, pickFits⟩

end Glaze.Game.Line
