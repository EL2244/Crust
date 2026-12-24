import Ml87.Nilas.Proof.SentSplit
import Ml87.Nilas.Proof.SentLate
import Ml87.Nilas.Proof.CountRows
import Ml87.ShortLived.Main
-- A copy of `Nilas.Proof.SentTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bounds for the responses that left -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Sent
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {U : ℕ}

variable (P I) in
def playD (n U : ℕ) (ℬ : Nilas.Adversary P I) : Code I.PK P.b Prop :=
  Hop.play (firstD P I n U) (stepD P I) (fun out t => Steps.passesIf P I (amongD P I U (Finset.range U) t.2) (t.1.1.1, out, t.1.2)) ℬ
theorem gameD_eq (n : ℕ) (ℬ : Nilas.Adversary P I) :
    (gameD P I U n).chance ℬ = (lazy Point.law (playD P I n U ℬ) (fun _ => none) True).toReal := by
  rw [gameD, Hop.chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy Point.law p (fun _ => none) true).toReal) ?_
  simp only [playD, Hop.play, _root_.map_bind]; rfl
theorem sound_le (n : ℕ) (𝒜 : Leak.Adversary P I) : (mean (fixed γ (run P I n 𝒜)) fun x => ind (Sound γ x.1 U x.2.1 x.2.2)) ≤
    fixed γ (playD P I n U (Leak.spread P I n U 𝒜)) True := by
  rw [← mean_ind_true]
  simp only [run, playD, Hop.play, firstD, Leak.firstC, fixed_seq, fixed_map, fixed_sample, fixed_pure, mean_bind, mean_map, mean_pure,
    mean_ind_true]
  refine mean_mono _ fun a _ => mean_mono _ fun made _ => ?_
  have := sound_from γ a (K := List.ofFn made) (U := U) 𝒜
  rw [List.length_ofFn] at this
  rw [Common.via_serve, Split.fixed_serve, law_host]
  refine this.trans_eq ?_
  rw [Split.fixed_serve, ← lawWith_abs (h := answersD γ a (Leak.copies U (List.ofFn made)))
    (fun t : State P I × Marks => (((a, Leak.copies U (List.ofFn made)), t.1), t.2)) (fun x t => ?_) _ (_, []), mean_map]
  simp only [answersD, stepD, Plan.step, Leak.answers, fixed_map, PMF.map_comp]; rfl
theorem split_fixed [Inhabited I.Sig] {n qS w : ℕ} {𝒜 : Leak.Adversary P I} (h : Leak.Moves P I 𝒜 qS U w) :
    fixed γ (gameOf P I (wins P I) n 𝒜) True ≤ ∑ p ∈ Finset.range n, fixed γ (Leak.eufGame P I n p 𝒜) True +
      fixed γ (if 1 < w then Leak.run P I n 𝒜 >>= fun x => msisEnd P I (Leak.bare x) else pure False) True +
      (fixed γ (Late.gameOf P I (Count.clashes P I) n 𝒜) True + fixed γ (playD P I n U (Leak.spread P I n U 𝒜)) True) := by
  have hm : mean (fixed γ (Leak.run P I n 𝒜)) (fun x => if 1 < w then fixed γ (msisEnd P I (Leak.bare x)) True else 0) ≤
      fixed γ (if 1 < w then Leak.run P I n 𝒜 >>= fun x => msisEnd P I (Leak.bare x) else pure False) True := by
    split_ifs
    · rw [← mean_ind_true, fixed_seq, mean_bind]; simp only [mean_ind_true]; exact le_rfl
    · simp
  have ends := mean_drop γ n 𝒜 fun x => ind (¬ (x.2.2.1.keys.length = n ∧ x.2.1.sigs.length ≤ w ∧ x.2.2.1.next ≤ U))
  rw [le_antisymm (mean_le _ fun x hx => (ind_neg (not_not.2 (fixed_leaves γ (Leak.leaves_run (n := n) h) _ hx))).le) zero_le] at ends
  rw [fixed_gameOf, Leak.fixed_gameOfL]
  refine le_trans ?_ (add_le_add (add_le_add (Finset.sum_le_sum fun p hp => Leak.lforged_leL γ (Finset.mem_range.1 hp) 𝒜) hm)
    (add_le_add le_rfl (sound_le γ n 𝒜)))
  rw [← mean_sum, ← mean_add, mean_drop, mean_drop, ← mean_add, ← mean_add]
  refine le_trans ?_ ((congrArg (_ + ·) ends.symm).trans (add_zero _)).le
  rw [← mean_add]
  refine mean_mono _ fun x _ => ?_
  obtain ⟨a, out, g⟩ := x
  dsimp only
  by_cases c : g.1.1.keys.length = n ∧ out.sigs.length ≤ w ∧ g.1.1.next ≤ U
  swap
  · rw [ind_pos c]; exact (PMF.coe_le_one ..).trans le_add_self
  refine (split_endS γ c.1 c.2.1).trans (le_trans (add_le_add le_rfl ?_) le_self_add)
  rw [Count.fixed_clashes]
  by_cases d : ∃ e ∈ g.1.1.log, e.2.1 = vouchOf γ a out ∧ e.2.2 ≠ formatted out.ctx out.M ∧ muAt γ (out.c.pk a) e.2.2 = muF γ a out
  · rw [ind_pos d]; exact (ind_mono fun _ => trivial).trans ((ind_pos trivial).trans_le le_self_add)
  · exact (ind_mono fun ⟨T, nd, np, run⟩ => ⟨T, nd, np, c.2.2, d, run⟩).trans le_add_self
theorem to_marks [Inhabited I.Sig] {n qS w : ℕ} {𝒜 : Leak.Adversary P I} (h : Leak.Moves P I 𝒜 qS U w) : chance P I n 𝒜 ≤
    Leak.outside P I n w 𝒜 + (Count.clashChance P I n 𝒜 + (gameD P I U n).chance (Leak.spread P I n U 𝒜)) := by
  let q : Option (Option (Option ℕ)) → Code I.PK P.b Prop := fun
    | none => playD P I n U (Leak.spread P I n U 𝒜)
    | some none => Late.gameOf P I (Count.clashes P I) n 𝒜
    | some (some none) => if 1 < w then Leak.run P I n 𝒜 >>= fun x => msisEnd P I (Leak.bare x) else pure False
    | some (some (some p)) => Leak.eufGame P I n p 𝒜
  have := le_sum_of_fixed Point.law (Finset.insertNone (Finset.insertNone (Finset.insertNone (Finset.range n))))
    (gameOf P I (wins P I) n 𝒜) q fun γ => by
      simp only [Finset.sum_insertNone, q]
      refine (split_fixed γ h).trans_eq ?_
      ac_rfl
  simp only [Finset.sum_insertNone, q] at this
  have top (p : Code I.PK P.b Prop) : lazy Point.law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have sum := ENNReal.sum_ne_top.2 fun p (_ : p ∈ Finset.range n) => top (Leak.eufGame P I n p 𝒜)
  have s1 := ENNReal.add_ne_top.2 ⟨top (if 1 < w then Leak.run P I n 𝒜 >>= fun x => msisEnd P I (Leak.bare x) else pure False), sum⟩
  have s2 := ENNReal.add_ne_top.2 ⟨top (Late.gameOf P I (Count.clashes P I) n 𝒜), s1⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, s2⟩) this
  rw [ENNReal.toReal_add (top _) s2, ENNReal.toReal_add (top _) s1, ENNReal.toReal_add (top _) sum,
    ENNReal.toReal_sum fun p _ => top _] at this
  have hm : (lazy Point.law (if 1 < w then Leak.run P I n 𝒜 >>= fun x => msisEnd P I (Leak.bare x) else pure False)
      (fun _ => none) True).toReal = if 1 < w then World.rom.msis87 (Leak.toMsis P I n 𝒜) else 0 := by
    split_ifs
    · exact (Leak.msis_eq n 𝒜).symm
    · show (PMF.pure False True).toReal = 0
      simp
  simp only [Leak.outside, Leak.euf_eq, chance, Count.clashChance, gameD_eq, ← hm]
  linarith
theorem own_le (P : Params) (n qS w qI : ℕ) : own P n qS w qI ≤ own P n (2 * qS + n) w qI := by
  unfold own; gcongr; omega
end Nilas.Sent

namespace Nilas.Sent
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}
/-- The steps from an honest win down to the one-signer games. -/
theorem toCores {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} {v : Rules} (giv : Given P I qS U w qI 𝒜) (bounds : v.Bounds Move.isOracle 𝒜) :
    let m := own P n qS w qI
    let root := √(∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)
    (gameD P I U n).chance 𝒜 ≤
      v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 + root ^ 2 ∧ 0 ≤ root := by
  obtain ⟨prof, own₀, msgs⟩ := boxCountsD (n := n) (Finset.range U) giv
  have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
  obtain ⟨-, -, mono⟩ := owns _ _ _ _ _ _ _ _ (toBoxD P I U n (Finset.range U)) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
  obtain ⟨pass, -, -⟩ := passes _ _ _ _ _ _ _ _ (toBoxD P I U n (Finset.range U)) Move.isOracle Veiled.Call.isAsk _ prof
  set N := own P n qS w qI with hN
  have big : 2 * ((P.T + 1) * qS + 2) ≤ N := by
    rw [hN, own]; nlinarith [Nat.zero_le (n * (20 + 6 * P.T + qI)), Nat.zero_le ((w + P.T) * (12 + qI)),
      Nat.zero_le (qS * P.T), Nat.zero_le (qS * qI)]
  have ne : Nonempty (toBoxD P I U n (Finset.range U)).σ := ⟨((((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩), [])⟩
  have under := pass ne 𝒜 v.toGains (N - 2 * ((P.T + 1) * qS + 2)) (mono _ _ (Nat.zero_le _) own₀) bounds.1
  have seeds : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal card_Seed
  have digs : Fintype.card Dig = 2 ^ 512 := by exact_mod_cast card_Dig
  have hands : (Fintype.card (Handle P U) : ℝ) = handles P U := by simp [handles]
  obtain ⟨b, b'⟩ := Veiled.veiling (Handle P U) Label Seed Dig Pair (Label.Pd P.b) (2 ^ 512) _ (2 * ((P.T + 1) * qS + 2)) _ _
    (Nat.pow_pos two_pos) digs.ge msgs le_rfl under
  have e : 2 * ((P.T + 1) * qS + 2) + 1 * (N - 2 * ((P.T + 1) * qS + 2)) = N := by omega
  have e' : (2 : ℝ) * 2 ^ 384 = 2 ^ 385 := (pow_succ' 2 384).symm
  simp only [Gains.under, max_self, e, seeds, e', hands, Nat.cast_pow, Nat.cast_ofNat] at b b'
  have late : (lateBox P U ∅).chance ((toBoxD P I U n (Finset.range U)).run 𝒜) ≤
      ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u 𝒜) :=
    (guessesD n 𝒜).trans (Finset.sum_le_sum fun u _ =>
      (Veiled.deferring (Handle P U) Label Seed Dig Pair (Label.Pd P.b) {h | h.1.val = u} _).trans (fromLateD n u 𝒜))
  have h0 : 0 ≤ handles P U := mul_nonneg U.cast_nonneg (add_nonneg P.cap.cast_nonneg one_pos.le)
  have notes : (((P.T + 1) * qS : ℕ) : ℝ) * handles P U / 2 ^ 512 ≤ N * handles P U / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0) (pow_pos two_pos 512).le
  have l := add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 N (handles P U / 2 ^ 384))))
    (le_refl (v.factor 1 N (2 ^ 512)))) notes
  have r := b'.trans (add_le_add (Real.sqrt_le_sqrt l) le_rfl)
  have h3 := toEarlyD (U := U) n 𝒜
  have h4 := root_mono l b'
  exact ⟨by linarith, r⟩

theorem boundRules_all : Sent.BoundRules := by
  intro P I _ W eS μ n qS U w qI 𝒜 v fit hI hA hv
  have giv : Given P I (2 * qS + n) U w qI (Leak.spread P I n U 𝒜) := ⟨hI, Leak.moves_spread hA⟩
  have hv' := Leak.rules_spread (n := n) hI hA hv
  obtain ⟨a, a0⟩ := toCores (n := n) giv hv'
  have core : ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) ≤
      ∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ (((v.under id (Leak.extra P qS qI)).under (fun k => max k 2)
        (own P n (2 * qS + n) w qI)).set 1 (4 * P.cap + 8 * w + 6) P.cap (P.cap * μ)) (Leak.toCore P I n U u 𝒜) :=
    Finset.sum_le_sum fun u _ =>
      Answered.boundRules (signer P) W eS μ fit _ w _ (Leak.coreRulesC giv hv' u).2 (Leak.coreRulesC giv hv' u).1
  have b := root_mono (add_le_add (add_le_add (add_le_add core le_rfl) le_rfl) le_rfl) a0
  have c := to_marks (n := n) hA
  have z : Count.clashChance P I n 𝒜 ≤ (v.under id (Leak.extra P qS qI)).collide 1 (own P n (2 * qS + n) w qI) (1 / 2 ^ 512) :=
    Count.clash_le (N := own P n (2 * qS + n) w qI + 1 * Leak.extra P qS qI) hI hA hv.1 ((own_le ..).trans (Nat.le_add_right ..))
  unfold Count.rulesSide
  dsimp only at a b ⊢
  linarith
theorem bound_all : Sent.Bound := by
  intro P I _ W eS μ n q₀ qS₀ U w qI 𝒜 fit hI hA hq
  have mv := Leak.moves_spread (n := n) hA
  have c := to_marks (n := n) hA
  have cl : Count.clashChance P I n 𝒜 ≤ (Rules.counted (q₀ + Leak.extra P qS₀ qI)).collide 1 (own P n (2 * qS₀ + n) w qI) (1 / 2 ^ 512) :=
    Count.clash_le hI hA ((rulesMeet _ _ _ _ Leak.Call.isOracle).1 𝒜 _ fun i => ((hq i).mono (Nat.le_add_right ..)).law).1 (own_le ..)
  have cnt : Counted P I (Leak.spread P I n U 𝒜) (q₀ + Leak.extra P qS₀ qI) (2 * qS₀ + n) U w :=
    fun i => ⟨Leak.oracles_spread hI hA hq i, mv i⟩
  unfold Count.classicalSide
  generalize q₀ + Leak.extra P qS₀ qI = q at *
  generalize 2 * qS₀ + n = qS at *
  have hv : (Rules.counted q).Bounds Move.isOracle (Leak.spread P I n U 𝒜) :=
    (rulesMeet _ _ _ _ Move.isOracle).1 _ q fun i => Prog.Calls.law (cnt i).1
  obtain ⟨a, -⟩ := toCores (n := n) ⟨hI, mv⟩ hv
  have core : ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) ≤
      ∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ
        (P.cap * ((calls P n q qS w qI : ℝ) + 4 * P.cap + 8 * w + 6) * μ) (Leak.toCore P I n U u 𝒜) :=
    Finset.sum_le_sum fun u _ => Answered.bound (signer P) W eS μ fit _ _ w (Leak.countsC hI cnt u).1 (Leak.countsC hI cnt u).2
  have c0 : 0 ≤ ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) :=
    Finset.sum_nonneg fun u _ => ENNReal.toReal_nonneg
  set m : ℕ := own P n qS w qI with hm
  set N : ℕ := calls P n q qS w qI with hN'
  have hNm : ((1 : ℕ) : ℝ) * q + m = N := by simp only [hN', hm, calls, own]; push_cast; ring
  have mN : (m : ℝ) ≤ N := by rw [← hNm]; have : (0 : ℝ) ≤ q := q.cast_nonneg; push_cast; linarith
  have col : (Rules.counted q).collide 1 m (1 / 2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have fac : (Rules.counted q).factor 1 m (2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  have hid : (Rules.counted q).hideE 1 m (handles P U / 2 ^ 384) = N * (handles P U / 2 ^ 384) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have hX : (Rules.counted q).hideX 1 m (handles P U / 2 ^ 384) = 0 := rfl
  have h0 : 0 ≤ handles P U := by unfold handles; positivity
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have e385 : (2 : ℝ) ^ 385 = 2 * 2 ^ 384 := pow_succ' 2 384
  rw [col, fac, hid, hX, add_zero, e385] at a
  rw [col] at cl
  have p0 := pair_nonneg N
  have x0 : (0 : ℝ) < 2 ^ 384 := by positivity
  have y0 : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 384 = x at *
  generalize (2 : ℝ) ^ 512 = y at *
  generalize handles P U = H at *
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg c0 (mul_nonneg N0 (div_nonneg h0 x0.le)))
    (mul_nonneg (div_nonneg p0 two_pos.le) (div_nonneg one_pos.le y0.le))) (div_nonneg (mul_nonneg m0 h0) y0.le))] at a
  have b1 : 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y ≤ N * (2 * N + H) / y := by
    rw [show 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y = (3 * (N * (N - 1) / 2) + m * H) / y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right mN h0]) y0.le
  have b2 : H ^ 2 / (2 * x) + N * (H / x) ≤ H * (N + H) / x := by
    rw [show H ^ 2 / (2 * x) + N * (H / x) = (H ^ 2 / 2 + N * H) / x by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) x0.le
  dsimp only
  linarith
theorem boundQuantum_all : Sent.BoundQuantum := fun P I _ W eS μ n qS U w qI q d k 𝒜 fit hI moves caps =>
  boundRules_all P I W eS μ n qS U w qI 𝒜.shadow _ fit hI moves ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRows_all : Sent.AtRows := by
  intro w hw T L n q₀ qS₀ U m 𝒜 hA hq hN hU
  have b := bound_all _ _ _ _ _ n q₀ qS₀ U m _ 𝒜 (fit hw T) (stock_bounded L) hA hq
  simp only [Count.classicalSide] at b
  generalize q₀ + Leak.extra (rowParams w T) qS₀ (2 * L + 4) = q at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ calls (rowParams w T) n q qS m (2 * L + 4) := by unfold calls; nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set N := calls (rowParams w T) n q qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c1 := cap_row hw T
  have c1' : (w.cap : ℝ) ≤ 3963 := c1
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : handles (rowParams w T) U ≤ 2 ^ 40 * 3964 := by linarith
  have c6 : ((w.cap + 1 : ℕ) : ℝ) ≤ 3964 := by push_cast; linarith
  have e1 : (N * (2 * N + handles (rowParams w T) U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 512 := by gcongr
  have e2 : (handles (rowParams w T) U * (N + handles (rowParams w T) U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 3964 * (2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 384 := by gcongr
  have e3 : ((rowParams w T).cap * (N + 4 * (rowParams w T).cap + 8 * m + 6) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (3963 * (2 ^ 128 + 4 * 3963 + 8 * 2 ^ 128 + 6) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := Count.sum_row hw T L n U 𝒜 (μ := 16 / 2 ^ 1000) e3
  have e4 : (U * ((w.cap : ℝ) ^ 2 * (16 / 2 ^ 1000) + (w.cap + 1 : ℕ) * (1 / 2 ^ 800)) : ℝ) ≤
      2 ^ 40 * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (1 / 2 ^ 800)) := by gcongr
  linarith
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRowsQuantum_all : Sent.AtRowsQuantum := by
  intro w hw T L n q d h qS₀ U m N 𝒜 caps hA hN hd hU hN'
  have b := boundQuantum_all _ _ _ _ _ n qS₀ U m _ q d h 𝒜 (fit hw T) (stock_bounded L) hA caps
  simp only [Count.rulesSide] at b
  generalize Leak.extra (rowParams w T) qS₀ (2 * L + 4) = e at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ own (rowParams w T) n qS m (2 * L + 4) ∧ 40 ≤ own (rowParams w T) n qS m (2 * L + 4) := by
    unfold own; constructor <;> nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set o := own (rowParams w T) n qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  set H := handles (rowParams w T) U
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + e) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN₁ : q + h + (o + 1 * e) ≤ N := by omega
  have g1 := factor_le (d := d) hN₁
  have g2 := collide_le hN₁ hd
  have g3 : (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 3964 / 2 ^ 384)) :=
    (hideX_sq hN₁ (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 (o + 1 * e) (H / 2 ^ 384) ≤ N * (U * 3964 / 2 ^ 384) :=
    (hideE_le hN₁ (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 3964) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under id e).under (fun k => max k 2) o).set 1 (4 * (rowParams w T).cap + 8 * m + 6) (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      push_cast
      rw [show max (1 : ℝ) 2 = 2 from max_eq_right one_le_two]
      linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (3963 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 3964 * (N * 3964) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have c1' : (w.cap : ℝ) ≤ 3963 := c1
  have c7 : ((w.cap + 1 : ℕ) : ℝ) ≤ 3964 := by push_cast; linarith
  have s' : (U * ((w.cap : ℝ) ^ 2 * (16 / 2 ^ 1000) + (w.cap + 1 : ℕ) * (2 * (1 / 2 ^ 361))) : ℝ) ≤
      U * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (2 * (1 / 2 ^ 361))) := by gcongr
  have s := (Count.sum_row hw T L n U 𝒜.shadow (μ := 16 / 2 ^ 1000) g6).trans (add_le_add le_rfl s')
  have p := Count.lattice_nonneg T L n U 𝒜.shadow
  refine b.trans ((add_le_add le_rfl (root_le (y := 1.004 * Count.lattice w T L n U 𝒜.shadow +
    U * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (2 * (1 / 2 ^ 361))) +
    N * (U * 3964 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 3964) / 2 ^ 512) (add_le_add (add_le_add (add_le_add s g4) g1) g5) (by positivity) g3')).trans ?_)
  have k : ((Rules.quantum q d h).under id e).collide 1 o (1 / 2 ^ 512) = (Rules.quantum q d h).collide 1 (o + 1 * e) (1 / 2 ^ 512) := rfl
  linarith
end Nilas.Sent
