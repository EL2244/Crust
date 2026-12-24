import MoulinMajority.StandardKem.Statement
import MoulinMajority.Proof.KemRun
import Moulin.TwoPhase.Proof.Core
import Common.Tools.Same
import Common.OracleGames.Proof.CountLaw
/-! # The step to the usual game -/
noncomputable section
namespace MoulinMajority.StandardKem
open Classical Finset Common Common.Hop Moulin.TwoPhase MoulinMajority.KemHyb
open scoped ENNReal

abbrev tell : Bytes × Coins → CcaReply none := id
abbrev give (ct : Bytes) : Option Coins → CcaReply (some ct) := id
variable (K : Kem) (D : Bytes → Prog (Option Bytes) CcaReply Bool)
def inGame (own : Bool) : ℝ≥0∞ := mean (unif (Dig × Coins × Coins)) fun x =>
  val (late tell give K.dec) (fun b _ => indB b) (D (start K own x).1) (start K own x).2
def inSolver (own : Bool) : ℝ≥0∞ := mean (unif (Dig × Coins × Coins)) fun x =>
  val (early tell give K.dec (K.gen x.1).2) won (D (start K own x).1) ((start K own x).2.2.1, false, false)
def hits : ℝ≥0∞ := mean (unif (Dig × Coins × Coins)) fun x => hit give K.dec (K.gen x.1).2 (K.enc (K.gen x.1).1 x.2.1).1 (D (K.gen x.1).1)
theorem game_eq (own : Bool) : (K.game own).chance D = (inGame K D own).toReal := by
  have e : gameLaw K = late tell give K.dec := by funext x s; cases x <;> rfl
  rw [chance_game, e]; rfl
theorem run_eq (sk : Bytes) (y : Bytes × Coins) {g : (z : Empty ⊕ Bytes) → Prog Empty Nothing (Decaps z)}
    (hg : ∀ c, g (.inr c) = .ret (if c = y.1 then none else some (K.dec sk c))) (p : Prog (Option Bytes) CcaReply Bool) (a b : Bool) (T) :
    mean (lawWith Env.closed.answer ((Prod.fst <$> (p.serve toStandard.host (y, a, b) >>= fun r => toStandard.last r.1 r.2).serve
      (keeps toStandard.ν) T).via g) ()) (fun r => ind r.1) = val (early tell give K.dec sk) won p (y, a, b) := by
  induction p generalizing a b with
  | ret o => exact (mean_pure ..).trans (val_ret' (h := early tell give K.dec sk) (f := won)).symm
  | draw q k ih => rw [val_draw']; exact (mean_bind ..).trans (congrArg _ (funext fun c => ih c a b))
  | ask x k ih =>
    rcases x with _ | ct
    · rw [val_ask' rfl]; exact ih ..
    · rw [val_ask' rfl, ← ih]
      change mean (lawWith _ ((g (.inr ct)).bind _) ()) _ = _
      rw [hg]; rfl
theorem solver_eq : standard K (toStandard.run D) = |(inSolver K D true).toReal - (inSolver K D false).toReal| := by
  simp only [standard, Common.Kem.cca, Env.pr_eq_mean, drawn, bind_map_left, mean_lawWith_sample_seq, inSolver, mean_unif_prod, start, if_true,
    Bool.false_eq_true, if_false]
  refine congrArg abs (congrArg₂ _ ?_ ?_) <;> refine congrArg _ ((mean_pure ..).trans (congrArg _ (funext fun d => congrArg _ (funext fun c =>
    congrArg _ (funext fun u => ?_))))) <;>
    refine run_eq K (K.gen d).2 (_, _) (fun ct => ?_) (D (K.gen d).1) false false _ <;>
    exact if e : ct = (K.enc (K.gen d).1 c).1 then (@if_pos _ (propDecidable _) e _ _ _).trans (congrArg Prog.ret (if_pos e).symm)
      else (@if_neg _ (propDecidable _) e _ _ _).trans (congrArg Prog.ret (if_neg e).symm)
theorem inGame_ne (own) : inGame K D own ≠ ⊤ := mean_ne_top _ fun _ => val_le_one' (fun _ _ => indB_le _) _ _
theorem hits_ne : hits K D ≠ ⊤ := mean_ne_top _ fun _ => hit_le_one ..
theorem near (own) : inSolver K D own ≤ inGame K D own ∧ inGame K D own ≤ inSolver K D own + hits K D :=
  ⟨mean_mono _ fun _ _ => (between ..).1, (mean_mono _ fun _ _ => (between ..).2).trans_eq (mean_add ..)⟩
def peak (d : Dig) : ℝ≥0∞ := ⨆ ct, (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}
theorem peak_le (d) : peak K d ≤ 1 := iSup_le fun _ => (mean_ind ..).symm.trans_le (mean_ind_le_one ..)
theorem hits_le {e : ℕ} (h : ∀ y, Law.Calls Option.isSome (D y) e) : (hits K D).toReal ≤ e * spread K := by
  have : hits K D ≤ e * mean (unif Dig) (peak K) := by
    simp only [hits, mean_unif_prod, mean_const, ← mean_mul]
    exact mean_mono _ fun d _ => hit_le give K.dec _ _ _ (fun ct => (mean_ind ..).trans_le (le_iSup (fun ct => (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}) ct)) _ e (h _)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top e) (mean_ne_top _ (peak_le K))) this).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem run_calls {p : Prog (Option Bytes) CcaReply Bool} {e : ℕ} (h : Law.Calls Option.isSome p e) (s T) : Law.Calls (fun _ => true)
    (Prod.fst <$> (p.serve toStandard.host s >>= fun r => toStandard.last r.1 r.2).serve (keeps toStandard.ν) T) e := by
  induction p generalizing e s with
  | ret o => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih =>
    rcases x with _ | ct
    · exact ih _ (h.2 _) _
    · exact ⟨h.1, fun r => ih r (h.2 r) _⟩
theorem stepped : Step := fun K D e h => ⟨by
  rw [Kem.cca, game_eq, game_eq, solver_eq]
  exact gap_le (inGame_ne K D _) (inGame_ne K D _) (hits_ne K D) (near ..) (near ..) (hits_le K D h), fun y => run_calls (h y.1) _ _⟩
theorem fewer {p : Prog (Option Bytes) CcaReply Bool} {e : ℕ} (h : Law.Calls (fun _ => !false) p e) : Law.Calls Option.isSome p e := by
  induction p generalizing e with
  | ret o => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem many_of (sum : ManyKeys.Summed) : ManyToOne := fun G k B e ε h => by
  refine (sum G k B).trans ((sum_le_card_nsmul _ _ (#{p | k.host p = p} * (ε + e * spread k.K)) fun m hm => ?_).trans_eq (by rw [nsmul_eq_mul, card_range, mul_assoc]))
  refine (sum_le_card_nsmul _ _ (ε + e * spread k.K) fun p hp => ?_).trans_eq (nsmul_eq_mul ..)
  obtain ⟨a, b⟩ := h m (mem_range.1 hm) p (mem_filter.1 hp).2
  exact (stepped k.K _ e fun y => fewer (a y)).1.trans (add_le_add b le_rfl)
theorem card_coins : (Fintype.card Coins : ℝ≥0∞)⁻¹ = 1 / 2 ^ 256 := by
  rw [show Fintype.card Coins = 2 ^ 256 by simp [Coins]]; norm_num
theorem real_floor : ((1 : ℝ≥0∞) / 2 ^ 256).toReal = 1 / 2 ^ 256 := by simp
theorem peak_ge (d) : 1 / 2 ^ 256 ≤ peak K d := by
  refine le_iSup_of_le (K.enc (K.gen d).1 0).1 ?_
  rw [← mean_ind, ← card_coins, ← unif_apply (0 : Coins), ← mean_ind_eq]
  exact mean_ind_mono _ fun c _ e => by rw [e]
theorem peak_eq {d} (inj : Function.Injective fun c => (K.enc (K.gen d).1 c).1) : peak K d ≤ 1 / 2 ^ 256 := by
  refine iSup_le fun ct => ?_
  rw [← mean_ind]
  by_cases e : ∃ c, (K.enc (K.gen d).1 c).1 = ct
  · obtain ⟨c, rfl⟩ := e
    rw [← card_coins, ← unif_apply c, ← mean_ind_eq]
    exact mean_ind_mono _ fun _ _ e => inj e
  · exact ((mean_ind_eq_zero ..).2 fun c _ u => e ⟨c, u⟩).trans_le zero_le
theorem spread_le {g : Dig → ℝ≥0∞} (one : ∀ d, g d ≤ 1) (h : ∀ d, peak K d ≤ 1 / 2 ^ 256 + g d) :
    spread K ≤ 1 / 2 ^ 256 + (mean (unif Dig) g).toReal := by
  have t := mean_ne_top (unif Dig) one
  have f : (1 : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := by simp
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f, t⟩) ((mean_mono _ fun d _ => h d).trans_eq ?_)).trans_eq ?_
  · rw [mean_add, mean_const]
  · rw [ENNReal.toReal_add f t, real_floor]
theorem spreadFloor : SpreadFloor := fun K => by
  refine ⟨real_floor ▸ ENNReal.toReal_mono (mean_ne_top _ (peak_le K)) (le_mean _ fun d _ => peak_ge K d), fun inj => ?_, ?_, fun op => ?_⟩
  · exact (congrArg ENNReal.toReal ((congrArg _ (funext fun d => le_antisymm (peak_eq K (inj d)) (peak_ge K d))).trans (mean_const ..))).trans real_floor
  · rw [← mean_ind]
    refine spread_le K (fun _ => ind_le_one _) fun d => ?_
    by_cases inj : Function.Injective fun c => (K.enc (K.gen d).1 c).1
    · exact (peak_eq K inj).trans le_self_add
    · rw [ind_pos inj]; exact (peak_le K d).trans le_add_self
  · rw [← mean_ind, mean_unif_prod]
    refine spread_le K (fun _ => mean_ind_le_one ..) fun d => iSup_le fun ct => ?_
    rw [← mean_ind, ← card_coins, ← unif_apply (op (K.gen d).2 ct), ← mean_ind_eq, ← mean_add]
    refine mean_mono _ fun c _ => ?_
    by_cases e : (K.enc (K.gen d).1 c).1 = ct
    · by_cases u : c = op (K.gen d).2 ct
      · rw [ind_pos u]; exact (ind_le_one _).trans le_self_add
      · rw [ind_pos (show op (K.gen d).2 (K.enc (K.gen d).1 c).1 ≠ c from fun v => u (by rw [← e]; exact v.symm))]
        exact (ind_le_one _).trans le_add_self
    · exact (le_of_eq (ind_neg e)).trans zero_le
theorem exact_of (K : Kem) (D : Bytes → Prog (Option Bytes) CcaReply Bool) (z : hits K D = 0) : standard K (toStandard.run D) = K.cca D := by
  have e (own) : inGame K D own = inSolver K D own := le_antisymm ((near K D own).2.trans_eq (by rw [z, add_zero])) (near K D own).1
  rw [Kem.cca, game_eq, game_eq, solver_eq, e, e]
theorem keepsAdvantage : KeepsAdvantage := fun K D h => by
  have z : hits K D = 0 := by
    have := hits_le K D h
    rw [Nat.cast_zero, zero_mul] at this
    exact ((ENNReal.toReal_eq_zero_iff _).1 (this.antisymm ENNReal.toReal_nonneg)).resolve_right (hits_ne K D)
  exact exact_of K D z
def flat : Kem := ⟨fun _ => ([], []), fun _ _ => ([], 0), fun _ _ => 0, fun _ => True, fun _ => True⟩
def opener (_ : Bytes) : Prog (Option Bytes) CcaReply Bool := .ask (some []) fun r => .ask none fun x => .ret (decide (r = some x.2))
theorem needsSpread : NeedsSpread := by
  refine ⟨flat, opener, by simp [Kem.fail, flat], ?_, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩
  · have this (d) : peak flat d = 1 := le_antisymm (peak_le ..) (le_iSup_of_le [] (by rw [← mean_ind]; simp [flat]))
    exact (congrArg ENNReal.toReal ((congrArg _ (funext this)).trans (mean_const ..))).trans ENNReal.toReal_one
  · have v (own) (x : Dig × Coins × Coins) : val (late tell give flat.dec) (fun b _ => indB b) (opener (start flat own x).1) (start flat own x).2 =
        ind ((if own then 0 else x.2.2) = 0) := by
      rw [opener, val_ask' rfl, val_ask' rfl, val_ret']
      change indB (decide (some (0 : Coins) = some (if own then 0 else x.2.2))) = _
      by_cases e : (if own then 0 else x.2.2) = (0 : Coins)
      · rw [e, ind_pos rfl, decide_eq_true rfl]; rfl
      · rw [ind_neg e, decide_eq_false fun u => e (Option.some.inj u).symm]; rfl
    rw [Kem.cca, game_eq, game_eq]
    simp only [inGame, v, mean_unif_prod, mean_const, if_true, Bool.false_eq_true, if_false, ind_true, mean_ind_eq, unif_apply, card_coins, real_floor,
      ENNReal.toReal_one]
    exact abs_of_nonneg (by norm_num)
  · have v (own) : inSolver flat opener own = 0 := by
      refine (congrArg _ (funext fun x => ?_)).trans (mean_const _ 0)
      rw [opener, val_ask' rfl, val_ask' rfl, val_ret']
      exact ind_neg fun u => u.2 rfl
    rw [solver_eq, v, v]; simp
def searcher (K : Kem) (ek : Bytes) : Prog (Option Bytes) CcaReply Bool := .ask none fun x => .ret (decide (∃ c, K.enc ek c = x))
theorem no_calls (K : Kem) (inj : ∀ d, Function.Injective fun c => (K.enc (K.gen d).1 c).1) :
    standard K (toStandard.run (searcher K)) = 1 - 1 / 2 ^ 256 := by
  rw [keepsAdvantage K (searcher K) fun _ => ⟨le_rfl, fun _ => trivial⟩]
  have v (own) (x : Dig × Coins × Coins) : val (late tell give K.dec) (fun b _ => indB b) (searcher K (start K own x).1) (start K own x).2 =
      ind ((if own then (K.enc (K.gen x.1).1 x.2.1).2 else x.2.2) = (K.enc (K.gen x.1).1 x.2.1).2) := by
    rw [searcher, val_ask' rfl, val_ret']
    change indB (decide (∃ c, K.enc (K.gen x.1).1 c = ((K.enc (K.gen x.1).1 x.2.1).1, if own then (K.enc (K.gen x.1).1 x.2.1).2 else x.2.2))) = _
    by_cases e : (if own then (K.enc (K.gen x.1).1 x.2.1).2 else x.2.2) = (K.enc (K.gen x.1).1 x.2.1).2
    · rw [e, ind_pos rfl, decide_eq_true ⟨x.2.1, rfl⟩]; rfl
    · rw [ind_neg e, decide_eq_false]; · rfl
      rintro ⟨c, hc⟩
      have h1 : (K.enc (K.gen x.1).1 c).1 = (K.enc (K.gen x.1).1 x.2.1).1 := by rw [hc]
      have : c = x.2.1 := inj x.1 h1
      subst this
      exact e (by simpa using (congrArg Prod.snd hc).symm)
  rw [Kem.cca, game_eq, game_eq]
  simp only [inGame, v, mean_unif_prod, mean_const, if_true, Bool.false_eq_true, if_false, ind_true, mean_ind_eq, unif_apply, card_coins, real_floor,
    ENNReal.toReal_one]
  exact abs_of_nonneg (by norm_num)
theorem countsSeeNoWork : CountsSeeNoWork := fun K inj => ⟨searcher K, fun _ => ⟨le_rfl, fun _ => trivial⟩, no_calls K inj⟩
end MoulinMajority.StandardKem
