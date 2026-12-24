import MoulinHelped.Live.Proof.Completes.Top
import MoulinHelped.Live.Proof.Keygen.BeforeCommit
import MoulinHelped.Live.Proof.Keygen.Law
import MoulinHelped.Live.Proof.Keygen.Middle
import MoulinHelped.Live.Proof.Keygen.Runs
import MoulinHelped.Live.Proof.Keygen.Wide
/-! # Liveness of helped Moulin: key generation ends well -/
open MoulinMajority MoulinMajority.Live
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinHelped.Live
set_option exponentiation.threshold 3000
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles} {D : Driver G}

theorem strict_le_mid (hG : G.Ok) (E : State G → Prop) (A : Prog (Move G) Move.Reply α) :
    worth Task.plan (strict G g) (fun _ s => if s.2 = false ∧ E s.1 then 1 else 0) A (GameState.init.2, false) ≤
      .ofReal (samplerFactor G) * worth Task.plan (midMode g) (fun _ s => if s.2 = false ∧ E s.1 then 1 else 0) A (GameState.init.2, false) := by
  have hρ := planned G hG
  set pay : Pay (later G g) α := fun _ s => if s.2 = false ∧ E s.1 then 1 else 0
  have ok := later_ok (G := G) g (fun (_ : α) _ => pure false)
  have hU : (later G g).Ok pay := ⟨fun a s => by simp only [pay]; split_ifs <;> simp,
    ⟨ok.lost.1, fun a s hs => if_neg fun e => Bool.noConfusion ((show s.2 = true from hs).symm.trans e.1), ok.lost.2.2⟩, ok.kin⟩
  have zero : strict G g = mode' Task.plan (later G g) true (·.redraw Task.plan) 0 := by
    unfold strict mode'; congr 1; funext w a κ; simp
  have up (k : ℕ) : worth Task.plan (strict G g) pay A (GameState.init.2, false) ≤
      worth Task.plan (mode' Task.plan (later G g) true (·.redraw Task.plan) k) pay A (GameState.init.2, false) := by
    induction k with
    | zero => rw [zero]
    | succ k ih => exact ih.trans (redraws G α _ _ pay A _ hG hρ hU k)
  refine ((up G.maxRuns).trans (worth_redraw_le programs keeps hG hρ _ _ pay A _)).trans ?_
  refine (wides_plain g pay A _ hG).trans ((mul_le_mul_right (sums_plain g pay A _ hG) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
theorem network_le {i : Party G} (hi : ((G.members D.committee).sort (· ≤ ·)).head? = some i) (n : ℕ) :
    avg (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false)) (fun r => mark1 (r.1.1.1.committee ≠ D.committee)) ≤
      avg (lawWith (step Task.plan (strict G g)) (keyedI D i D.runs { left := n + 1 }) (.empty, GameState.init.2, false))
        fun r => mark1 (r.1.1.key.committee ≠ D.committee) := by
  rw [network, Cheaters.withRecords]
  erw [lawWith_bind]
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg (F' := fun y => mark1 (y.1.1.1.committee ≠ D.committee)) fun y _ => avg_le_of _ _ _ fun r hr => ?_) ?_)
  · erw [lawWith_bind] at hr
    obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact le_rfl
  rw [besideT_drop, lawWith_map, Tool.Hyb.avg_map, drop_bind, drop_hearS]
  change avg (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _) _ ≤ _
  rw [Prog.serve, lawWith_bind]
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg (F' := fun x => mark1 ((x.1.1 : CorruptReply G).key.committee ≠ D.committee)) fun x _ =>
    avg_le_of _ _ _ fun r hr => le_of_eq ?_) (le_of_eq ?_))
  · rw [drop_bind] at hr
    have key {β : Type} (p : Coordinator G β) (K : KeyInfo) (z : St (later G g)) : Gives (strict G g) (p >>= fun l => pure (K, l)) {} z fun y _ _ => y.1 = K :=
      Gives.bind (anyGives.mono fun _ _ _ _ => Gives.pure rfl)
    exact congrArg (fun key : KeyInfo => mark1 (key.committee ≠ D.committee)) (Wp.sound (faithful D (n + 1)) (key _ _ _) _ r hr)
  · dsimp only [faithful]
    rw [if_pos ⟨rfl, rfl, rfl⟩, hi, Option.elim, keyed_eq, lawWith_map, lawWith_map]
    erw [Tool.Hyb.avg_map, Tool.Hyb.avg_map]
    rfl
theorem keyBound_of {ε ε' : ℝ} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (early : EarlyEnds (.ofReal ε)) (wrap : WrapRare (.ofReal ε')) : KeyBound ε ε' := by
  intro G D n k k' l u v hG room ne hl hu hv
  have hρ := planned G hG
  obtain ⟨i, hi⟩ : ∃ i, ((G.members D.committee).sort (· ≤ ·)).head? = some i := by
    obtain ⟨j, hj⟩ := ne
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have hi' : i ∈ G.members D.committee := (mem_sort _).1 (List.mem_of_mem_head? hi)
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  set a : ℝ≥0∞ := (1 + (u - 1 : ℕ) * .ofReal ε) ^ D.runs / u ^ (k + 1)
  set b : ℝ≥0∞ := (1 + (v - 1 : ℕ) * .ofReal ε') ^ D.runs / v ^ (k' + 1)
  set c : ℝ≥0∞ := .ofReal (samplerFactor G) * (((1 + 12 * l) / 13) ^ D.runs / l ^ (D.runs - k - k'))
  have fix (g : Oracles) : fixed g ((Correct.watched fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).play (network D n)) true ≤
      0 * fixed g (pure false : Box.X Bool) true + fixed g (pure false : Box.X Bool) true + (d + a + b + c) := by
    rw [fixed_ind (fun (o : Output G) _ => o.1.1.committee ≠ D.committee)]
    refine le_add_left ((network_le hi n).trans ?_)
    set P := keyedI D i D.runs { left := n + 1 }
    have e₁ := Correct.lost_le (g := g) hG fun _ => P
    have e₂ : avg (lawWith (step Task.plan (strict G g)) P (.empty, GameState.init.2, false)) (fun r => (((u : ℝ≥0∞) ^ (k + 1))⁻¹) * u ^ r.1.2) ≤ a := by
      rw [avg_mul_left, mul_comm]
      exact mul_le_mul_left (early_weight hG hi' early hu _ .refl) _
    have calls : Law.Calls opensKey P D.runs := Law.calls_map.1 (keyed_eq (D := D) i _ _ ▸ opens_keyed D i _ _)
    have e₃ := wrap G _ g P D.committee (k' + 1) v _ hG hv calls
    have e₄ := (strict_le_mid (g := g) hG (ManySpoilt g D.committee (D.runs - k - k')) P).trans
      (mul_le_mul_right (spoiltRare_of keyLaw_fails G _ g P D.committee _ l _ hG ne hl calls) _)
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄)
    unfold worth Hop.val
    rw [← avg_add', ← avg_add', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    by_cases lost : r.2.2.2 = true
    · exact (mark1_le _).trans (le_add_right (le_add_right (le_add_right (le_of_eq (if_pos lost).symm))))
    rcases keyed_path hG hρ hi' room D.runs 0 ∅ (Nat.zero_add _) .refl (by simp [World.empty]) (by simp [cnt, World.empty]) nofun r hr
      with h | h | ⟨N, h₁, h₂⟩
    · exact absurd h lost
    · rw [mark1_neg (not_not.2 h)]; exact zero_le
    refine (mark1_le _).trans ?_
    have un : r.2.2.2 = false := by simpa using lost
    by_cases many : k + 1 ≤ r.1.2
    · refine le_add_right (le_add_right (le_add_left ?_))
      have p : (u : ℝ≥0∞) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hu)
      rw [← ENNReal.inv_mul_cancel p (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact mul_le_mul_right (pow_le_pow_right₀ (by exact_mod_cast hu) many) _
    have split := card_filter_add_card_filter_not (s := N) fun no => Spoilt g D.committee no r.2.2.1
    by_cases w : k' + 1 ≤ #(N.filter fun no => ¬ Spoilt g D.committee no r.2.2.1)
    · exact le_add_right (le_add_left (le_of_eq (if_pos ⟨un, _, w, fun no e =>
        (h₂ no (mem_filter.1 e).1).resolve_left (mem_filter.1 e).2⟩).symm))
    · exact le_add_left (le_of_eq (if_pos ⟨un, N.filter _, by simp only [card_empty] at h₁; omega, fun no e => (mem_filter.1 e).2⟩).symm)
  have l₀ := lazy_le Box.Ora.law _ _ _ _ _ fix
  have z0 : lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by simp [lazy_pure]
  rw [z0, mul_zero, zero_add, zero_add] at l₀
  have pos {x : ℕ} (h : 1 ≤ x) (m : ℕ) : (x : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.one_le_iff_ne_zero.1 h)
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have at' : a ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (pos hu _)
  have bt : b ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (pos hv _)
  have ct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top (by finiteness) (pos hl _))
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) (Nat.cast_nonneg _)) (by positivity)
  refine (watched_eq _ _).trans_le ((ENNReal.toReal_mono (by finiteness) l₀).trans ?_)
  have one (x : ℕ) (hx : 1 ≤ x) {e : ℝ} (he : 0 ≤ e) : (1 + (x - 1 : ℕ) * ENNReal.ofReal e).toReal = 1 + (x - 1) * e := by
    rw [ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal he, ENNReal.toReal_natCast, Nat.cast_sub hx]
    simp
  rw [ENNReal.toReal_add (by finiteness) ct, ENNReal.toReal_add (by finiteness) bt, ENNReal.toReal_add dt at']
  refine add_le_add (add_le_add (add_le_add hd' (le_of_eq ?_)) (le_of_eq ?_)) (le_of_eq ?_)
  · simp only [a, ENNReal.toReal_div, ENNReal.toReal_pow, one u hu h0, ENNReal.toReal_natCast]
  · simp only [b, ENNReal.toReal_div, ENNReal.toReal_pow, one v hv h0', ENNReal.toReal_natCast]
  · simp only [c, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, samplerFactor]
    rw [ENNReal.toReal_add (by simp) (by finiteness)]
    simp
theorem keyFigure_of (early : EarlyEnds (1 / 2 ^ 16)) : KeyFigure := by
  intro G D n hG room ne e₁
  have h := keyBound_of (ε := 1 / 2 ^ 16) (ε' := 1 / 2 ^ 11) (by norm_num) (by norm_num)
    (by rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
    (by rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; exact wrapRare)
    G D n 13 26 4 1024 32 hG room ne (by decide) (by decide) (by decide)
  refine h.trans ?_
  rw [e₁]
  have r : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have a : (1 + ((1024 : ℕ) - 1 : ℝ) * (1 / 2 ^ 16)) ^ 2048 / (1024 : ℕ) ^ (13 + 1) ≤ 1 / 2 ^ 90 := by norm_num
  have b : (1 + ((32 : ℕ) - 1 : ℝ) * (1 / 2 ^ 11)) ^ 2048 / (32 : ℕ) ^ (26 + 1) ≤ 1 / 2 ^ 90 := by norm_num
  have c : ((1 + 12 * (4 : ℕ) : ℝ) / 13) ^ 2048 / (4 : ℕ) ^ (2048 - 13 - 26) ≤ 1 / 2 ^ 90 := by norm_num
  have := mul_le_mul_of_nonneg_left c r
  rw [add_div, add_div, div_eq_mul_one_div (samplerFactor G)]
  linarith
/-- All runs of key generation fail with chance at most the error of the check plus three tails: of early ends, of wraps
and of keys that fail the tests. -/
theorem keygen_bound : KeyBound (1 / 2 ^ 17) (1 / 2 ^ 11) := keyBound_of (by norm_num) (by norm_num) earlyEnds (by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; exact wrapRare)
/-- With 2,048 runs, key generation fails with chance at most the error of the check plus (2 + the samplers' factor)
2^-90. -/
theorem keygen_figure : KeyFigure := keyFigure_of fun G g D i z s₀ h₁ h₂ h₃ h₄ h₅ h₆ => (earlyEnds G g D i z s₀ h₁ h₂ h₃ h₄ h₅ h₆).trans (by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_left (by norm_num) _)
end MoulinHelped.Live
