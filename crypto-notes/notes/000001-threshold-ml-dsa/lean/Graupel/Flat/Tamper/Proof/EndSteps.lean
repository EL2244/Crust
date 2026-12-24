import Graupel.Flat.Proof.Keys.All
import Graupel.Flat.Proof.Written.All
import Graupel.Flat.Tamper.Proof.Plan
/-! # Flat Graupel after a change: the parts of the last step at a moved vector r -/
noncomputable section
namespace Graupel.Flat.Signer.End.Moved
open Classical Function Common Common.Hop
open Graupel.Flat.Tamper (Turn)
open Graupel.Proof.Sign (Caps Cover Valid yields_digest yields_verify phi_nonneg)
open Graupel.Proof.Hops.Core (muOf length_muOf pure_le avg_mul avg_add)
open Graupel.Rejection (valueDistribution acceptRate)
open Graupel.LastMessage (most unseen)
open Graupel.LastMessage.End (coin_split val_proj pure_decide point most_pos most_lt avg_tsum)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable (C : Caps) (G : Answers) (g : Tables) {k : Plain}

/-- The same public data, with r = 0. -/
abbrev level (k : Plain) : Plain := (k.1, 0)
/-- The rate of acceptance stays below most at each good challenge. -/
def Tilted (k : Plain) : Prop :=
  ∀ l c, GoodChallenge c → acceptRate l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * k.2 i) ≤ most
theorem tilted (fine : Fine k) (d : Turn) : Tilted (d.plain k) := fun l c hc => by
  have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
    by_cases h : i = 0
    · simp [autocorrelation, h]
    · exact_mod_cast hc.2.2.1 i h
  have pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
  have near (r : Fin 128 → ℝ) (b : ℝ) (h : ∀ i, |r i| ≤ b) : |∑ i, (autocorrelation c i : ℝ) * r i| ≤ 128 * (12 * b) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * b) fun i _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w i) (h i) (abs_nonneg _) (by norm_num)
  have a := near k.2 64 fine.2.2
  have a' := near (fun i => d.coset.elim 0 (·.1 i)) 1 fun i => by
    cases d.coset with
    | none => simp
    | some x => exact x.2 i
  have b : |∑ i, (autocorrelation c i : ℝ) * d.gamma.1 i| ≤ 136 * 11900 := by
    have short : ∑ i, (d.gamma.1 i : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.gamma.2
    have few : ∑ i, (autocorrelation c i : ℝ) ^ 2 ≤ 128 * 12 ^ 2 :=
      (Finset.sum_le_card_nsmul _ _ (12 ^ 2) fun i _ => sq_le_sq' (abs_le.1 (w i)).1 (abs_le.1 (w i)).2).trans_eq (by simp)
    refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by norm_num)
    exact (mul_le_mul few short (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num)
  have sum : |∑ i, (autocorrelation c i : ℝ) * (d.plain k).2 i| ≤ 128 * (12 * 64) + (128 * (12 * 1) + 136 * 11900) := by
    simp only [Turn.plain, Turn.drift, mul_add, Finset.sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add a ((abs_add_le ..).trans (add_le_add a' b)))
  have small : |-Rejection.slope * ∑ i, (autocorrelation c i : ℝ) * (d.plain k).2 i| ≤ 1 / 2 ^ 15 := by
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by norm_num [Rejection.slope])
  have e := (abs_le.1 ((Real.abs_exp_sub_one_le (small.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left small zero_le_two))).2
  exact (mul_le_mul (rate l).2 (sub_le_iff_le_add.1 e) (Real.exp_pos _).le (by norm_num)).trans (by norm_num [most])
/-- Codes that differ in fix alone answer all other calls alike. -/
theorem serve_same {Q Z β γ ρ δ σ : Type} {R : Q → Type} {V : Z → Type} (c : Code R V β γ ρ δ σ) (f) {t : Tries β δ} {x}
    (nofix : ∀ y b, x = .use (.fix y) → ¬ Ready C y t b) (pk s) :
    c.serve C pk x (t, s) = ({ c with fixes := f } : Code R V β γ ρ δ σ).serve C pk x (t, s) := by
  cases view C t x with
  | ora z => rfl
  | more nb => rfl
  | fix y b e => exact (nofix y b rfl e).elim
  | opens τ msg W d e => rfl
  | tell τ y μ d e f => rfl
  | close y μ d e => rfl
  | refused u e => rw [serve_refused _ _ _ _ e, serve_refused _ _ _ _ e]

/-! ## The verdict as two coins -/
theorem simulated_split (tilt : Tilted k) (b j dev u) {c} (hc : GoodChallenge c) :
    Rejection.simulated valueDistribution acceptRate k.2 b j c dev u =
      (Rejection.coin most).bind fun d => outcome k.2 d b j c dev u := by
  have e (d : Bool) : outcome k.2 d b j c dev u = valueDistribution.bind fun l => (if d then
      Rejection.coin (acceptRate l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * k.2 i) / most) else .pure false).bind
        fun acc => Rejection.outcome l acc dev (scaledNonce (nonce b j) - u) := by
    cases d
    · simp only [outcome, Bool.false_eq_true, if_false, PMF.pure_bind, Rejection.outcome]; rfl
    · rfl
  simp only [e]
  rw [PMF.bind_comm, Rejection.simulated, Rejection.flag, PMF.bind_bind]
  refine congrArg _ (funext fun l => ?_)
  have s := coin_split (mul_nonneg (rate l).1 (Real.exp_pos _).le) (tilt l c hc)
  rw [PMF.bind_map, ← PMF.bind_bind]
  exact congrArg (PMF.bind · _) s
theorem fixes_split (tilt : Tilted k) (x b set) : fixed G ((simple C k).fixes x b set) =
    (fixed G ((marked C k).fixes x b set)).map fun r => (r.1, clear r.2) := by
  rw [marked_fixes, simple, fixed_fixes]
  simp only [fixed_fixes, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm (Rejection.coin most)]
  refine congrArg _ (funext fun gk => ?_)
  rw [PMF.bind_comm (Rejection.coin most)]
  refine congrArg _ (funext fun o => ?_)
  rw [after_split k.1 gk _ o fun c hc => simulated_split tilt b x.k x.dev (x.shift k.1 gk) hc, PMF.map_bind]
  rfl
theorem serve_split (fine : Fine (level k)) (tilt : Tilted k) (x) (s : Board) : answers C G k (simple C k) x (unmark s.1, s.2) =
    (answers C G k (marked C k) x s).map fun r => (r.1, unmark r.2.1, r.2.2) := by
  obtain ⟨t, s⟩ := s
  by_cases f : ∃ y b, x = .use (.fix y) ∧ Ready C y t b
  · obtain ⟨x, b, rfl, h⟩ := f
    have h' : Ready C x (unmark t) b := ⟨h.1, congrArg cleared h.2.1, h.2.2⟩
    unfold answers
    rw [serve_fix _ _ _ _ h, serve_fix _ _ _ _ h', fixed_map, fixed_map, fixes_split C G tilt, PMF.map_comp, PMF.map_comp]
    refine congrArg₂ _ (funext fun r => ?_) rfl
    exact congrArg (fun u : Tries PlainBlock Try => (some r.1, { u with used := (x.no, x.k) :: t.used }, s))
      (unmark_put t x.τ (.fixed r.2)).symm
  refine (congrArg (fixed G) (serve_same C (simple C k) (simple C (level k)).fixes (t := unmark t)
    (fun y b e r => f ⟨y, b, e, r.1, ?_, r.2.2⟩) ..)).trans
    ((End.serve_split C G fine x (t, s)).trans (congrArg (fun p => (fixed G p).map _)
      (serve_same C (marked C k) (marked C (level k)).fixes (fun y b e r => f ⟨y, b, e, r⟩) ..).symm))
  have := r.2.1; unfold unmark at this; dsimp only at this
  cases a : t.stage y.τ <;> rw [a] at this <;> first | rfl | cases this
theorem split (fine : Fine (level k)) (tilt : Tilted k) (p : Caller) :
    val (answers C G k (simple C k)) (fun o s => fixed G ((simple C k).forges k.1.pk o s) true) p outset ≤
      val (answers C G k (marked C k)) (anywhere G k) p outset := by
  refine (val_proj (h := answers C G k (simple C k)) (fun s : Board => (unmark s.1, s.2)) (serve_split C G fine tilt) _ p
    outset).trans_le (avg_le_avg fun r _ => ?_)
  obtain ⟨_ | f, s⟩ := r
  · exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  have y := ((yields_verify (yields_seen (δ := Bool) G s.2) k.1.pk f.1 f.2).bind
    ((yields_digest (yields_seen G s.2) k.1.pk f.1).bind (f := fun μ => pure (decide (Valid (seen G s.2) k.1.pk f ∧ μ ∉ s.1.freed)))
      (.pure _)) (f := fun ok => digest (read call s.2) k.1.pk f.1 >>= fun μ => pure (decide (ok ∧ μ ∉ s.1.freed)))).fixed
  refine (congrArg (· true) y).trans_le ?_
  rw [anywhere, event, ← pure_decide]
  refine pure_le fun ok => decide_eq_true ?_
  obtain ⟨a, b⟩ := of_decide_eq_true ok
  exact ⟨f, rfl, a, List.not_mem_nil, fun c => b (by rwa [point, List.take_left' (length_muOf ..)] at c)⟩
theorem twin (fine : Fine (level k)) (p : Caller) : val (answers C G k (marked C k)) (anywhere G k) p outset ≤
    .ofReal unseen * val (ghost C G k fun _ b => b) (unwritten G k) p (outset, fun _ => false) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  have e := val_proj (h := answers C G k (marked C k)) (h' := tagged C G k) Prod.fst
    (fun x s => by rw [tagged, ghost, PMF.map_comp]; exact (PMF.map_id _).symm) (anywhere G k) p (outset, fun _ => none)
  have e' := val_proj (h := ghost C G k fun _ b => b) (h' := tagged C G k) strip (fun x s => by
    rw [tagged, ghost, ghost, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => congrArg (fun w => (r.1, r.2, w)) (funext fun z => ?_))
    rcases x with _ | _ | _ | ⟨τ, msg, W⟩ | _ | _ <;> try rfl
    cases c : s.1.1.stage τ <;> simp only [stamped, strip, c]
    unfold stamp; split_ifs <;> rfl) (unwritten G k) p (outset, fun _ => none)
  refine e.trans_le (le_of_le_of_eq ?_ (congrArg _ e'.symm))
  refine (avg_le_avg fun r _ => last_split G k r.1 r.2).trans ?_
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, avg_add, avg_tsum]
  refine add_le_add ((ENNReal.tsum_le_tsum fun τ => hit_le C G k τ fine.1.1 p _ rfl fun _ e => by cases e).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right ((avg_tsum ..).symm.trans_le (avg_le_avg fun r _ => hits_le G k _ _)) _

/-! ## Late draws, and the box that writes nothing -/
theorem noted_level {t x} (nofix : ∀ y b, x = .use (.fix y) → ¬ Ready C y t b) (D s u) :
    noted C g k x (sooner D ((t, s), u)) = noted C g (level k) x (sooner D ((t, s), u)) :=
  congrArg (fun p => (fixed (merged g) p).map _) (serve_same C (marked C k) (marked C (level k)).fixes
    (fun y b e => fill_refused C D (u := .fix y) (fun b => nofix y b e) b) ..)
theorem boxing_level : ({ boxing C k with fixes := (boxing C (level k)).fixes } : Code _ _ _ _ _ _ _) = boxing C (level k) := by
  dsimp only [boxing, spare, sparing, soon]
  rfl
theorem late_level {t x} (nofix : ∀ y b, x = .use (.fix y) → ¬ Ready C y t b) (new s u) :
    late C g new k x ((t, s), u) = late C g new (level k) x ((t, s), u) :=
  congrArg (fun p => (down C g new u p).map _) ((serve_same C (boxing C k) (boxing C (level k)).fixes nofix ..).trans
    (congrArg (·.serve C k.1.pk x (t, s)) (boxing_level C)))
theorem defer (fine : Fine (level k)) (q : Caller) :
    val (ghost C (merged g) k fun _ b => b) (unwritten (merged g) k) q (outset, fun _ => false) ≤
      val (late C g true k) (ends g (level k)) q onset := by
  obtain ⟨p, again⟩ := exists_draws Name (secret (merged g))
  refine le_trans (le_of_eq ?_) (val_le_kernel (h := noted C g k) (fin := unwritten (merged g) k) p sooner (Tidy C)
    (fun o s _ => ?_) (late_tidy C g true k spread fine.2.1) (fun x s F h => ?_) q onset (tidy_onset C))
  · exact (avg_const p _).symm
  · rw [ends, if_pos fine]
    refine (avg_le_avg fun D _ => le_of_eq ?_).trans (avg_const p _).le
    exact congrArg (event _ k _ · o) (funext fun z => propext (Option.isSome_eq_false_iff.trans Option.isNone_iff_eq_none))
  · obtain ⟨⟨t, s⟩, n, T⟩ := s
    by_cases f : ∃ y b, x = .use (.fix y) ∧ Ready C y t b
    · obtain ⟨y, b, rfl, e⟩ := f; exact (step_fix C g k again e h F).le
    have nofix y b a e := f ⟨y, b, a, e⟩
    simp only [noted_level C g (k := k) nofix, late_level C g (k := k) nofix]
    rcases calm_or t x with c | ⟨τ, msg, W, d, rfl, e, w⟩
    · simp only [step_eq C g _ _ fine c nofix, Proof.Hops.Core.avg_map]
      exact (avg_swap ..).le
    · exact (step_opens C g _ again spread fine e w msg W h F).le
theorem late_le (k : Plain) (p : Caller) : val (late C g false k) (ends g (level k)) p onset ≤
    val (flagged C (merged g) k) (fun o s => forged (merged g) k o + indB s.2) p (outset, false) := by
  by_cases fine : Fine (level k)
  swap; · exact ((avg_le_avg fun _ _ => (if_neg fine).le).trans (avg_const ..).le).trans zero_le
  refine val_le_rel (fun s u => s.1 = u.1 ∧ (s.2.2 = fun _ => none) ∧ Tidy C s ∧ Sane (merged g) k u) ?_ ?_ p _ _
    ⟨rfl, rfl, tidy_onset C, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
  · rintro o ⟨s, n, _⟩ ⟨_, b⟩ ⟨rfl, rfl, -, h⟩
    rw [ends, if_pos fine, event, vis_none]
    split_ifs with w
    swap; · exact zero_le
    obtain ⟨f, rfl, a, -, c⟩ := w
    by_cases e : b = true
    · exact le_add_left (if_pos e).ge
    · exact le_add_right (if_pos ⟨f, rfl, valid_true _ k h e a c⟩).ge
  · rintro x ⟨s, n, _⟩ ⟨_, b⟩ F F' ⟨rfl, rfl, h, h'⟩ i
    have keep := late_tidy C g false k spread fine.2.1 x _ h
    obtain ⟨n', e⟩ := late_plain C k g spread fine.2.1 x s n h.1
    rw [e, flagged_fst C _ k x (s, b), PMF.map_comp] at keep ⊢
    rw [Proof.Hops.Core.avg_map]
    exact avg_le_avg fun r hr => i r.1 _ r.2
      ⟨rfl, rfl, keep _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩), flagged_sane C _ k x _ h' r hr⟩
end Graupel.Flat.Signer.End.Moved
