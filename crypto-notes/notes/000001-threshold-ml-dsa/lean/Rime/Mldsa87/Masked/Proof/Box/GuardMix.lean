import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Proof.Tools.BoxSpec
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Constants Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Mix
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {I Q α β γ σ τ κ Z : Type} {R : Q → Type} {V : Z → Type}

theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : Common.avg (p.bind f) φ = Common.avg p fun b => Common.avg (f b) φ := avg_bind p f φ
theorem avg_map' (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : Common.avg (p.map f) φ = Common.avg p fun b => φ (f b) := avg_map p f φ
theorem avg_mono (p : PMF β) {f f' : β → ℝ≥0∞} (h : ∀ b, f b ≤ f' b) : Common.avg p f ≤ Common.avg p f' := avg_le_avg fun b _ => h b
theorem avg_comm (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    (Common.avg p fun a => Common.avg p' (F a)) = Common.avg p' fun b => Common.avg p (F · b) := by
  unfold Common.avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..
theorem avg_mul (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : Common.avg p (fun b => c * f b) = c * Common.avg p f := by
  unfold Common.avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => mul_left_comm ..
theorem avg_add (p : PMF β) (f f' : β → ℝ≥0∞) : Common.avg p (fun b => f b + f' b) = Common.avg p f + Common.avg p f' := by
  unfold Common.avg; rw [← ENNReal.tsum_add]; exact tsum_congr fun b => mul_add ..
theorem avg_zero {p : PMF β} {f : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ 0) (c : ℝ≥0∞) : Common.avg p f ≤ c :=
  (avg_le_avg h).trans ((avg_const p 0).le.trans zero_le)
theorem avg_event (p : PMF β) (E : β → Prop) : Common.avg p (fun b => if E b then 1 else 0) = chance p E := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun b => by by_cases h : E b <;> simp [h]
theorem fixed_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_draw (g : (z : Z) → V z) (p : PMF β) (f : β → Prog Z V α) :
    fixed g (sample p >>= f) = p.bind fun b => fixed g (f b) := rfl

def mix (c : ℝ≥0∞) (p : PMF τ) (F : τ → ℝ≥0∞) : ℝ≥0∞ := c * Common.avg p F
theorem mix_pure (t : τ) (F : τ → ℝ≥0∞) : mix 1 (.pure t) F = F t := by rw [mix, one_mul, avg_pure]
theorem val_le_mix {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin' : α → τ → ℝ≥0∞} (Rel : σ → ℝ≥0∞ → PMF τ → Prop) (last : ∀ a s c p, Rel s c p → fin a s ≤ mix c p (fin' a))
    (step : ∀ x s c p (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s c p →
      (∀ r s' c' p', Rel s' c' p' → F (r, s') ≤ mix c' p' fun t => F' (r, t)) → Common.avg (h x s) F ≤ mix c p fun t => Common.avg (h' x t) F')
    (A : Prog Q R α) : ∀ s c p, Rel s c p → val h fin A s ≤ mix c p (val h' fin' A) := by
  induction A with
  | ret a => intro s c p e; simpa only [funext (val_ret h' fin' a), val_ret] using last a s c p e
  | draw q k ih =>
    intro s c p e
    rw [val_draw, funext (val_draw h' fin' q k), mix, avg_comm, ← avg_mul]
    exact avg_mono q fun b => ih b s c p e
  | ask x k ih =>
    intro s c p e
    rw [val_ask, funext (val_ask h' fin' x k)]
    exact step x s c p _ _ e fun r s' c' p' e' => ih r s' c' p' e'

def laid (g : Constants.Table) (G : Bytes → Out) (y : Bytes) : Out := if y.length = 64 then g (fun i => y.getD i 0) else G y
theorem fixed_base (g : Constants.Table) (G : Bytes → Out) (y : Bytes) : fixed G (base (some g) y) = .pure (laid g G y) := by
  by_cases h : y.length = 64 <;> simp only [base, laid, h, if_true, if_false] <;> rfl
theorem over_take (g : Constants.Table) (G : Bytes → Out) (o : Out) : laid g G (take 64 o) = g (B.take 64 o) := by
  simp only [laid, length_take64, if_true, getD_take64]
theorem over_points (g : Constants.Table) (G : Bytes → Out) (mu : Dig) (C : Cells) (j : Fin 8) :
    laid g G (points mu C j) = G (points mu C j) := if_neg (by rw [length_points]; decide)
theorem fixed_over (g : Constants.Table) (G : Bytes → Out) (p : P α) : fixed G (p.via (base (some g))) = fixed (laid g G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact (fixed_bind G (base (some g) y) _).trans (by rw [fixed_base, PMF.pure_bind]; exact ih _)
theorem lazy_over (g : Constants.Table) (p : P α) (T T' : Bytes → Option Out)
    (h : ∀ y, T y = if y.length = 64 then some (g fun i => y.getD i 0) else T' y) :
    lazy (fun _ => unif Out) p T = lazy (fun _ => unif Out) (p.via (base (some g))) T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T' h)
  | ask y k ih =>
    have e := h y
    by_cases l : y.length = 64
    · rw [if_pos l] at e
      rw [lazy_ask_some k e, ih _ T T' h]
      simp only [Prog.via, base, l, if_true]; rfl
    · rw [if_neg l] at e
      have b : (Prog.ask y k : P α).via (base (some g)) = .ask y fun r => (k r).via (base (some g)) := by
        simp only [Prog.via, base_long _ l]; rfl
      rw [b]
      cases c : T' y with
      | some v => rw [lazy_ask_some k (e.trans c), lazy_ask_some _ c]; exact ih v T T' h
      | none =>
        rw [lazy_ask_none k (e.trans c), lazy_ask_none _ c]
        refine congrArg _ (funext fun v => ih v _ _ fun z => ?_)
        unfold update
        by_cases zy : z = y
        · subst zy; simp only [dif_pos, l, if_false]
        · simp only [dif_neg zy, h z]
theorem whole (T : Tools) (p : P α) : lazy (fun _ => unif Out) p (fun _ => none) =
    lazy (fun _ => unif Out) (sample (unif Constants.Table) >>= fun g => p.via (base (some g))) fun _ => none := by
  have inj : Injective (B.bytes : B 64 → Bytes) := fun _ _ e => List.ofFn_injective e
  have u (F Y : Type) (i i' : Fintype (F → Y)) [Nonempty Y] : @unif (F → Y) i _ = @unif (F → Y) i' _ := by
    rw [Subsingleton.elim i i']
  have t := T.tables.2.2.2 Bytes (B 64) Out α B.bytes p inj
  have d {β : Type} (q : PMF β) (f : β → P α) : lazy (fun _ => unif Out) (sample q >>= f) (fun _ => none) =
    q.bind fun b => lazy (fun _ => unif Out) (f b) fun _ => none := rfl
  rw [t, d]
  refine congrArg₂ PMF.bind (u (B 64) Out _ _) (funext fun g => lazy_over g p _ _ fun y => ?_)
  by_cases l : y.length = 64
  · have e : B.bytes (fun i : Fin 64 => y.getD i 0) = y :=
      List.ext_getElem (by rw [length_bytes, l]) fun i h h' => by
        simp only [B.bytes, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h'
    have x : ∃ f : B 64, B.bytes f = y := ⟨_, e⟩
    rw [dif_pos x, if_pos l, inj (x.choose_spec.trans e.symm)]
  · rw [dif_neg fun ⟨f, e⟩ => l (by rw [← e, length_bytes]), if_neg l]
theorem whole_le (T : Tools) (p p' : P Bool) (c : ℝ≥0∞)
    (h : ∀ G, Common.avg (unif Constants.Table) (fun g => fixed (laid g G) p true) ≤ c * fixed G p' true) :
    lazy (fun _ => unif Out) p (fun _ => none) true ≤ c * lazy (fun _ => unif Out) p' (fun _ => none) true := by
  rw [whole T p]
  simpa [lazy_pure] using lazy_le (fun _ => unif Out) _ p' (pure false) c 0 fun G => by
    rw [fixed_draw, bind_true]
    simp only [fixed_over]
    exact (h G).trans (le_self_add.trans le_self_add)

variable (ν : (z : Z) → PMF (V z)) (μ : PMF κ) (i : κ → I) (s s' : κ → σ)
  (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α)
theorem fixed_play (g : (z : Z) → V z) : fixed g (play (sample μ >>= fun k => pure (i k, s k)) h l A) true =
    Common.avg μ fun k => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A (i k)) (s k) := by
  rw [play, fixed_bind, bind_true, fixed_draw, avg_bind']
  exact congrArg _ (funext fun k => (avg_pure ..).trans (fixed_run ..))
variable [∀ z, Countable (V z)]
theorem on_differ (E : κ → Prop) (d : ℝ) (same : ∀ k, ¬ E k → s k = s' k) (rare : chance μ E ≤ .ofReal d) (hd : 0 ≤ d) :
    (Game.on ν (sample μ >>= fun k => pure (i k, s k)) h l).chance A ≤
      (Game.on ν (sample μ >>= fun k => pure (i k, s' k)) h l).chance A + d := by
  rw [chance_on, chance_on]
  refine le_trans (fixes _ _ _ _ _ _ _ ν (sample μ >>= fun k => pure (i k, s k)) h l A |>.2.2 _
    (play (sample μ >>= fun k => pure (i k, s' k)) h l A) (pure false) 1 (.ofReal d) ENNReal.one_ne_top ENNReal.ofReal_ne_top
    fun g => ?_) (by simp [lazy_pure, hd])
  rw [fixed_play, fixed_play, one_mul]
  refine le_trans ?_ (add_le_add le_self_add rare)
  rw [← avg_event, ← avg_add]
  refine avg_mono μ fun k => ?_
  by_cases e : E k
  · rw [if_pos e]
    exact le_add_left (val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => (avg_const ..).le) _ _)
  · rw [same k e]; exact le_self_add
theorem on_lost (bad : σ → Prop) (same : ∀ k, s k = s' k ∨ bad (s k))
    (stay : ∀ g x t, bad t → ∀ r ∈ (fixed g (h x t)).support, bad r.2) (lost : ∀ g a t, bad t → fixed g (l a t) true = 0) :
    (Game.on ν (sample μ >>= fun k => pure (i k, s k)) h l).chance A ≤
      (Game.on ν (sample μ >>= fun k => pure (i k, s' k)) h l).chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_trans (lazy_le ν _ (play (sample μ >>= fun k => pure (i k, s' k)) h l A) (pure false) 1 0 fun g => ?_)
    (by simp only [lazy_pure, one_mul, add_zero, PMF.pure_apply, Bool.true_eq_false, if_false, le_refl])
  · rw [fixed_play, fixed_play, one_mul]
    refine le_trans (avg_mono μ fun k => ?_) (le_self_add.trans le_self_add)
    rcases same k with e | e
    · rw [e]
    · refine (val_le_falls (fun t => if bad t then 0 else 1) (fun a t => ?_) (fun x t => ?_) _ _).trans (by simp [e])
      · split_ifs with b
        · exact (lost g a t b).le
        · exact PMF.coe_le_one _ _
      · split_ifs with b
        · exact avg_zero (fun r hr => by simp [stay g x t b r hr]) _
        · exact (avg_mono _ fun r => by split_ifs <;> simp).trans (avg_const _ 1).le
end Rime.Mldsa87.MaskedForm.Core.Mix
