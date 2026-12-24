import Flurry.Proof.ToPoolBridge
import Flurry.Proof.BaseStep
import Flurry.Proof.Base.BaseOra
import Common.Dist
import Common.Tools.Mean
import Common.Prog
import Common.HintMlwe.Proof.Sample
import Common.Oracle
/-! # The mean of a value after an act whose calls a game with a state answers -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z Z' σ σ' τ τ' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-- The mean of F on the result and the states after p. -/
def after (h : Kernel V τ) (p : Act σ V α) (F : Option α → σ × τ → ℝ≥0∞) (s : σ × τ) : ℝ≥0∞ :=
  mean (run h (p.run s.1) s.2) fun r => F r.1.1 (r.1.2, r.2)
section
variable (h : Kernel V τ) (F : Option α → σ × τ → ℝ≥0∞) (s : σ × τ)
@[simp] theorem after_pure (a : α) : after h (pure a) F s = F (some a) s := mean_pure _ _
@[simp] theorem after_need (o : Option α) : after h (need o) F s = F o s := mean_pure _ _
theorem after_test (p : Prop) (F : Option Unit → σ × τ → ℝ≥0∞) :
    after h (test p) F s = if p then F (some ()) s else F none s := by
  rw [test, after_need]; split_ifs <;> rfl
@[simp] theorem after_get (F : Option σ → σ × τ → ℝ≥0∞) : after h get F s = F (some s.1) s := mean_pure _ _
@[simp] theorem after_set (x : σ) (F : Option PUnit → σ × τ → ℝ≥0∞) : after h (set x) F s = F (some ⟨⟩) (x, s.2) :=
  mean_pure _ _
@[simp] theorem after_modify (e : σ → σ) (F : Option PUnit → σ × τ → ℝ≥0∞) :
    after h (modify e) F s = F (some ⟨⟩) (e s.1, s.2) := mean_pure _ _
@[simp] theorem after_bind (p : Act σ V β) (f : β → Act σ V α) :
    after h (p >>= f) F s = after h p (fun o s' => o.elim (F none s') fun b => after h (f b) F s') s := by
  rw [after, act_run_bind, run_bind, mean_bind, after]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨_ | b, s'⟩, t⟩
  · exact mean_pure _ _
  · rfl
@[simp] theorem after_map (e : β → α) (p : Act σ V β) : after h (e <$> p) F s = after h p (fun o => F (o.map e)) s := by
  rw [after, act_run_map, run_map, mean_map]; rfl
theorem after_up (u : Prog Z V α) : after h (up u) F s = mean (run h u s.2) fun r => F (some r.1) (s.1, r.2) := by
  rw [after, up_run, run_map, mean_map]
@[simp] theorem after_sample (l : PMF α) : after h (up (sample l)) F s = mean l fun a => F (some a) s := by
  rw [after_up, run_sample, mean_map]
theorem after_act (u : σ → Prog Z V (α × σ)) :
    after h (act u) F s = mean (run h (u s.1) s.2) fun r => F (some r.1.1) (r.1.2, r.2) := by
  rw [after, act_act_run, run_map, mean_map]
theorem after_ite (c : Prop) [Decidable c] (p p' : Act σ V α) :
    after h (if c then p else p') F s = if c then after h p F s else after h p' F s := by split_ifs <;> rfl
theorem after_known {u : Prog Z V α} {a : α} (e : ∀ t, run h u t = .pure (a, t)) : after h (up u) F s = F (some a) s := by
  rw [after_up, e, mean_pure]
end
/-- The act changes no state, and its value has the distribution l. -/
def Free (h : Kernel V τ) (p : Act σ V α) (l : PMF α) : Prop := ∀ F s, after h p F s = mean l fun a => F (some a) s
theorem Free.each {h : Kernel V τ} {n : ℕ} {f : Fin n → Act σ V α} {l : Fin n → PMF α} (e : ∀ i, Free h (f i) (l i)) :
    Free h (each n f) (each n l) := by
  induction n with
  | zero => exact fun F s => (after_pure ..).trans (mean_pure _ fun a => F (some a) s).symm
  | succ n ih =>
    intro F s
    rw [each_succ_run, after_bind, e 0, HintMlwe.mean_each_succ]
    refine congrArg _ (funext fun a => ?_)
    simp only [Option.elim, after_bind]
    rw [ih fun i => e i.succ]; simp
theorem after_each {h : Kernel V τ} {n : ℕ} {f : Fin n → Act σ V α} (v : Fin n → α) (s : σ × τ)
    (e : ∀ i F, after h (f i) F s = F (some (v i)) s) (F) : after h (each n f) F s = F (some v) s := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact after_pure ..
  | succ n ih =>
    rw [each_succ_run, after_bind, e 0]
    simp only [Option.elim, after_bind]
    rw [ih (fun i => v i.succ) fun i => e i.succ]; simp [Fin.cons_self_tail, show (fun i => v (Fin.succ i)) = Fin.tail v from rfl]

/-- From states that meet Pre, p is worth at most p', if that holds of equal results with states that meet Post. -/
def Le (h : Kernel V τ) (h' : Kernel V' τ') (Pre : σ × τ → σ' × τ' → Prop) (p : Act σ V α) (p' : Act σ' V' α)
    (Post : Option α → σ × τ → σ' × τ' → Prop) : Prop :=
  ∀ s t, Pre s t → ∀ F F', (∀ a s' t', Post a s' t' → F a s' ≤ F' a t') → after h p F s ≤ after h' p' F' t
variable {h : Kernel V τ} {h' : Kernel V' τ'} {Pre : σ × τ → σ' × τ' → Prop}
theorem Le.bind {Mid : Option β → σ × τ → σ' × τ' → Prop} {Post : Option α → σ × τ → σ' × τ' → Prop} {p : Act σ V β}
    {p' : Act σ' V' β} {f : β → Act σ V α} {f' : β → Act σ' V' α} (hp : Le h h' Pre p p' Mid)
    (hf : ∀ b, Le h h' (Mid (some b)) (f b) (f' b) Post) (hn : ∀ s t, Mid none s t → Post none s t) :
    Le h h' Pre (p >>= f) (p' >>= f') Post := fun s t r F F' hF => by
  rw [after_bind, after_bind]
  refine hp s t r _ _ ?_
  rintro (_ | b) s' t' m
  exacts [hF _ _ _ (hn _ _ m), hf b s' t' m F F' hF]
variable {Post : Option α → σ × τ → σ' × τ' → Prop}
theorem Le.pure (a : α) (e : ∀ s t, Pre s t → Post (some a) s t) : Le h h' Pre (pure a) (pure a) Post :=
  fun s t r F F' hF => by simpa using hF _ _ _ (e s t r)
theorem Le.need (o : Option β) {f : β → Act σ V α} {f' : β → Act σ' V' α} (hf : ∀ b, o = some b → Le h h' Pre (f b) (f' b) Post)
    (hn : ∀ s t, Pre s t → Post none s t) : Le h h' Pre (need o >>= f) (need o >>= f') Post := fun s t r F F' hF => by
  cases o with
  | none => simpa using hF _ _ _ (hn s t r)
  | some b => simpa using hf b rfl s t r F F' hF
theorem Le.test (c : Prop) {f : Unit → Act σ V α} {f' : Unit → Act σ' V' α} (hf : c → Le h h' Pre (f ()) (f' ()) Post)
    (hn : ∀ s t, Pre s t → Post none s t) : Le h h' Pre (test c >>= f) (test c >>= f') Post :=
  .need _ (fun _ e => hf (by by_contra n; simp [n] at e)) hn
theorem Le.map {p : Act σ V β} {p' : Act σ' V' β} (e : β → α) (hp : Le h h' Pre p p' fun _ => Pre) :
    Le h h' Pre (e <$> p) (e <$> p') fun _ => Pre := fun s t r F F' hF => by
  rw [after_map, after_map]; exact hp s t r _ _ fun a s' t' r' => hF _ _ _ r'
theorem Le.each {n : ℕ} {f : Fin n → Act σ V α} {f' : Fin n → Act σ' V' α} (e : ∀ i, Le h h' Pre (f i) (f' i) fun _ => Pre) :
    Le h h' Pre (each n f) (each n f') fun _ => Pre := by
  induction n with
  | zero => exact .pure _ fun _ _ r => r
  | succ n ih =>
    exact (e 0).bind (fun _ => (ih fun i => e i.succ).bind (fun _ => .pure _ fun _ _ r => r) fun _ _ r => r) fun _ _ r => r
theorem Le.ite (c : Prop) [Decidable c] {p q : Act σ V α} {p' q' : Act σ' V' α} (hp : Le h h' Pre p p' Post)
    (hq : Le h h' Pre q q' Post) : Le h h' Pre (if c then p else q) (if c then p' else q') Post := by
  split_ifs <;> assumption
/-- Fixed oracles as a game with no state. -/
def still (g : (z : Z) → V z) : Kernel V Unit := fun z _ => .pure (g z, ())
theorem run_still (g : (z : Z) → V z) (p : Prog Z V α) (t : Unit) : run (still g) p t = (Common.fixed g p).map (·, ()) := by
  induction p with
  | ret a => rw [fx_ret, PMF.pure_map]; rfl
  | draw q k ih => simp only [run_draw, fx_draw, PMF.map_bind, ih]
  | ask z k ih => rw [run_ask, still, PMF.pure_bind, ih, fx_ask]
end Flurry.ToPool
