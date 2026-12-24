import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Proof.Lemmas.Part3TokBase
import Rime.Mldsa87.Proof.ToolSpec
import Rime.Proof.Box.OneJoinBase
open Common.Hop Rime.Lemmas.GadgetBinding
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Function Shared.Games Common
open Rime.Core.Join (val_ret val_draw val_ask val_le fixed_bind fixed_pure fixed_map fixed_sample lawWith_bind lawWith_pure)
open scoped ENNReal
variable {I Q α β γ σ τ Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)}
  {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
  {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
theorem of_fixed [∀ z, Countable (V z)] (A : I → Prog Q R α)
    (le : ∀ g, mean (fixed g f) (fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ≤
      mean (fixed g f') fun y => val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) (A y.1) y.2) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, Core.Join.fixed_bind, Core.Join.fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (le g).trans le_self_add
  simpa [lazy_pure] using this
theorem mix_le [∀ z, Countable (V z)] (κ : τ → PMF σ)
    (first : ∀ g F, mean (fixed g f) F ≤ mean (fixed g f') fun y => mean (κ y.2) fun s => F (y.1, s))
    (step : ∀ g x t F, mean (κ t) (fun s => mean (fixed g (h x s)) F) ≤
      mean (fixed g (h' x t)) fun r => mean (κ r.2) fun s => F (r.1, s))
    (last : ∀ g a t, mean (κ t) (fun s => fixed g (l a s) true) ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := of_fixed A fun g => by
  have key (p : Prog Q R α) : ∀ t, mean (κ t) (val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p) ≤
      val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p t := by
    induction p with
    | ret a => intro t; rw [Core.Join.val_ret]; exact (mean_congr _ fun s _ => Core.Join.val_ret ..).trans_le (last g a t)
    | draw q k ih =>
      intro t; rw [Core.Join.val_draw]
      exact (mean_congr _ fun s _ => Core.Join.val_draw ..).trans_le ((mean_comm ..).trans_le (mean_mono _ fun b _ => ih b t))
    | ask x k ih =>
      intro t; rw [Core.Join.val_ask]
      exact (mean_congr _ fun s _ => Core.Join.val_ask ..).trans_le ((step g x t _).trans (mean_mono _ fun r _ => ih r.1 r.2))
  exact (first g _).trans (mean_mono _ fun y _ => key (A y.1) y.2)
theorem dead_le [∀ z, Countable (V z)] (Rel : ((z : Z) → V z) → σ → τ → Prop) (dead : σ → Prop)
    (lost : ∀ g a s, dead s → fixed g (l a s) true = 0) (stays : ∀ g x s, dead s → ∀ r ∈ (fixed g (h x s)).support, dead r.2)
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true)
    (step : ∀ g x s t F F', Rel g s t → (∀ r s', dead s' → F (r, s') = 0) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      mean (fixed g (h x s)) F ≤ mean (fixed g (h' x t)) F')
    (first : ∀ g (F : I × σ → ℝ≥0∞) (F' : I × τ → ℝ≥0∞), (∀ i s, dead s → F (i, s) = 0) →
      (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → mean (fixed g f) F ≤ mean (fixed g f') F') (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := of_fixed A fun g =>
  have v := val_le (Rel g) dead (lost g) (stays g) (last g) (step g)
  first g _ (fun y => val _ _ (A y.1) y.2) (fun i s d => (v (A i)).1 s d) fun i s t e => (v (A i)).2 s t e
theorem fixed_via {g : (z : Z') → V' z} {g' : (z : Z) → V z} {r : (z : Z) → Prog Z' V' (V z)}
    (e : ∀ z, fixed g (r z) = pure (g' z)) (p : Prog Z V α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (Core.Join.fixed_bind g (r z) _).trans (by rw [e]; exact (PMF.pure_bind _ _).trans (ih _))
theorem via_sample {r : (z : Z) → Prog Z' V' (V z)} (q : PMF α) : (sample q : Prog Z V α).via r = sample q := rfl
theorem fixed_each (g : (z : Z) → V z) {n : ℕ} {p : Fin n → Prog Z V α} {v : Fin n → α} (e : ∀ i, fixed g (p i) = pure (v i)) :
    fixed g (each n p) = pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, Core.Join.fixed_bind, e 0, ih (v := fun i => v i.succ) fun i => e i.succ, pure_bind, Core.Join.fixed_pure]
    exact (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure (Fin.cons_self_tail v)))
theorem lawWith_each (H : (x : Q) → σ → PMF (R x × σ)) (t : σ) {n : ℕ} {p : Fin n → Prog Q R α} {v : Fin n → α}
    (e : ∀ i, lawWith H (p i) t = pure (v i, t)) : lawWith H (each n p) t = pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, Core.Join.lawWith_bind, e 0]
    refine (PMF.pure_bind ..).trans ?_
    simp only [ih (v := fun i => v i.succ) fun i => e i.succ]
    exact (PMF.pure_bind ..).trans (congrArg (fun x => PMF.pure (x, t)) (Fin.cons_self_tail v))
theorem lawWith_ask (H : (x : Q) → σ → PMF (R x × σ)) (x : Q) (t : σ) : lawWith H (call x : Prog Q R (R x)) t = H x t :=
  PMF.bind_pure _
theorem mean_update {κ : Type} [Fintype κ] [DecidableEq κ] (μ : κ → PMF α) (k : κ) (p : PMF α) (F : (κ → α) → ℝ≥0∞) :
    mean (piPMF (update μ k p)) F = mean p fun a => mean (piPMF μ) fun v => F (update v k a) :=
  Lemmas.Tokens.Ex_pi_update μ k p F

variable {own : Z → Prop} {P : α → Set Z → Prop} {P' : β → Set Z → Prop} {S : Set Z}
theorem turns_then {p p' : Prog Z V α} {k k' : α → Prog Z V β} (t : Kit.Turns ν own P S p p')
    (e : ∀ a S, P a S → Kit.Turns ν own P' S (k a) (k' a)) : Kit.Turns ν own P' S (p >>= k) (p' >>= k') := by
  induction t with
  | ret h => exact e _ _ h
  | draw _ ih => exact .draw ih
  | ask h _ ih => exact .ask h ih
  | cell h h' _ ih => exact .cell h h' ih
def Clear (own : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Clear own (k b) | .ask z k => ¬ own z ∧ ∀ v, Clear own (k v)
theorem Clear.turns {p : Prog Z V α} (c : Clear own p) : Kit.Turns ν own (fun _ S' => S' = S) S p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw fun b => ih b (c b)
  | ask z k ih => exact .ask c.1 fun v => ih v (c.2 v)
theorem Clear.bind {p : Prog Z V α} {k : α → Prog Z V β} (c : Clear own p) (c' : ∀ a, Clear own (k a)) : Clear own (p >>= k) := by
  induction p with
  | ret a => exact c' a
  | draw q k ih => exact fun b => ih b (c b)
  | ask z k ih => exact ⟨c.1, fun v => ih v (c.2 v)⟩
theorem clear_via {r : (z : Z') → Prog Z V (V' z)} (c : ∀ z, Clear own (r z)) (p : Prog Z' V' α) : Clear own (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact (c z).bind ih
theorem Clear.step {p : Prog Z V α} {k k' : α → Prog Z V β} (c : Clear own p) (e : ∀ a, Kit.Turns ν own P' S (k a) (k' a)) :
    Kit.Turns ν own P' S (p >>= k) (p >>= k') := turns_then c.turns fun a _ h => by subst h; exact e a
end Rime.Mldsa87.Box.Join
