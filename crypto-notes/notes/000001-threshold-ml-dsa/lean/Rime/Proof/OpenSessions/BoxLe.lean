import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Rime.Proof.OpenSessions.Base
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {I Q α β γ σ τ Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

def Le (p : PMF α) (q : PMF β) (P : α → β → Prop) (D : α → Prop) : Prop :=
  ∀ F F', (∀ a b, P a b → F a ≤ F' b) → (∀ a, D a → F a = 0) → avg p F ≤ avg q F'
variable {P : α → β → Prop} {D : α → Prop}
theorem Le.pure {a : α} {b : β} (h : D a ∨ P a b) : Le (.pure a) (.pure b) P D := fun F F' r d => by
  rw [avg_pure, avg_pure]; rcases h with h | h
  · rw [d a h]; exact zero_le
  · exact r a b h
theorem Le.dead {p : PMF α} (q : PMF β) (h : ∀ a ∈ p.support, D a) : Le p q P D := fun _ _ _ d =>
  ((avg_le_avg fun a ha => (d a (h a ha)).le).trans (avg_const ..).le).trans zero_le
theorem Le.bind {r : PMF γ} {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ c ∈ r.support, Le (f c) (f' c) P D) :
    Le (r.bind f) (r.bind f') P D := fun F F' a d => by
  rw [avg_bind, avg_bind]; exact avg_le_avg fun c hc => h c hc F F' a d
theorem Le.map {α' β' : Type} {p : PMF α'} {q : PMF β'} {f : α' → α} {f' : β' → β}
    (h : Le p q (fun a b => P (f a) (f' b)) fun a => D (f a)) : Le (p.map f) (q.map f') P D := fun F F' a d => by
  rw [avg_map, avg_map]; exact h _ _ (fun _ _ => a _ _) fun _ => d _
theorem Le.mono {p : PMF α} {q : PMF β} {P' : α → β → Prop} {D' : α → Prop} (h : Le p q P D)
    (i : ∀ a b, P a b → D' a ∨ P' a b) (j : ∀ a, D a → D' a) : Le p q P' D' := fun F F' a d =>
  h F F' (fun x y e => (i x y e).elim (fun e => (d x e).le.trans zero_le) (a x y)) fun x e => d x (j x e)

theorem val_le_doom {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (doom : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, doom s → ∀ r ∈ (h x s).support, doom r.2)
    (lost : ∀ a s, doom s → fin a s = 0) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t, ¬ doom s → Rel s t → Le (h x s) (h' x t) (fun a b => a.1 = b.1 ∧ Rel a.2 b.2) fun a => doom a.2)
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, doom s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e
    by_cases b : doom s
    · rw [zero _ s b]; exact zero_le
    rw [val_ask, val_ask]
    refine step x s t b e _ _ (fun a c r => ?_) fun a d => zero _ _ d
    obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := c; obtain ⟨rfl, r⟩ := r; exact ih _ _ _ r
theorem on_le_doom [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (doom : σ → Prop) (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g, Le (fixed g f) (fixed g f') (fun a b => a.1 = b.1 ∧ Rel g a.2 b.2) fun _ => False)
    (stay : ∀ g x s, doom s → ∀ r ∈ (fixed g (h x s)).support, doom r.2) (lost : ∀ g a s, doom s → fixed g (l a s) true = 0)
    (step : ∀ g x s t, ¬ doom s → Rel g s t →
      Le (fixed g (h x s)) (fixed g (h' x t)) (fun a b => a.1 = b.1 ∧ Rel g a.2 b.2) fun a => doom a.2)
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    refine (first g _ _ (fun a b r => ?_) fun _ => False.elim).trans le_self_add
    obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := b; obtain ⟨rfl, r⟩ := r
    exact val_le_doom doom (Rel g) (stay g) (lost g) (last g) (step g) _ _ _ r
  simpa [lazy_pure] using this
theorem fixed_route (g : (z : Z') → V' z) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V α) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem with_bind (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r : α × σ => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg _ (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem with_map (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
    lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) := with_bind h p _ s
theorem with_pure (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) : lawWith h (pure a : Prog Q R α) s = .pure (a, s) := rfl
theorem with_call (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) : lawWith h (call x) s = h x s := PMF.bind_pure _
theorem with_sample (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (s : σ) :
    lawWith h (sample p : Prog Q R α) s = p.map (·, s) := rfl

variable (g : (z : Z) → V z) (h : (x : Q) → τ → PMF (R x × τ))
def Same (p : Prog Z V α) (p' : Prog Q R α) : Prop := ∀ t, lawWith h p' t = (fixed g p).map (·, t)
variable {g h}
theorem Same.pure (a : α) : Same g h (Pure.pure a) (Pure.pure a) := fun t => (PMF.pure_map (·, t) a).symm
theorem fixed_draw (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_ret (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem Same.sample (p : PMF α) : Same g h (Common.sample p) (Common.sample p) := fun _ => by rw [with_sample, fixed_draw]
theorem Same.bind {p : Prog Z V α} {p' : Prog Q R α} {f : α → Prog Z V β} {f' : α → Prog Q R β} (a : Same g h p p')
    (b : ∀ x, Same g h (f x) (f' x)) : Same g h (p >>= f) (p' >>= f') := fun t => by
  rw [with_bind, a, fixed_bind, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun x => b x t)
theorem Same.map {p : Prog Z V α} {p' : Prog Q R α} (f : α → β) (a : Same g h p p') : Same g h (f <$> p) (f <$> p') :=
  a.bind fun _ => Same.pure _
theorem Same.each {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Q R α} (a : ∀ i, Same g h (f i) (f' i)) :
    Same g h (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact Same.pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => Same.pure _
theorem Same.ite {c : Prop} [Decidable c] {p q : Prog Z V α} {p' q' : Prog Q R α} (a : Same g h p p') (b : Same g h q q') :
    Same g h (if c then p else q) (if c then p' else q') := by split <;> assumption
variable {ℓ : Line} {W : World ℓ.n}
def _root_.Rime.Sess.Kept.at (K : Kept ℓ W) (n : ℕ) : Kept ℓ W := { K with slots := n }
variable (g h) in
def Twin (p : M ℓ W V α) (p' : M ℓ W R α) : Prop :=
  ∀ K n t, lawWith h (p' (K.at n)) t = (fixed g (p K)).map fun r => ((r.1, r.2.at n), t)
theorem Twin.pure (a : α) : Twin g h (Pure.pure a : M ℓ W V α) (Pure.pure a) := fun K n t =>
  (PMF.pure_map (fun r : α × Kept ℓ W => ((r.1, r.2.at n), t)) (a, K)).symm
theorem Twin.bind {p : M ℓ W V α} {p' : M ℓ W R α} {f : α → M ℓ W V β} {f' : α → M ℓ W R β} (a : Twin g h p p')
    (b : ∀ x, Twin g h (f x) (f' x)) : Twin g h (p >>= f) (p' >>= f') := fun K n t => by
  rw [run_bind, run_bind, with_bind, a, fixed_bind, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun x => b x.1 x.2 n t)
theorem Twin.map {p : M ℓ W V α} {p' : M ℓ W R α} (f : α → β) (a : Twin g h p p') : Twin g h (f <$> p) (f <$> p') := fun K n t => by
  rw [run_map, run_map, with_map, a, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
theorem Twin.of {p : Prog Z V α} {p' : Prog Q R α} (a : Same g h p p') (f : Kept ℓ W → α → β × Kept ℓ W)
    (e : ∀ K n x, f (K.at n) x = ((f K x).1, (f K x).2.at n)) :
    Twin g h (fun K => f K <$> p) (fun K => f K <$> p') := fun K n t => by
  rw [with_map, a, fixed_map, PMF.map_comp, PMF.map_comp]; congr 1; funext x; simp only [comp, e]
theorem Twin.up {p : Prog Z V α} {p' : Prog Q R α} (a : Same g h p p') : Twin g h (Sess.up p : M ℓ W V α) (Sess.up p') :=
  Twin.of a (fun K x => (x, K)) fun _ _ _ => rfl
theorem Twin.each {n : ℕ} {f : Fin n → M ℓ W V α} {f' : Fin n → M ℓ W R α} (a : ∀ i, Twin g h (f i) (f' i)) :
    Twin g h (Common.each (M := M ℓ W V) n f) (Common.each (M := M ℓ W R) n f') := by
  induction n with
  | zero => exact Twin.pure _
  | succ n ih => rw [each_succ, each_succ]; exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => Twin.pure _
theorem Twin.mapM {ι : Type} {l : List ι} {f : ι → M ℓ W V α} {f' : ι → M ℓ W R α} (a : ∀ i, Twin g h (f i) (f' i)) :
    Twin g h (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact Twin.pure _
  | cons b l ih => rw [List.mapM_cons, List.mapM_cons]; exact (a b).bind fun _ => ih.bind fun _ => Twin.pure _
theorem Twin.ite {c : Prop} [Decidable c] {p q : M ℓ W V α} {p' q' : M ℓ W R α} (a : Twin g h p p') (b : Twin g h q q') :
    Twin g h (if c then p else q) (if c then p' else q') := by split <;> assumption
theorem Twin.then {α' β' : Type} {p : M ℓ W V α} {p' : M ℓ W R α} {f : α → M ℓ W V α'} {f' : α → M ℓ W R β'} (a : Twin g h p p')
    {P : α' × Kept ℓ W → (β' × Kept ℓ W) × τ → Prop} {D : α' × Kept ℓ W → Prop} {K n t}
    (b : ∀ r ∈ (fixed g (p K)).support, Le (fixed g (f r.1 r.2)) (lawWith h (f' r.1 (r.2.at n)) t) P D) :
    Le (fixed g ((p >>= f) K)) (lawWith h ((p' >>= f') (K.at n)) t) P D := by
  rw [run_bind, run_bind, with_bind, a, fixed_bind, PMF.bind_map]; exact Le.bind b
end Rime.Sess.Box
