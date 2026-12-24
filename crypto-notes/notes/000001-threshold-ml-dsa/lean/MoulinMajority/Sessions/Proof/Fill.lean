import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Circuit.Base1
import MoulinMajority.Proof.LinkGuessBase
open Common.Hop
noncomputable section
namespace MoulinMajority.Sessions
open Classical Function MoulinMajority.Linking.Guess
open Common
open scoped ENNReal
variable {I Q α β X Y F Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem avg_unif_set [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (get : X → Y) (set : X → Y → X)
    (h₁ : ∀ x y, get (set x y) = y) (h₂ : ∀ x y, set (set x y) (get x) = x) (Φ : X → ℝ≥0∞) :
    avg (unif X) Φ = avg (unif X) fun x => avg (unif Y) fun y => Φ (set x y) := by
  let e : X × Y ≃ X × Y := Function.Involutive.toPerm (fun p => (set p.1 p.2, get p.1)) fun p => by simp [h₁, h₂]
  have u (Ψ : X → Y → ℝ≥0∞) : avg (unif X) (fun x => avg (unif Y) (Ψ x)) =
      ∑' p : X × Y, (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card Y : ℝ≥0∞)⁻¹ * Ψ p.1 p.2) := by
    simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  rw [u, ← e.tsum_eq]
  refine ((congrArg _ (funext fun x => (avg_const ..).symm)).trans (u fun x _ => Φ x)).trans (tsum_congr fun p => ?_)
  show _ = _ * (_ * Φ (set (set p.1 p.2) (get p.1))); rw [h₂]
def puts (e : F → Z) (m : (f : F) → X → V (e f)) (T : Tab V) (x : X) : List F → Tab V
  | [] => T
  | f :: l => put (puts e m T x l) (e f) (m f x)
variable {e : F → Z} {m : (f : F) → X → V (e f)} {T : Tab V} {x : X} {l : List F}
theorem puts_off {z : Z} (h : ∀ f ∈ l, e f ≠ z) : puts e m T x l z = T z := by
  induction l with
  | nil => rfl
  | cons f l ih => exact (put_ne _ _ (h f (.head _)).symm).trans (ih fun f u => h f (.tail _ u))
theorem puts_at (inj : Injective e) {f : F} (h : f ∈ l) : puts e m T x l (e f) = some (m f x) := by
  induction l with
  | nil => cases h
  | cons f' l ih =>
    by_cases c : f = f'
    · subst c; exact put_self ..
    · exact (put_ne _ _ (inj.ne c)).trans (ih ((List.mem_cons.1 h).resolve_left c))
theorem puts_congr {x' : X} (h : ∀ f ∈ l, m f x = m f x') : puts e m T x l = puts e m T x' l := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [puts, puts, ih fun f u => h f (.tail _ u), h f (.head _)]
theorem fill_all [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (inj : Injective e) (get : F → X → Y) (set : F → X → Y → X)
    (c : (f : F) → Y → V (e f)) (hm : ∀ f x, m f x = c f (get f x)) (law : ∀ f, (unif Y).map (c f) = ν (e f))
    (h₁ : ∀ f x y, get f (set f x y) = y) (h₂ : ∀ f x y, set f (set f x y) (get f x) = x)
    (h₃ : ∀ f f' x y, f' ≠ f → get f' (set f x y) = get f' x) (p : Prog Z V Bool) (nd : l.Nodup) (hT : ∀ f ∈ l, T (e f) = none) :
    avg (unif X) (fun x => lazy ν p (puts e m T x l) true) = lazy ν p T true := by
  induction l with
  | nil => exact avg_const _ (lazy ν p T true)
  | cons f l ih =>
    have nf := (List.nodup_cons.1 nd).1
    rw [avg_unif_set (get f) (set f) (h₁ f) (h₂ f), ← ih (List.nodup_cons.1 nd).2 fun f u => hT f (.tail _ u)]
    refine congrArg _ (funext fun x => ?_)
    rw [← fill_true p (z := e f) (T := puts e m T x l) ((puts_off fun f' u c => nf (by rwa [← inj c])).trans (hT f (.head _))), ← law, avg_map]
    refine congrArg _ (funext fun y => ?_)
    rw [puts, hm, h₁, puts_congr (x' := x) fun f' u => by rw [hm, hm, h₃ f f' _ _ fun c => nf (c ▸ u)]]; rfl
theorem put_same {z : Z} {v} (h : T z = some v) : put T z v = T := by unfold put; rw [← h]; exact update_eq_self ..
theorem both_ask {T' : Tab V'} {z : Z} {z' : Z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : (T z).map c = T' z')
    {k : V z → Prog Z V Bool} {k' : V' z' → Prog Z' V' Bool} {d : ℝ≥0∞}
    (h : ∀ v, lazy ν (k v) (put T z v) true ≤ lazy ν' (k' (c v)) (put T' z' (c v)) true + d) :
    lazy ν (.ask z k) T true ≤ lazy ν' (.ask z' k') T' true + d := by
  rcases u : T z with _ | v
  · rw [u] at same
    rw [lazy_new k u, lazy_new k' same.symm, ← law, avg_map, ← avg_plus]; exact avg_le_avg fun v _ => h v
  · rw [u] at same
    have := h v
    rw [put_same u, put_same same.symm] at this
    rwa [lazy_ask_some k u, lazy_ask_some k' same.symm]
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem val_le_budget {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (o : Q → Bool) (Rel : ℕ → σ → τ → Prop) (last : ∀ n a s t, Rel n s t → fin a s ≤ fin' a t)
    (step : ∀ n x s t F F', Rel (n + (o x).toNat) s t → (∀ r s' t', Rel n s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) :
    ∀ n s t, Law.Calls o p n → Rel n s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro n s t _ e; rw [val_ret, val_ret]; exact last n a s t e
  | draw q k ih => intro n s t c e; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b n s t (c b hb) e
  | ask x k ih =>
    intro n s t c e; rw [val_ask, val_ask]
    exact step (n - (o x).toNat) x s t _ _ (by rwa [Nat.sub_add_cancel c.1]) fun r s' t' u => ih r _ s' t' (c.2 r) u
theorem on_le_budget [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (o : Q → Bool) (N : ℕ) (Rel : ((z : Z) → V z) → ℕ → σ → τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel g N s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g n x s t F F', Rel g (n + (o x).toNat) s t → (∀ r s' t', Rel g n s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g n a s t, Rel g n s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α)
    (hA : ∀ i, Law.Calls o (A i) N) : (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => val_le_budget o (Rel g) (last g) (step g) (A i) N s t (hA i) r).trans le_self_add
  simpa [lazy_pure] using this
variable (g : (z : Z) → V z)
theorem mean_bind (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind]; exact avg_bind ..
theorem mean_ret (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a)) F = F a := avg_pure ..
theorem mean_map (p : Prog Z V α) (f : α → β) (F : β → ℝ≥0∞) : avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) :=
  (mean_bind g p _ F).trans (congrArg _ (funext fun _ => mean_ret ..))
theorem mean_draw (q : PMF α) (k : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (.draw q k)) F = avg q fun a => avg (fixed g (k a)) F := avg_bind ..
theorem mean_sample (q : PMF α) (F : α → ℝ≥0∞) : avg (fixed g (sample q)) F = avg q F :=
  (mean_draw ..).trans (congrArg _ (funext fun _ => mean_ret ..))
theorem avg_swap (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) : avg p (fun a => avg q (F a)) = avg q fun b => avg p (F · b) := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (tsum_congr fun b => tsum_congr fun a => mul_left_comm ..)
theorem serve_plain (h : (x : Q) → Prog Z V (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> h x) s = (·, s) <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (_ <$> h x) >>= _ = _ <$> (h x >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
end MoulinMajority.Sessions
