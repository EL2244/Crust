import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.ReprogramWhole
import Rime.Proof.KeyGeneration.TossGen
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {Z Z' Z₀ Q O D A Y α β γ δ σ τ : Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type} {R : Q → Type} {VO : O → Type}
theorem fixed_via (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
theorem pr_draw (ν : (z : Z) → PMF (V z)) (q : PMF β) (k : β → Prog Z V Bool) : pr ν (.draw q k) = avg q fun b => pr ν (k b) :=
  bind_true ..
theorem pr_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    pr ν p ≤ pr ν p' := by
  simpa [lazy_pure, pr] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
theorem avg_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    avg (unif (A × B)) F = avg (unif A) fun a => avg (unif B) fun b => F (a, b) := by
  rw [← PMF.bind_pure (unif (A × B)), Reprogram.unif_prod, avg_bind]
  simp only [avg_bind, avg_pure]; rfl

def pin (f : (z : Z₀) → V₀ z) : (z : Z₀ ⊕ Z) → Prog Z V (Two V₀ V z) | .inl z => pure (f z) | .inr z => call z
theorem fixed_keeps (ν : (z : Z) → PMF (V z)) (f : (z : Z₀) → V₀ z) (p : Prog (Z₀ ⊕ Z) (Two V₀ V) β) (T : Tab V) :
    fixed f (p.serve (keeps ν) T) = lazyT ν (p.via (pin f)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | z
    · exact ih (f z) T
    · show fixed f ((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2) = lazyT ν (.ask z fun r => (k r).via (pin f)) T
      cases h : T z with
      | some v => rw [lazyT_ask_some _ h]; simp only [keeps, h]; exact ih v T
      | none =>
        rw [lazyT_ask_none _ h]; simp only [keeps, h]
        exact congrArg (PMF.bind (ν z)) (funext fun v => ih v _)
theorem pr_aside (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) (p : Prog (Z₀ ⊕ Z) (Two V₀ V) Bool) :
    pr (laws ν₀ ν) p = pr ν₀ (aside ν p) := by
  refine Eq.trans ?_ (congrArg (fun q : PMF Bool => q true) (moved _ _ _ _ _ ν₀ ν p (fun _ => none) fun _ => none)).symm
  unfold pr; congr 2 <;> funext z <;> cases z <;> rfl
theorem pr_pin [∀ z, Countable (V₀ z)] (ν₀ : (z : Z₀) → PMF (V₀ z)) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    {p : Prog (Z₀ ⊕ Z) (Two V₀ V) Bool} {p' : Prog (Z₀ ⊕ Z') (Two V₀ V') Bool}
    (h : ∀ f, pr ν (p.via (pin f)) ≤ pr ν' (p'.via (pin f))) : pr (laws ν₀ ν) p ≤ pr (laws ν₀ ν') p' := by
  rw [pr_aside, pr_aside]
  refine pr_le ν₀ fun f => ?_
  simpa only [aside, fixed_map, fixed_keeps, ← lazy_eq_map, pr] using h f

theorem steady_via {A' : Type} {r : (z : O ⊕ D × A) → Prog (O ⊕ D × A') (Tagged VO D A' Y) (Tagged VO D A Y z)}
    (h : ∀ z d, At d z → Uses (At d) (r z)) (p : Prog (O ⊕ D × A) (Tagged VO D A Y) α) :
    ∀ o o', Steady p o → (∀ e ∈ o', o = some e) → Steady (p.via r) o' := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun o o' s m b => ih b o o' (s b) m
  | ask z k ih =>
    intro o o' s m
    rcases z with z | z
    · exact steady_bind (d := o) (h (.inl z) o trivial) (leaves_true _) (fun v o'' _ m' => ih v o o'' (s v) m') o' m
    · exact steady_bind (d := some z.1) (h (.inr z) _ rfl) (leaves_true _) (fun v o'' _ m' => ih v _ o'' (s.2 v) m') o'
        fun e he => by rw [← s.1 e (m e he)]
def sown (spot : D → A) (v : Y) : (z : O ⊕ D × A) → Prog (O ⊕ A) (Two VO fun _ => Y) (Tagged VO D A Y z)
  | .inl z => call (Sum.inl z) | .inr c => if c.2 = spot c.1 then pure v else call (Sum.inr c.2)
theorem pr_sown (tl : Tools) (ν : (z : O) → PMF (VO z)) (μ : PMF Y) (spot : D → A) {p : Prog (O ⊕ D × A) (Tagged VO D A Y) Bool}
    (h : Steady p none) : pr (laws ν fun _ => μ) (p.via erase) = avg μ fun v => pr (laws ν fun _ => μ) (p.via (sown spot v)) := by
  let single : (z : O ⊕ D × A) → (z' : O ⊕ D × Option A) × (Tagged VO D (Option A) Y z' → Tagged VO D A Y z) := fun
    | .inl z => ⟨.inl z, id⟩ | .inr c => ⟨.inr (c.1, if c.2 = spot c.1 then none else some c.2), id⟩
  let home : (z : O ⊕ A) → (z' : O ⊕ Option A) × (Two VO (fun _ => Y) z' → Two VO (fun _ => Y) z) := fun
    | .inl z => ⟨.inl z, id⟩ | .inr a => ⟨.inr (some a), id⟩
  have k := keeps_of tl (ν := laws ν fun _ => μ) (ν' := laws ν fun _ => μ) single ?_ (by rintro (a | a) <;> exact PMF.map_id _)
  swap
  · rintro (a | ⟨d, a⟩) (b | ⟨d', a'⟩) e <;> simp only [single, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
    · rw [e]
    · obtain ⟨rfl, e⟩ := e
      split at e <;> split at e <;> simp_all
  have k' := keeps_of tl (ν := laws ν fun _ => μ) (ν' := laws ν fun _ => μ) home
    (by rintro (a | a) (b | b) e <;> simp_all [home]) (by rintro (a | a) <;> exact PMF.map_id _)
  have s : Steady (p.via fun z => (single z).2 <$> call (single z).1) none :=
    steady_via (by rintro (z | z) d h <;> exact uses_map _ (uses_call h)) _ none none h (by simp)
  rw [pr_erase _ _ h, ← k, ← pr_erase _ _ s, pr_put _ (.inr none)]
  refine congrArg (avg μ) (funext fun v => ?_)
  rw [← k', via_via, via_via, via_via]
  congr 2; funext z
  rcases z with z | ⟨d, a⟩
  · simp [single, home, sown, erase, put]
  · have m (o : Option A) : put (V := Two VO fun _ : Option A => Y) (.inr none) v (.inr o) = o.elim (pure v) fun a => call (Sum.inr (some a)) := by
      cases o <;> simp [put]
    by_cases e : a = spot d <;> simp [single, home, sown, erase, m, e]

section
variable {X S Zb : Type} {RX : X → Type} {VS : S → Type} {Vb : Zb → Type}
def join (r : (x : X) → Prog Zb Vb (RX x)) : (c : X ⊕ S) → Prog (S ⊕ Zb) (Two VS Vb) (Two RX VS c)
  | .inl x => second (r x) | .inr z => call (Sum.inl z)
theorem serve_join (r : (x : X) → Prog Zb Vb (RX x)) (p : Prog (X ⊕ S) (Two RX VS) β) :
    p.serve (Hop.under VS fun x (u : Unit) => (·, u) <$> r x) () = (·, ()) <$> p.via (join r) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask c k ih =>
    rcases c with x | z
    · show second ((·, ()) <$> r x) >>= _ = _ <$> (second (r x) >>= _)
      simp only [second, Common.via_map, bind_map_left, _root_.map_bind, ih]
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem chance_join (L : Layer Unit R α Unit RX Bool) (ν : (z : Zb) → PMF (Vb z)) (r : (x : X) → Prog Zb Vb (RX x)) (s : L.σ)
    (hs : L.first () = pure ((), s)) (B : Unit → Prog Q R α) :
    (Hop.box ν () (fun x u => (·, u) <$> r x) fun _ => True).chance (L.run B) =
      (pr (laws L.ν ν) (((B ()).serve L.host s >>= fun y => L.last y.1 y.2).via (join r))).toReal := by
  rw [Hop.box, comp_on, chance_on, pr]
  congr 3
  have e (p : Prog Q R α) : ∀ s, p.serve (Law.nest L.host (Hop.under L.V fun x (u : Unit) => (·, u) <$> r x)) (s, ()) =
      (fun y => (y.1, y.2, ())) <$> (p.serve L.host s).via (join r) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      intro s
      show Law.nest _ _ x (s, ()) >>= _ = _ <$> (L.host x s >>= _).via _
      simp only [Law.nest, serve_join, Functor.map_map, bind_map_left, Common.via_bind, _root_.map_bind, ih]
  simp only [play, hs, second, Common.via_pure, LawfulMonad.pure_bind, Common.via_bind, serve_join, map_pure, e, bind_map_left,
    decide_true, Bool.and_true, bind_pure]
end

theorem val_le_lost {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (bad : σ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0) (Rel : σ → τ → Prop)
    (step : ∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F')
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih => intro s t r; rw [val_ask, val_ask]; exact step x s t _ _ r (fun r s' b => zero _ s' b) fun r s' t' e => ih r s' t' e

inductive Lock (u : Z → Prop) (P : α → β → Prop) : Prog Z V α → Prog Z V β → Prop
  | ret {a b} : P a b → Lock u P (.ret a) (.ret b)
  | draw {ι : Type} (q : PMF ι) {k k'} : (∀ i, Lock u P (k i) (k' i)) → Lock u P (.draw q k) (.draw q k')
  | ask (z) {k k'} : u z → (∀ v, Lock u P (k v) (k' v)) → Lock u P (.ask z k) (.ask z k')
variable {u : Z → Prop} {P : α → β → Prop} {p : Prog Z V α} {p' : Prog Z V β}
theorem Lock.uses (h : Lock u P p p') : Uses u p := by
  induction h with
  | ret => trivial
  | draw q _ ih => exact ih
  | ask z m _ ih => exact ⟨m, ih⟩
theorem Lock.leaves (h : Lock u P p p') {L : α → Prop} (e : ∀ a b, P a b → L a) : Leaves L p := by
  induction h with
  | ret r => exact e _ _ r
  | draw q _ ih => exact ih
  | ask z m _ ih => exact ih
theorem Lock.fixed (h : Lock u P p p') {g g' : (z : Z) → V z} (e : ∀ z, u z → g z = g' z) {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞}
    (le : ∀ a b, P a b → F a ≤ F' b) : avg (Common.fixed g p) F ≤ avg (Common.fixed g' p') F' := by
  induction h with
  | ret r => simpa [Common.fixed, avg_pure] using le _ _ r
  | draw q _ ih => simp only [Common.fixed, avg_bind]; exact avg_le_avg fun i _ => ih i
  | ask z m _ ih => simp only [Common.fixed, ← e z m]; exact ih _
theorem lock_bind {P' : γ → δ → Prop} {f : α → Prog Z V γ} {f' : α → Prog Z V δ} (h : Uses u p)
    (h' : ∀ a, Lock u P' (f a) (f' a)) : Lock u P' (p >>= f) (p >>= f') := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact .draw q fun i => ih i (h i)
  | ask z k ih => exact .ask z h.1 fun v => ih v (h.2 v)
end Rime.Estimates.Repair.Still.Keygen.Cd
