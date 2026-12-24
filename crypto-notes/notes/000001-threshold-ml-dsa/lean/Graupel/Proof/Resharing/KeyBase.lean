import Graupel.Proof.Top.OutHash
open Common.Hop Graupel.Proof Graupel.Proof.Text
/-! # Graupel across resharing: simulations between programs on tables that are drawn as they are read -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazyT laws lazy_ask_some lazy_ask_none)
open Common.Hop (play)
open Common (Layer Game Nothing)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then)
open scoped ENNReal
variable {I Q Z Z' K α β γ δ σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Tables -/
def set (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem set_self (T : Tab V) (z : Z) (v : V z) : set T z v z = some v := update_self ..
theorem set_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : set T z v y = T y := update_of_ne h ..
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
/-- The chance that p returns true, from the table T. -/
def wins (p : Prog Z V Bool) (T : Tab V) : ℝ≥0∞ := lazy ν p T true
variable {ν ν'}
theorem wins_sample (q : PMF α) (k : α → Prog Z V Bool) (T) : wins ν (sample q >>= k) T = avg q fun b => wins ν (k b) T :=
  bind_true ..
theorem wins_old {z : Z} {v : V z} {T : Tab V} (h : T z = some v) (k : V z → Prog Z V Bool) :
    wins ν (call z >>= k) T = wins ν (k v) T := congrArg (fun p : PMF Bool => p true) (lazy_ask_some k h)
theorem wins_fill {z : Z} {T : Tab V} (h : T z = none) (p : Prog Z V Bool) :
    wins ν p T = avg (ν z) fun v => wins ν p (set T z v) :=
  (congrArg (fun p : PMF Bool => p true) (fill p h).symm).trans (bind_true ..)
theorem wins_pure (b : Bool) (T : Tab V) : wins ν (pure b) T = indB b := by
  show PMF.pure b true = _
  cases b <;> simp [indB]
theorem wins_bind (p : Prog Z V α) (k : α → Prog Z V Bool) (T) :
    wins ν (p >>= k) T = avg (lazyT ν p T) fun r => wins ν (k r.1) r.2 :=
  (congrArg (fun p : PMF Bool => p true) (lazy_bind p k T)).trans (bind_true ..)
theorem ind_le {b b' : Bool} (h : b = true → b' = true) : indB b ≤ indB b' := by
  cases b; · exact zero_le
  rw [h rfl]

/-! ## Simulation -/
variable (ν ν') in
/-- The programs p and p', from the tables T and T', end in values and tables that meet P. -/
def Le (p : Prog Z V α) (T : Tab V) (p' : Prog Z' V' β) (T' : Tab V') (P : α → Tab V → β → Tab V' → Prop) : Prop :=
  ∀ (k : α → Prog Z V Bool) (k' : β → Prog Z' V' Bool), (∀ a U b U', P a U b U' → wins ν (k a) U ≤ wins ν' (k' b) U') →
    wins ν (p >>= k) T ≤ wins ν' (p' >>= k') T'
variable {p : Prog Z V α} {p' : Prog Z' V' β} {T : Tab V} {T' : Tab V'} {P : α → Tab V → β → Tab V' → Prop}
theorem Le.pure {a b} (h : P a T b T') : Le ν ν' (Pure.pure a) T (Pure.pure b) T' P := fun _ _ e => e _ _ _ _ h
theorem Le.bind {f : α → Prog Z V γ} {f' : β → Prog Z' V' δ} {P'} (h : Le ν ν' p T p' T' P)
    (h' : ∀ a U b U', P a U b U' → Le ν ν' (f a) U (f' b) U' P') : Le ν ν' (p >>= f) T (p' >>= f') T' P' := fun k k' e => by
  rw [then_assoc, then_assoc]; exact h _ _ fun a U b U' m => h' a U b U' m k k' e
theorem Le.map {f : α → γ} {f' : β → δ} {P'} (h : Le ν ν' p T p' T' fun a U b U' => P' (f a) U (f' b) U') :
    Le ν ν' (f <$> p) T (f' <$> p') T' P' := h.bind fun _ _ _ _ m => .pure m
theorem Le.mono {P'} (h : Le ν ν' p T p' T' P) (h' : ∀ a U b U', P a U b U' → P' a U b U') : Le ν ν' p T p' T' P' :=
  fun k k' e => h k k' fun a U b U' m => e a U b U' (h' a U b U' m)
theorem Le.mapL {f : α → γ} {P'} (h : Le ν ν' p T p' T' fun a U b U' => P' (f a) U b U') :
    Le ν ν' (f <$> p) T p' T' P' := fun k k' e => by rw [map_then]; exact h _ _ fun _ _ _ _ m => e _ _ _ _ m
theorem Le.mapR {f : β → γ} {P'} (h : Le ν ν' p T p' T' fun a U b U' => P' a U (f b) U') :
    Le ν ν' p T (f <$> p') T' P' := fun k k' e => by rw [map_then]; exact h _ _ fun _ _ _ _ m => e _ _ _ _ m
theorem Le.draw {q : PMF γ} {f : γ → Prog Z V α} {f' : γ → Prog Z' V' β} (h : ∀ v, Le ν ν' (f v) T (f' v) T' P) :
    Le ν ν' (sample q >>= f) T (sample q >>= f') T' P := fun k k' e => by
  rw [then_assoc, then_assoc, wins_sample, wins_sample]; exact avg_le_avg fun v _ => h v k k' e
theorem Le.fillL {z} (n : T z = none) (h : ∀ v, Le ν ν' p (set T z v) p' T' P) : Le ν ν' p T p' T' P := fun k k' e => by
  rw [wins_fill n]; exact (avg_le_avg fun v _ => h v k k' e).trans_eq (avg_const ..)
/-- One unread cell on each side, drawn together. -/
theorem Le.fill {z z'} (n : T z = none) (n' : T' z' = none) (g : V z → V' z') (law : (ν z).map g = ν' z')
    (h : ∀ v, Le ν ν' p (set T z v) p' (set T' z' (g v)) P) : Le ν ν' p T p' T' P := fun k k' e => by
  rw [wins_fill n, wins_fill n', ← law, avg_map]; exact avg_le_avg fun v _ => h v k k' e
/-- A draw on the left, and an unread cell on the right. -/
theorem Le.drawFill {q : PMF γ} {f : γ → Prog Z V α} {z'} (n' : T' z' = none) (g : γ → V' z') (law : q.map g = ν' z')
    (h : ∀ v, Le ν ν' (f v) T p' (set T' z' (g v)) P) : Le ν ν' (sample q >>= f) T p' T' P := fun k k' e => by
  rw [then_assoc, wins_sample, wins_fill n', ← law, avg_map]; exact avg_le_avg fun v _ => h v k k' e
theorem Le.askL {z v} {f : V z → Prog Z V α} (o : T z = some v) (h : Le ν ν' (f v) T p' T' P) :
    Le ν ν' (call z >>= f) T p' T' P := fun k k' e => by rw [then_assoc, wins_old o]; exact h k k' e
theorem Le.callL {z v} {b : β} {P : V z → Tab V → β → Tab V' → Prop} (o : T z = some v) (h : P v T b T') :
    Le ν ν' (call z) T (Pure.pure b) T' P := fun k _ e => (wins_old o k).trans_le (e _ _ _ _ h)
theorem Le.callR {z v} {a : α} {P : α → Tab V → V' z → Tab V' → Prop} (o : T' z = some v) (h : P a T v T') :
    Le ν ν' (Pure.pure a) T (call z) T' P := fun _ k' e => (e _ _ _ _ h).trans_eq (wins_old o k').symm
theorem Le.olds {z z' v v'} {P : V z → Tab V → V' z' → Tab V' → Prop} (o : T z = some v) (o' : T' z' = some v')
    (h : P v T v' T') : Le ν ν' (call z) T (call z') T' P :=
  fun k k' e => (wins_old o k).trans_le ((e _ _ _ _ h).trans_eq (wins_old o' k').symm)
theorem wins_dead {D : α → Prop} (h : Leaves D p) {k : α → Prog Z V Bool} (e : ∀ a U, D a → wins ν (k a) U = 0) :
    ∀ T, wins ν (p >>= k) T = 0 := fun T => by
  rw [wins_bind]
  exact le_antisymm ((avg_le_avg fun r m => (e _ _ (leaves_of_path h r m)).le).trans_eq (avg_const ..)) zero_le
/-- All results on the left meet P, whatever the right side gives. -/
theorem Le.all {D : α → Prop} (h : Leaves D p) (e : ∀ a U b U', D a → P a U b U') : Le ν ν' p T p' T' P := fun k k' u => by
  rw [wins_bind, wins_bind]
  refine (avg_le_avg fun r m => ?_).trans_eq (avg_const ..)
  exact (avg_const (lazyT ν' p' T') _).symm.trans_le (avg_le_avg fun r' _ => u _ _ _ _ (e _ _ _ _ (leaves_of_path h r m)))

/-! ## Runs -/
section
variable {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {fin : α → σ → Bool}
  {fin' : α → τ → Bool}
/-- The caller p under the host h from the state s, with a test at the end. -/
def ran (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Bool) (p : Prog Q R α) (s : σ) : Prog Z V Bool :=
  p.serve h s >>= fun r => pure (fin r.1 r.2)
theorem ran_ask (x : Q) (k : R x → Prog Q R α) (s : σ) : ran h fin (.ask x k) s = h x s >>= fun r => ran h fin (k r.1) r.2 :=
  then_assoc ..
theorem ran_draw (q : PMF β) (k : β → Prog Q R α) (s : σ) : ran h fin (.draw q k) s = sample q >>= fun b => ran h fin (k b) s := rfl
theorem ran_dead {D : σ → Prop} (step : ∀ x s, D s → Leaves (D ·.2) (h x s)) (last : ∀ a s, D s → fin a s = false)
    (p : Prog Q R α) : ∀ s T, D s → wins ν (ran h fin p s) T = 0 := by
  induction p with
  | ret a => exact fun s T d => (wins_pure (fin a s) T).trans (by rw [last a s d]; rfl)
  | draw q k ih =>
    intro s T d; rw [ran_draw, wins_sample]
    exact (congrArg _ (funext fun b => ih b s T d)).trans (avg_const ..)
  | ask x k ih => intro s T d; rw [ran_ask]; exact wins_dead (step x s d) (fun a U m => ih _ _ _ m) T
/-- A simulation by a relation on states and tables, where the left side is lost from the states that D marks. -/
theorem ran_le (Rel : σ → Tab V → τ → Tab V' → Prop) (D : σ → Prop) (dead : ∀ x s, D s → Leaves (D ·.2) (h x s))
    (lost : ∀ a s, D s → fin a s = false) (last : ∀ a s T t T', Rel s T t T' → fin a s = true → fin' a t = true)
    (step : ∀ x s T t T', Rel s T t T' →
      Le ν ν' (h x s) T (h' x t) T' fun a U b U' => a.1 = b.1 ∧ Rel a.2 U b.2 U' ∨ D a.2) (p : Prog Q R α) :
    ∀ s T t T', Rel s T t T' → wins ν (ran h fin p s) T ≤ wins ν' (ran h' fin' p t) T' := by
  induction p with
  | ret a => exact fun s T t T' r => (wins_pure (fin a s) T).trans_le ((ind_le (last a s T t T' r)).trans_eq (wins_pure _ T').symm)
  | draw q k ih =>
    intro s T t T' r; rw [ran_draw, ran_draw, wins_sample, wins_sample]; exact avg_le_avg fun b _ => ih b s T t T' r
  | ask x k ih =>
    intro s T t T' r; rw [ran_ask, ran_ask]
    refine step x s T t T' r _ _ fun a U b U' m => m.elim (fun m => ?_) fun d => (ran_dead dead lost _ _ _ d).trans_le zero_le
    rw [← m.1]; exact ih _ _ _ _ _ m.2
end

/-! ## Layers over boxes -/
/-- The route r below a layer with cells of its own. -/
def beneath (r : (x : Q) → Prog Z' V' (R x)) : (c : Q ⊕ Z) → Prog (Z' ⊕ Z) (Two V' V) (Two R V c)
  | .inl x => (r x).via fun z => call (Sum.inl z)
  | .inr z => call (Sum.inr z)
theorem via_aside (r : (x : Q) → Prog Z' V' (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    (aside ν p).via r = aside ν (p.via (beneath r)) := by
  rw [aside, aside, Hop.via_map, Hop.via_serve, Text.serve_via]
  congr 2; funext c T
  rcases c with x | z
  · show ((·, T) <$> call x).via r = _
    rw [Hop.via_map, beneath, Text.serve_via, serve_kept (r := call) fun _ => (Text.bind_done _), via_self]
    exact congrArg _ (bind_pure (r x))
  · refine Eq.trans ?_ (Text.bind_done _).symm
    simp only [keeps]; split <;> rfl
/-- A box that keeps no state answers each call by the route r. -/
theorem chance_route {g : (x : Q) → Unit → Prog Z' V' (R x × Unit)} {r : (x : Q) → Prog Z' V' (R x)}
    (e : ∀ x, g x () = (·, ()) <$> r x) (p : Prog (Q ⊕ Z) (Two R V) Bool) :
    (Game.on ν' (pure ((), ())) g fun b _ => pure b).chance (fun _ => aside ν p) =
      (wins (laws ν' ν) (p.via (beneath r)) fun _ => none).toReal := by
  rw [chance_on, play, pure_then, serve_kept e, map_then, bind_pure, via_aside, Out.lazy_side]; rfl
theorem chance_closed (p : Prog (Empty ⊕ Z) (Two Nothing V) Bool) :
    odds (aside ν p) = (wins ν (p.via (Out.settle fun _ => ())) fun _ => none).toReal := by
  rw [odds, Out.fixed_side]; rfl
/-- Cells may be read through a one-to-one map. -/
theorem wins_renamed (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    (p : Prog Z V Bool) : wins ν' (p.via fun z => m z <$> call (e z)) (fun _ => none) = wins ν p fun _ => none :=
  congrArg (fun q : PMF Bool => q true) (Moment.tables.1 _ _ _ _ _ ν ν' e m p inj law)
end Graupel.Reshare.Keys
