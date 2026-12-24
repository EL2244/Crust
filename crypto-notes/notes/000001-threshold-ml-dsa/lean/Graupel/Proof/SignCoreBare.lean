import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Graupel.Proof.Oracle.Lifted.Base
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Common
open Graupel.Proof.Games
open Common (Game Nothing)
open Common.Hop (val)
open scoped ENNReal
variable {I Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem lazy_empty (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Empty Nothing α) (T) : lazy ν p T = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask e => exact e.elim
theorem pure_true (b : Bool) : (PMF.pure b : PMF Bool) true = indB b := by cases b <;> simp [indB]
theorem chance_bare (ν) (f : Prog Empty Nothing (I × σ)) (h : (x : Q) → σ → Prog Empty Nothing (R x × σ)) (B) :
    (Game.on ν f h fun b _ => pure b).chance B = (avg (fixed (fun _ => ()) f) fun y =>
      val (fun x s => fixed (fun _ => ()) (h x s)) (fun b _ => indB b) (B y.1) y.2).toReal := by
  rw [chance_on, lazy_empty, play, fixed_bind, bind_true]
  refine congrArg _ (congrArg _ (funext fun y => (fixed_run _ h (fun b _ => pure b) _ _).trans ?_))
  exact congrArg (val _ · _ _) (funext fun b => funext fun _ => pure_true b)
def drawing (H : (x : Q) → τ → PMF (R x × τ)) : (y : Q ⊕ Z) → τ → Prog Z V (Two R V y × τ)
  | .inl x, t => sample (H x t)
  | .inr z, t => .ask z fun v => .ret (v, t)
variable (H : (x : Q) → τ → PMF (R x × τ))
theorem val_keeps (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Bool) (T t) :
    val H (fun r _ => indB r.1) (p.serve (keeps ν) T) t = lazy ν (Prod.fst <$> p.serve (drawing H) t) T true := by
  induction p generalizing T t with
  | ret a => exact (val_ret ..).trans (pure_true a).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b T t)).trans (bind_true ..).symm)
  | ask y k ih =>
    rcases y with x | z
    · exact (val_ask ..).trans ((congrArg (avg (H x t)) (funext fun r => ih r.1 T r.2)).trans (bind_true ..).symm)
    · show val H _ ((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2) t =
        lazy ν (.ask z fun v => Prod.fst <$> (k v).serve (drawing H) t) T true
      cases e : T z with
      | some v => rw [lazy_ask_some _ e]; simp only [keeps, e]; exact ih v T t
      | none =>
        rw [lazy_ask_none _ e, bind_true]; simp only [keeps, e]
        exact (val_draw ..).trans (congrArg _ (funext fun v => ih v _ t))
theorem val_map (f : α → β) (fin : β → τ → ℝ≥0∞) (p : Prog Q R α) (t) : val H fin (f <$> p) t = val H (fun a => fin (f a)) p t := by
  induction p generalizing t with
  | ret a => exact (val_ret ..).trans (val_ret H (fun a => fin (f a)) a t).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (val_draw ..).symm)
  | ask x k ih => exact (val_ask ..).trans ((congrArg (avg (H x t)) (funext fun r => ih r.1 r.2)).trans (val_ask ..).symm)
theorem val_aside (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Bool) (t) :
    val H (fun b _ => indB b) (aside ν p) t = lazy ν (Prod.fst <$> p.serve (drawing H) t) (fun _ => none) true :=
  (val_map ..).trans (val_keeps ..)
theorem fixed_nest (g : (z : Z) → V z) (D : (y : Q') → τ → Prog Z V (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (l : α → σ → Prog Q' R' Bool) (p : Prog Q R α) (s t) :
    fixed g (Prod.fst <$> (p.serve h s >>= fun r => l r.1 r.2).serve D t) true =
      val (fun x (u : σ × τ) => (fixed g ((h x u.1).serve D u.2)).map fun r => (r.1.1, r.1.2, r.2))
        (fun a u => fixed g (Prod.fst <$> (l a u.1).serve D u.2) true) p (s, t) := by
  induction p generalizing s t with
  | ret a => rw [val_ret]; rfl
  | draw q k ih => rw [val_draw]; exact (bind_true ..).trans (congrArg _ (funext fun b => ih b s t))
  | ask x k ih =>
    rw [val_ask, avg_map]
    refine (congrArg (fun y => fixed g (Prod.fst <$> Prog.serve D y t) true) (Law.bind_assoc (h x s) _ _)).trans ?_
    refine (congrArg (fun y => fixed g (Prod.fst <$> y) true) (Law.serve_bind (h := D) (h x s) _ t)).trans ?_
    refine (congrArg (fixed g · true) (_root_.map_bind (m := Prog Z V) ..)).trans ?_
    exact (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans
      (congrArg (avg (fixed g ((h x s).serve D t))) (funext fun r => ih r.1.1 r.1.2 r.2)))
theorem val_eq_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) → avg (h x s) F = avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s = val h' fin' p t := by
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t r)
  | ask x k ih => exact fun s t r => by rw [val_ask, val_ask]; exact step x s t _ _ r fun y s' t' => ih y s' t'
theorem lazy_mono [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add
theorem lazy_same [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true :=
  le_antisymm (lazy_mono ν fun g => (h g).le) (lazy_mono ν fun g => (h g).ge)
theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s) :
    val h fin p s ≤ 1 := (avg_le_avg fun _ _ => one _ _).trans (avg_const ..).le
end Graupel.Proof.Sign
