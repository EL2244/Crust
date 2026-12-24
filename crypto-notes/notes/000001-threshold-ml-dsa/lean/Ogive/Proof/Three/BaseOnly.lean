import Ogive.Proof.Plan.ThreeTidy
import Ogive.Proof.Shared.Eval
import Ogive.Proof.Shared.Countable
import Common.Tools.Prog
/-! # Programs whose calls lie in a set -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Common Common.Hop
variable {Z Z' α β σ ι : Type} {V : Z → Type} {V' : Z' → Type} {U U' : Z → Prop}

/-- Each call meets U, on any answers. -/
def Within (U : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw _ k => ∀ b, Within U (k b) | .ask z k => U z ∧ ∀ v, Within U (k v)
/-- Each call meets U, and the program draws nothing. -/
def Only (U : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask z k => U z ∧ ∀ v, Only U (k v)
theorem Only.within {p : Prog Z V α} (h : Only U p) : Within U p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Only.noDraw {p : Prog Z V α} (h : Only U p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h.2 v)
theorem only_of_noDraw {p : Prog Z V α} (h : NoDraw p) (all : ∀ z, U z) : Only U p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact ⟨all z, fun v => ih v (h v)⟩
theorem Only.mono {p : Prog Z V α} (h : Only U p) (s : ∀ z, U z → U' z) : Only U' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact ⟨s z h.1, fun v => ih v (h.2 v)⟩
theorem Within.mono {p : Prog Z V α} (h : Within U p) (s : ∀ z, U z → U' z) : Within U' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨s z h.1, fun v => ih v (h.2 v)⟩
theorem within_all (p : Prog Z V α) (all : ∀ z, U z) : Within U p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨all z, ih⟩
theorem only_pure (a : α) : Only U (pure a : Prog Z V α) := trivial
theorem only_call {z : Z} (h : U z) : Only U (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem only_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Only U p) (h' : ∀ a, Only U (f a)) : Only U (p >>= f) := by
  show Only U (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h.elim
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem only_map {p : Prog Z V α} (f : α → β) (h : Only U p) : Only U (f <$> p) := only_bind h fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only U (f i)) : Only U (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_ite {c : Prop} {_ : Decidable c} {p q : Prog Z V α} (h : c → Only U p) (h' : ¬ c → Only U q) : Only U (if c then p else q) := by
  split_ifs with e; exacts [h e, h' e]
theorem only_elim {o : Option β} {p : Prog Z V α} {q : β → Prog Z V α} (h : Only U p) (h' : ∀ b, o = some b → Only U (q b)) : Only U (o.elim p q) := by
  cases o; exacts [h, h' _ rfl]
theorem only_mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i ∈ l, Only U (f i)) : Only U (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact only_bind (h i (by simp)) fun _ => only_bind (ih fun j hj => h j (by simp [hj])) fun _ => trivial
theorem only_optionBind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : Only U p.run) (h' : ∀ a, Only U (f a).run) : Only U (p >>= f).run :=
  only_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem only_via {W : Z' → Prop} {r : (z : Z) → Prog Z' V' (V z)} {p : Prog Z V α} (h : Only U p) (hr : ∀ z, U z → Only W (r z)) : Only W (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact only_bind (p := r z) (hr z h.1) fun v => ih v (h.2 v)
theorem within_pure (a : α) : Within U (pure a : Prog Z V α) := trivial
theorem within_sample (p : PMF α) : Within U (sample p : Prog Z V α) := fun _ => trivial
theorem within_call {z : Z} (h : U z) : Within U (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem within_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Within U p) (h' : ∀ a, Within U (f a)) : Within U (p >>= f) := by
  show Within U (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem within_map {p : Prog Z V α} (f : α → β) (h : Within U p) : Within U (f <$> p) := within_bind h fun _ => trivial
theorem within_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Within U (f i)) : Within U (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact within_bind (h 0) fun _ => within_bind (ih fun i => h i.succ) fun _ => trivial
theorem within_ite {c : Prop} {_ : Decidable c} {p q : Prog Z V α} (h : c → Within U p) (h' : ¬ c → Within U q) : Within U (if c then p else q) := by
  split_ifs with e; exacts [h e, h' e]
theorem within_elim {o : Option β} {p : Prog Z V α} {q : β → Prog Z V α} (h : Within U p) (h' : ∀ b, o = some b → Within U (q b)) :
    Within U (o.elim p q) := by cases o; exacts [h, h' _ rfl]
theorem within_via {W : Z' → Prop} {r : (z : Z) → Prog Z' V' (V z)} {p : Prog Z V α} (h : Within U p) (hr : ∀ z, U z → Within W (r z)) :
    Within W (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact within_bind (p := r z) (hr z h.1) fun v => ih v (h.2 v)
theorem within_serve {W : Z' → Prop} {r : (z : Z) → σ → Prog Z' V' (V z × σ)} {p : Prog Z V α} (h : Within U p) (hr : ∀ z s, U z → Within W (r z s)) (s : σ) :
    Within W (p.serve r s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact within_bind (p := r z s) (hr z s h.1) fun v => ih v.1 (h.2 v.1) v.2

/-! ## Values -/
/-- Tables that agree on U give one law, and one value. -/
theorem Within.fixed_congr {p : Prog Z V α} (h : Within U p) {g g' : (z : Z) → V z} (e : ∀ z, U z → g z = g' z) : fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => show fixed g (k (g z)) = fixed g' (k (g' z)); rw [e z h.1]; exact ih _ (h.2 _)
theorem Only.eval_congr {p : Prog Z V α} (h : Only U p) {g g' : (z : Z) → V z} (e : ∀ z, U z → g z = g' z) : Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih => show Hop.eval g (k (g z)) = Hop.eval g' (k (g' z)); rw [e z h.1]; exact ih _ (h.2 _)
theorem Within.via_congr {p : Prog Z V α} (h : Within U p) {r r' : (z : Z) → Prog Z' V' (V z)} (e : ∀ z, U z → r z = r' z) : p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    show (r z).bind _ = (r' z).bind _
    rw [e z h.1]; exact congrArg _ (funext fun v => ih v (h.2 v))
theorem fixed_via (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show fixed g (r z >>= fun y => (k y).via r) = _
    rw [fixed_bind, fixed_eval g (hr z), PMF.pure_bind]; exact ih _
variable {ν : (z : Z) → PMF (V z)} {sp : Z → Prop} {g : (z : Z) → V z}
/-- Code that calls no special cell runs on the table g, and leaves the lazy table as it is. -/
theorem lazyT_off {p : Prog Z V α} (h : Within (¬ sp ·) p) (T : Tab V) : lazyT ν (p.via (fixOff sp g)) T = (fixed g p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw q k ih =>
    show q.bind (fun b => lazyT ν ((k b).via _) T) = (q.bind fun b => fixed g (k b)).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    show lazyT ν (fixOff sp g z >>= fun y => (k y).via _) T = _
    rw [fixOff, if_neg h.1]; exact ih _ (h.2 _)
theorem fixOff_on {z : Z} (h : sp z) : fixOff sp g z = call z := if_pos h
theorem fixOff_off {z : Z} (h : ¬ sp z) : fixOff sp g z = pure (g z) := if_neg h
theorem lazyT_call_none {z : Z} {T : Tab V} (h : T z = none) : lazyT ν (call z) T = (ν z).map fun y => (y, Function.update T z (some y)) := by
  rw [call, lazyT_ask_none _ h]; rfl
theorem lazyT_call_some {z : Z} {T : Tab V} {y : V z} (h : T z = some y) : lazyT ν (call z) T = .pure (y, T) := by
  rw [call, lazyT_ask_some _ h]; rfl
theorem lazyT_sample (p : PMF α) (T : Tab V) : lazyT ν (sample p) T = p.map (·, T) := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
end Ogive.Three.Proof
