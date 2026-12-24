import HelpedWhiteout.Proof.Base
import Flurry.Gated.Proof.Lazy
/-! # Code that reads named cells, and values that one unread cell makes uniform -/
noncomputable section
namespace HelpedWhiteout.Sums
open Common Common.Hop Classical Finset Function Flurry.Gated
open scoped ENNReal
variable {Z α β : Type} {A : Z → Type} {P P' : Z → Prop} {ν : (z : Z) → PMF (A z)}

/-- The program draws nothing and calls only cells that meet `P`. -/
def Only (P : Z → Prop) : Prog Z A α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask z k => P z ∧ ∀ v, Only P (k v)
/-- The function agrees with the table. -/
def Fits (T : Tab A) (g : (z : Z) → A z) : Prop := ∀ z v, T z = some v → g z = v
theorem Only.bind {p : Prog Z A α} {f : α → Prog Z A β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  show Only P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Only.each {n : ℕ} {f : Fin n → Prog Z A α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.row {n : ℕ} [Zero α] {J : Finset (Fin n)} {f : Fin n → Prog Z A α} (h : ∀ i ∈ J, Only P (f i)) : Only P (row J f) :=
  .each fun i => by split_ifs with c; exacts [h i c, trivial]
theorem Only.call {z : Z} (h : P z) : Only P (call z : Prog Z A _) := ⟨h, fun _ => trivial⟩
theorem Fits.of_upd {T : Tab A} {z v g} (h : Fits (upd T z v) g) (e : ∀ w, T z = some w → v = w) : Fits T g :=
  fun y w c => h y w (upd_grows e y w c)
theorem exists_fits [∀ z, Nonempty (A z)] (T : Tab A) : ∃ g, Fits T g :=
  ⟨fun z => (T z).getD (Classical.arbitrary _), fun z v e => by simp only [e, Option.getD_some]⟩
/-- The run changes the table at its own cells alone, and its result is its value on each function that fits the last table. -/
theorem Only.post {p : Prog Z A α} (h : Only P p) (T : Tab A) :
    Post ν p T fun a T₁ => (∀ z, ¬ P z → T₁ z = T z) ∧ ∀ g, Fits T₁ g → a = eval g p ∧ Fits T g := by
  induction p generalizing T with
  | ret a => exact .pure ⟨fun _ _ => rfl, fun g f => ⟨rfl, f⟩⟩
  | draw p k ih => exact h.elim
  | ask z k ih =>
    refine Post.bind (p := Common.call z) (f := k) (.call (P := fun v T₁ => T₁ = upd T z v ∧ ∀ w, T z = some w → v = w)
      fun v e => ⟨rfl, e⟩) fun v T₁ m => (ih v (h.2 v) T₁).mono fun a T₂ r => ⟨fun y c => ?_, fun g f => ?_⟩
    · rw [r.1 y c, m.1, upd_ne fun e : y = z => c (e ▸ h.1)]
    · obtain ⟨e, f'⟩ := r.2 g f
      rw [m.1] at f'
      exact ⟨by rw [eval_ask, f' z v (upd_self ..), e], f'.of_upd m.2⟩
theorem W_congr {p : Prog Z A α} {T : Tab A} {F F' : α → Tab A → ℝ≥0∞} (h : Post ν p T fun a T => F a T = F' a T) :
    W ν p T F = W ν p T F' := le_antisymm (W_mono (h.mono fun _ _ e => e.le)) (W_mono (h.mono fun _ _ e => e.ge))
variable {V : Type} [Fintype V] [Nonempty V]
/-- If the value of `p` is a bijection of an unread cell `c`, given a value that does not read `c`, then it is uniform. -/
theorem fresh {p q : Prog Z (fun _ => V) V} (hp : Only P p) (hq : Only P' q) {c : Z} (hc : ¬ P' c) {T : Tab fun _ : Z => V}
    (hT : T c = none) (e : V → V ≃ V) (he : ∀ g, eval g p = e (eval g q) (g c)) (F : V → ℝ≥0∞) :
    W (fun _ => unif V) p T (fun a _ => F a) = mean (unif V) F := by
  have even : Even (fun _ : Z => unif V) fun T => W (fun _ => unif V) p T fun a _ => F a := Even.W (fun _ => .const _) p
  refine (even.idle q T).symm.trans ((W_congr ((hq.post T).mono fun u T₁ r => ?_)).trans (W_const _))
  refine (even T₁ c ((r.1 c hc).trans hT)).trans (Eq.trans ?_ (mean_unif_equiv (e u) F))
  refine congrArg _ (funext fun v => (W_congr ((hp.post _).mono fun a T₂ r' => ?_)).trans (W_const _))
  obtain ⟨g, f⟩ := exists_fits T₂
  obtain ⟨x, f'⟩ := r'.2 g f
  rw [x, he, f' c v (upd_self ..), ← (r.2 g (f'.of_upd fun w y => by rw [(r.1 c hc).trans hT] at y; cases y)).1]
end HelpedWhiteout.Sums
