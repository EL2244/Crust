import Ogive.Witness.Adaptive.Statement
import Ogive.Witness.Won
import Ogive.Proof.Adaptive.ThreeAll
import Ogive.Proof.Adaptive.PairsAll
/-! # A win, two secrets, and simulations for adversaries that avoid some calls -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
namespace Adaptive
variable {I Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {K : Set Q}
theorem on_le_avoids [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g, ∀ x ∉ K, ∀ s t, Rel g s t → Both (fun (r' : R x × τ) (r : R x × σ) => r.1 = r'.1 ∧ Rel g r.2 r'.2) (fixed g (h' x t)) (fixed g (h x s)))
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) {A : I → Prog Q R α} (hA : ∀ i, Avoids K (A i)) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  have run (g) (p : Prog Q R α) (hp : Avoids K p) : ∀ s t, Rel g s t → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤
      val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p t := by
    induction p with
    | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last g a s t r
    | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (hp b) s t r
    | ask x k ih =>
      intro s t r
      rw [val_ask, val_ask]
      exact (step g x hp.1 s t r).2 _ _ fun r' r y => (ih r.1 (hp.2 _) r.2 r'.2 y.2).trans_eq (by rw [y.1])
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => run g (A i) (hA i) s t r).trans le_self_add
  simpa [lazy_pure] using this
theorem on_lift (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q') → σ → Prog Z V (R' x × σ)) (l : α → σ → Prog Z V Bool)
    (r : (x : Q) → Prog Q' R' (R x)) (B : I → Prog Q R α) :
    (Game.on ν f h l).chance (fun a => (B a).via r) = (Game.on ν f (fun x s => (r x).serve h s) l).chance B := by
  rw [chance_on, chance_on]; simp only [play, serve_via]
theorem Both.skipLeft {Z' γ : Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {Rel : α → β → Prop} (w : PMF γ) {p : γ → Prog Z V α}
    {q : Prog Z' V' β} (h : ∀ c, Both Rel (fixed g (p c)) (fixed g' q)) : Both Rel (fixed g (sample w >>= p)) (fixed g' q) := by
  constructor <;> intro F F' e <;> simp only [avg_fixed_bind, avg_fixed_sample]
  exacts [(avg_le_avg fun c _ => (h c).1 F F' e).trans_eq (avg_const w _), (avg_const w _).symm.trans_le (avg_le_avg fun c _ => (h c).2 F F' e)]
theorem each_sure (n : ℕ) (c : α) : (each n fun _ => (pure c : PMF α)) = pure fun _ => c := by
  rw [← Subgaussian.pi_eq_each]; exact Subgaussian.pi_pure fun _ => c
theorem Avoids.ret (a : α) : Avoids K (pure a : Prog Q R α) := trivial
theorem Avoids.each {n : ℕ} {p : Fin n → Prog Q R α} (h : ∀ i, Avoids K (p i)) : Avoids K (Common.each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Avoids.elim {o : Option β} {p : Prog Q R α} {k : β → Prog Q R α} (h : Avoids K p) (h' : ∀ b, Avoids K (k b)) : Avoids K (o.elim p k) := by
  cases o; exacts [h, h' _]
theorem Avoids.foldlM {l : List β} {k : α → β → Prog Q R α} (h : ∀ a b, Avoids K (k a b)) (a : α) : Avoids K (l.foldlM k a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => exact (h a b).bind ih
end Adaptive
namespace Witness.Adaptive
open Ogive.Adaptive
variable {f : Form} {Γ : Setting} {Q α : Type} {R : Q → Type} {K : Set (Ora f Γ ⊕ Q)}
theorem avoids_send {x : Q} (h : .inr x ∉ K) : Avoids K (send (f := f) (Γ := Γ) (R := R) x) := ⟨h, fun _ => trivial⟩
theorem avoids_open (h : ∀ y, .inl (.inl y) ∉ K) (h' : ∀ x, .inl (.inr (.inl x)) ∉ K) (p : Code f Γ α) : Avoids K (open' (R := R) p) :=
  Avoids.via (fun | .inl y => ⟨h y, fun _ => trivial⟩ | .inr (.inl x) => ⟨h' x, fun _ => trivial⟩ | .inr (.inr _) => trivial) p
theorem won : Won := fun Γ h =>
  ⟨fun ok => ((Witness.won Γ h).1 ok).ge.trans (Three.Adaptive.covers Γ _).1, fun slots ok => ((Witness.won Γ h).2 slots ok).ge.trans (Pairs.Adaptive.covers slots Γ _).1⟩
theorem twoShow : TwoShow := fun Γ A i j => by
  refine ⟨fun s c => ?_, fun s hi hj => ?_⟩
  · rw [Three.Adaptive.held, Three.Adaptive.held, update_idem, update_of_ne c, update_eq_self]
  · funext c
    fin_cases c <;> simp [Pairs.Adaptive.held, Pairs.hidden, hi, hj]
end Witness.Adaptive
end Ogive
