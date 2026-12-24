import Common.Layer
import Quantum.Statement.Built
open Common
noncomputable section
namespace Rime.Counted.Library
open Classical Function Common
open Quantum (Same)
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem lawWith_bind' (h : (x : Q) → τ → PMF (R x × τ)) (p : Prog Q R α) (f : α → Prog Q R β) (t : τ) :
    lawWith h (p.bind f) t = (lawWith h p t).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing t with
  | ret a => simp only [Prog.bind, lawWith, PMF.pure_bind]
  | draw l k ih => simp only [Prog.bind, lawWith, PMF.bind_bind, ih]
  | ask x k ih => simp only [Prog.bind, lawWith, PMF.bind_bind, ih]
theorem lawWith_serve' (H : (x : Q') → τ → PMF (R' x × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (s : σ) (t : τ) : lawWith H (p.serve h s) t =
      (lawWith (fun x (u : σ × τ) => (lawWith H (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) p (s, t)).map
        fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [Prog.serve, lawWith, lawWith_bind', PMF.map_bind, PMF.bind_map, ih, Function.comp_def]
namespace Same
variable {p p' p'' : Prog Q R α}
theorem refl (p : Prog Q R α) : Same p p := fun _ _ _ => rfl
theorem symm (h : Same p p') : Same p' p := fun σ H s => (h σ H s).symm
theorem trans (h : Same p p') (h' : Same p' p'') : Same p p'' := fun σ H s => (h σ H s).trans (h' σ H s)
theorem of_eq (h : p = p') : Same p p' := h ▸ refl p
theorem bind {f f' : α → Prog Q R β} (h : Same p p') (hf : ∀ a, Same (f a) (f' a)) : Same (p >>= f) (p' >>= f') :=
  fun σ H s => by
    refine (lawWith_bind' ..).trans (Eq.trans ?_ (lawWith_bind' ..).symm)
    rw [h σ H s]; exact congrArg _ (funext fun r => hf r.1 σ H r.2)
theorem map (f : α → β) (h : Same p p') : Same (f <$> p) (f <$> p') := bind h fun _ => refl _
theorem serve {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Same p p') (hh : ∀ x s, Same (h x s) (h' x s)) (s : σ) :
    Same (p.serve h s) (p'.serve h' s) := fun τ H t => by
  rw [lawWith_serve', lawWith_serve', hp]
  congr 2
  funext x u
  rw [hh x u.1 τ H u.2]
theorem aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) α} (h : Same p p') :
    Same (Common.aside ν p) (Common.aside ν p') := map _ (serve h (fun _ _ => refl _) _)
theorem layer {I I' α' : Type} (W : Layer I R α I' R' α') {first host last} (h₁ : ∀ i, Same (W.first i) (first i))
    (h₂ : ∀ x s, Same (W.host x s) (host x s)) (h₃ : ∀ a s, Same (W.last a s) (last a s)) {A A' : I → Prog Q R α}
    (hA : ∀ i, Same (A i) (A' i)) (i : I') :
    Same (W.run A i) ((⟨W.σ, W.Z, W.V, W.ν, first, host, last⟩ : Layer I R α I' R' α').run A' i) :=
  aside W.ν (bind (h₁ i) fun y => bind (serve (hA y.1) h₂ y.2) fun r => h₃ r.1 r.2)
end Same
end Rime.Counted.Library
