import MoulinUnaided.Proof.Box.Base
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {Ω A B ι : Type}

structure Lens (Ω A : Type) where
  get : Ω → A
  put : Ω → A → Ω
  get_put : ∀ w a, get (put w a) = a
  put_get : ∀ w, put w (get w) = w
  put_put : ∀ w a b, put (put w a) b = put w b
namespace Lens
def comp (L : Lens Ω A) (M : Lens A B) : Lens Ω B where
  get w := M.get (L.get w)
  put w b := L.put w (M.put (L.get w) b)
  get_put w b := by rw [L.get_put, M.get_put]
  put_get w := by rw [M.put_get, L.put_get]
  put_put w a b := by rw [L.get_put, M.put_put, L.put_put]
def fst : Lens (A × B) A := ⟨(·.1), fun w a => (a, w.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def snd : Lens (A × B) B := ⟨(·.2), fun w b => (w.1, b), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def entry [DecidableEq ι] (i : ι) : Lens (ι → A) A :=
  ⟨(· i), (update · i), fun _ _ => update_self .., update_eq_self i, fun _ _ _ => update_idem ..⟩
variable [Fintype Ω] [Nonempty Ω] (L : Lens Ω A)
theorem move (e : Ω → A ≃ A) (he : ∀ w a, e (L.put w a) = e w) (f : Ω → ℝ≥0∞) :
    avg (unif Ω) (fun w => f (L.put w (e w (L.get w)))) = avg (unif Ω) f :=
  mean_unif_equiv ⟨fun w => L.put w (e w (L.get w)), fun w => L.put w ((e w).symm (L.get w)),
    fun w => by simp only [he, L.get_put, L.put_put, Equiv.symm_apply_apply, L.put_get],
    fun w => by simp only [he, L.get_put, L.put_put, Equiv.apply_symm_apply, L.put_get]⟩ f
theorem shift [AddGroup A] (c : Ω → A) (hc : ∀ w a, c (L.put w a) = c w) (f : Ω → ℝ≥0∞) :
    avg (unif Ω) (fun w => f (L.put w (L.get w + c w))) = avg (unif Ω) f :=
  L.move (fun w => Equiv.addRight (c w)) (fun w a => by rw [hc]) f
variable [Fintype A] [Nonempty A]
theorem redraw (f : Ω → ℝ≥0∞) : avg (unif Ω) f = avg (unif Ω) fun w => avg (unif A) fun a => f (L.put w a) := by
  have e := mean_unif_equiv (α := Ω × A) (β := Ω × A) ⟨fun x => (L.put x.1 x.2, L.get x.1), fun x => (L.put x.1 x.2, L.get x.1),
    fun x => by simp only [L.get_put, L.put_put, L.put_get], fun x => by simp only [L.get_put, L.put_put, L.put_get]⟩
    fun x => f x.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simpa only [mean_const, Equiv.coe_fn_mk] using e.symm
theorem fresh (f : Ω → A → ℝ≥0∞) (h : ∀ w a, f (L.put w a) = f w) :
    avg (unif Ω) (fun w => f w (L.get w)) = avg (unif Ω) fun w => avg (unif A) (f w) := by
  rw [L.redraw]; simp only [h, L.get_put]
theorem law (f : A → ℝ≥0∞) : avg (unif Ω) (fun w => f (L.get w)) = avg (unif A) f := by
  rw [L.fresh (fun _ => f) fun _ _ => rfl, mean_const]
end Lens

def Noises.set (n : Noises G) (r : ℕ) (v : Noise) : Noises G := fun i => if i.val = r then v else n i
variable (n : Noises G) {r r' : ℕ} (v : Noise)
theorem Noises.nth_set (hr : r < G.runs) : nth (n.set r v) r = v := by simp [nth, Noises.set, hr]
theorem Noises.nth_set_ne (h : r' ≠ r) : nth (n.set r v) r' = nth n r' := by simp [nth, Noises.set, h]
theorem Noises.nth_set_field {β : Type} (f : Noise → β) (h : f v = f (nth n r)) (r' : ℕ) :
    f (nth (n.set r v) r') = f (nth n r') := by
  by_cases e : r' = r
  · subst e
    by_cases hr : r' < G.runs
    · rw [n.nth_set v hr, h]
    · simp [nth, hr]
  · rw [n.nth_set_ne v e]
def Noises.lens (hr : r < G.runs) : Lens (Noises G) Noise where
  get n := nth n r
  put n v := n.set r v
  get_put n v := n.nth_set v hr
  put_get n := funext fun i => by
    unfold Noises.set; split_ifs with e
    · subst e; simp [nth]
    · rfl
  put_put n a b := funext fun i => by unfold Noises.set; split_ifs <;> rfl

namespace Noise
variable (x : Noise)
def setTk (a : Fin 3 → Fp) : Noise := (a, x.2)
def setψ (a : Fin 127 → Auth Fp) : Noise := (x.tk, a, x.2.2)
def setψq (a : Fin 127 → Vec 5 Fq) : Noise := (x.tk, x.ψ, a, x.2.2.2)
def setα (a : Ln → F) : Noise := (x.tk, x.ψ, x.ψq, a, x.2.2.2.2)
def setβ (a : Fin 982 → F) : Noise := (x.tk, x.ψ, x.ψq, x.α, a, x.2.2.2.2.2)
def setν (a : F) : Noise := (x.tk, x.ψ, x.ψq, x.α, x.β, a, x.try)
def setTry (a : Tn → Keys × F) : Noise := (x.tk, x.ψ, x.ψq, x.α, x.β, x.ν, a)
def onTk : Lens Noise (Fin 3 → Fp) := ⟨tk, setTk, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onψ : Lens Noise (Fin 127 → Auth Fp) := ⟨ψ, setψ, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onψq : Lens Noise (Fin 127 → Vec 5 Fq) := ⟨ψq, setψq, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onα : Lens Noise (Ln → F) := ⟨α, setα, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onβ : Lens Noise (Fin 982 → F) := ⟨β, setβ, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onν : Lens Noise F := ⟨ν, setν, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def onTry : Lens Noise (Tn → Keys × F) := ⟨Noise.try, setTry, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
end Noise
abbrev Noises.field (hr : r < G.runs) (M : Lens Noise A) : Lens (Noises G) A := (Noises.lens hr).comp M
theorem Noises.field_put (hr : r < G.runs) (M : Lens Noise A) (a : A) :
    (Noises.field hr M).put n a = n.set r (M.put (nth n r) a) := rfl
end MoulinUnaided.Box
