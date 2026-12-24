-- Counterpart under static corruption: `MoulinHelped.Proof.SharpFairBase`.
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
import MoulinHelped.Adaptive.OnBytes.Proof.SharpPlan
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Fairly
open Classical Shared.Games Common Shared.Gauss
variable {M M' I I' Q Q' Z α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

structure Mon (M : Type) {Q : Type} (R : Q → Type) where
  (ok : M → Q → Prop) (fit : (x : Q) → R x → Prop) (upd : M → (x : Q) → R x → M)
def Obeys (w : Mon M R) : M → Prog Q R β → (β → M → Prop) → Prop
  | m, .ret a, P => P a m
  | m, .draw p k, P => ∀ b ∈ p.support, Obeys w m (k b) P
  | m, .ask x k, P => w.ok m x ∧ ∀ r, w.fit x r → Obeys w (w.upd m x r) (k r) P
variable {w : Mon M R} {w' : Mon M' R'} {m : M} {m' : M'}
theorem Obeys.bind {p : Prog Q R α} {f : α → Prog Q R β} {P S} (h : Obeys w m p P) (u : ∀ a m, P a m → Obeys w m (f a) S) :
    Obeys w m (p >>= f) S := by
  show Obeys w m (p.bind f) S
  induction p generalizing m with
  | ret a => exact u a m h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem Obeys.mono {p : Prog Q R α} {P S} (h : Obeys w m p P) (u : ∀ a m, P a m → S a m) : Obeys w m p S := by
  induction p generalizing m with
  | ret a => exact u a m h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem Obeys.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (J : M → M' → σ → Prop)
    (step : ∀ x s m m', J m m' s → w.ok m x → Obeys w' m' (h x s) fun r m'' => w.fit x r.1 ∧ J (w.upd m x r.1) m'' r.2)
    {p : Prog Q R α} {P} (hp : Obeys w m p P) {s} (j : J m m' s) :
    Obeys w' m' (p.serve h s) fun r m'' => ∃ m, P r.1 m ∧ J m m'' r.2 := by
  induction p generalizing m m' s with
  | ret a => exact ⟨m, hp, j⟩
  | draw q k ih => exact fun b hb => ih b (hp b hb) j
  | ask x k ih => exact (step x s m m' j hp.1).bind fun r _ u => ih r.1 (hp.2 r.1 u.1) u.2
def Mon.side (w : Mon M R) (V : Z → Type) : Mon M (Two R V) where
  ok m := Sum.elim (w.ok m) fun _ => True
  fit | .inl x, r => w.fit x r | .inr _, _ => True
  upd m | .inl x, r => w.upd m x r | .inr _, _ => m
theorem Obeys.aside {ν : (z : Z) → PMF (V z)} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Obeys (w.side V) m p fun _ _ => True) :
    Obeys w m (Common.aside ν p) fun _ _ => True := by
  refine (Obeys.serve (w' := w) (fun m m' _ => m = m') ?_ h rfl).bind fun _ _ _ => trivial
  rintro (x | z) T m _ rfl o
  · exact ⟨o, fun r f => ⟨f, rfl⟩⟩
  · simp only [keeps]; split
    exacts [⟨trivial, rfl⟩, fun _ _ => ⟨trivial, rfl⟩]
theorem Obeys.inl {p : Prog Q R α} {P} (h : Obeys w m p P) :
    Obeys (w.side V) m (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) P := by
  induction p generalizing m with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem obeys_inr (p : Prog Z V α) :
    Obeys (w.side V) m (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) (V y))) fun _ m' => m' = m := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem obeys_quiet {c : Q → Bool} (q : ∀ x, c x = false → ∀ m, w.ok m x ∧ ∀ r, w.upd m x r = m) {p : Prog Q R α}
    (h : Law.Calls c p 0) : Obeys w m p fun _ m' => m' = m := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e : c x = false := by have := h.1; cases u : c x <;> simp_all
    refine ⟨(q x e m).1, fun r _ => ?_⟩
    rw [(q x e m).2]; exact ih r (by simpa [e] using h.2 r)
theorem obeys_run (L : Layer I R α I' R' α') (J : M → M' → L.σ → Prop) {i : I'}
    (first : Obeys (w'.side L.V) m' (L.first i) fun y m'' => J m m'' y.2)
    (step : ∀ x s m m', J m m' s → w.ok m x →
      Obeys (w'.side L.V) m' (L.host x s) fun r m'' => w.fit x r.1 ∧ J (w.upd m x r.1) m'' r.2)
    (last : ∀ a s m', Obeys (w'.side L.V) m' (L.last a s) fun _ _ => True) {A : I → Prog Q R α}
    (hA : ∀ i, Obeys w m (A i) fun _ _ => True) : Obeys w' m' (L.run A i) fun _ _ => True :=
  Obeys.aside (first.bind fun y _ j => (Obeys.serve J step (hA y.1) j).bind fun _ _ _ => last ..)
def idle (R : Q → Type) : Mon Unit R := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => ()⟩
theorem obeys_idle (p : Prog Q R α) : Obeys (idle R) () p fun _ _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩

variable {G : Setup}
abbrev Got := List (Bytes × ℕ)
def onSec : Mon Got (SecretCall.Reply (G := G)) := ⟨Sec.fair, Sec.sized, Sec.got⟩
def onLow : Mon Got (Beneath G) where
  ok m := Sum.elim (fun _ => True) (Sec.fair m)
  fit | .inl _, _ => True | .inr x, r => Sec.sized x r
  upd m | .inl _, _ => m | .inr x, r => Sec.got m x r
def onVault : Mon Got (Vault.Reply (G := G)) where
  ok m | .sec x _ => Sec.fair m x | _ => True
  fit | .sec x _, r => Sec.sized x r | _, _ => True
  upd m | .sec x _, r => Sec.got m x r | _, _ => m
theorem fair_of {l : Got} {p : Prog (SecretCall G) SecretCall.Reply β} (h : Obeys onSec l p fun _ _ => True) : Fair l p := by
  induction p generalizing l with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Fairly
