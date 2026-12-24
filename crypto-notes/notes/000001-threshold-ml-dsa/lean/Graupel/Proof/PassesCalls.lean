import Common.Hops.Proof.Eval
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.NoiseShapeSeeds
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.PassesExact
import Graupel.Proof.Signer.WCDitherCoset
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Graupel.Proof.Noise.Slots
noncomputable section
namespace Graupel.Proof.Passes
open Function Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (Stage)
open Graupel.Proof.Rows hiding Name

def Tight (r : Stage) (w : ℕ) (t : Step) : Prop := t.Runs r.G r.ws (r.ws w) ∧ Extra r.ws (r.ws w) t
variable (r : Stage) {β γ : Type}
def Held (n : ℕ) (P : List Line) : Prop := ∀ i : Fin P.length, Tight r (n + i) (P[i].step r.E)
def Ends (m : Build β) (post : β → Prop) : Prop := ∀ n, Held r n (m n).2 → post (m n).1
variable {r}
theorem Held.append {n P Q} (h : Held r n (P ++ Q)) : Held r n P ∧ Held r (n + P.length) Q := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa using h ⟨i, by simp; omega⟩
  · simpa [add_assoc] using h ⟨P.length + i, by simp⟩
theorem Ends.bind {m : Build β} {f : β → Build γ} {p q} (h : Ends r m p) (k : ∀ a, p a → Ends r (f a) q) :
    Ends r (m >>= f) q := fun n a => k _ (h n a.append.1) _ a.append.2
theorem Ends.pure {a : β} {q : β → Prop} (h : q a) : Ends r (Pure.pure a) q := fun _ _ => h
theorem Ends.any (m : Build β) : Ends r m fun _ => True := fun _ _ => trivial
theorem Ends.mono {m : Build β} {p q : β → Prop} (h : Ends r m p) (k : ∀ a, p a → q a) : Ends r m q := fun n a => k _ (h n a)
theorem Ends.each : ∀ {n : ℕ} {f : Fin n → Build β} {p : Fin n → β → Prop}, (∀ i, Ends r (f i) (p i)) →
    Ends r (Slots.each f) fun x => ∀ i, p i (x i)
  | 0, _, _, _ => .pure fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ a => (Ends.each fun i => h i.succ).bind fun _ b => .pure (Fin.cases a b)
theorem Ends.loop {f : ℕ → β → Build β} {b : β} (p : ℕ → β → Prop) (h : p 0 b) (k : ∀ i x, p i x → Ends r (f i x) (p (i + 1))) :
    ∀ n, Ends r (Slots.loop f b n) (p n)
  | 0 => .pure h
  | n + 1 => (Ends.loop p h k n).bind (k n)
theorem ends_write (l : Line) : Ends r (write l) fun w => Tight r w (l.step r.E) := fun _ a => a ⟨0, by simp [write]⟩

def From (r : Stage) (l e : ℕ) (t : Step) (c : Ct) : Prop := c.level = l ∧ c.e = e ∧ ∃ w, r.ws c.wire = r.ws w ∧ Tight r w t
theorem ends_cover (a : Ct) {t} (h : Tight r a.wire t) : Ends r (cover a) (From r a.level a.e t) :=
  (ends_write _).bind fun _ k => .pure ⟨rfl, rfl, a.wire, k.2, h⟩
theorem ends_down (a : Ct) (d) : Ends r (down a d) (From r (a.level - d) a.e (.down a.wire a.e a.level d)) :=
  (ends_write _).bind fun _ h => ends_cover ⟨_, _, _, _⟩ h
theorem ends_flat (a : Ct) : Ends r (flat a) fun c => c.level = a.level ∧ c.e = a.e ∧ Tight r c.wire (.fold a.wire) :=
  (ends_write _).bind fun _ h => .pure ⟨rfl, rfl, h⟩
theorem ends_ptdot (a : Ct) (t k0) : Ends r (ptdot a t k0)
    (From r a.level a.e (.sum ((t.map fun x => (x.1.wire, x.2)).map fun x => (x.1, x.2 r.E)) (k0 r.E))) :=
  (ends_write _).bind fun _ h => ends_cover ⟨_, _, _, _⟩ h
theorem ends_apply {a : Ct} (h : Exact (r.ws a.wire)) (n) :
    Ends r (apply a n) fun c => c.level = a.level ∧ c.e = a.e ∧ Low a.e (r.ws c.wire) :=
  (ends_write _).bind fun _ k => (ends_down _ 0).mono fun _ ⟨l, e, _, same, t⟩ => ⟨l, e, same ▸ t.2.2 (k.2 h)⟩
theorem ends_rescale {a : Ct} (h : Exact (r.ws a.wire)) (d) : Ends r (rescale a d) fun c => Exact (r.ws c.wire) :=
  (ends_flat a).bind fun _ k => (ends_down _ d).mono fun _ ⟨_, _, _, same, t⟩ => same ▸ (t.2.2 (k.2.2.2 h)).1
theorem ends_exact (a : Ct) {t : List (Ct × Slots.Const)} (k0) (h : ∀ x ∈ t, x.2 r.E = 0 ∨ Exact (r.ws x.1.wire)) :
    Ends r (ptdot a t k0) fun c => Exact (r.ws c.wire) :=
  (ends_ptdot a t k0).mono fun _ ⟨_, _, _, same, k⟩ => same ▸ k.2 (List.forall_mem_map.2 (List.forall_mem_map.2 h))
theorem both {a b : Ct} {u v : Slots.Const} (ha : Exact (r.ws a.wire)) (hb : Exact (r.ws b.wire)) :
    ∀ x ∈ [(a, u), (b, v)], x.2 r.E = 0 ∨ Exact (r.ws x.1.wire) :=
  List.forall_mem_cons.2 ⟨.inr ha, List.forall_mem_singleton.2 (.inr hb)⟩

theorem ends_seedSum (zero : ∀ π g b, seedFactor π g b r.E = 0) (k π) : Ends r (seedSum k π) fun c => Exact (r.ws c.wire) :=
  (Ends.each (p := fun _ c => Exact (r.ws c.wire)) fun g => ends_exact _ _ (List.forall_mem_ofFn_iff.2 fun b => .inl (zero π g b))).bind
    fun inner hi => (Ends.loop (fun _ y => Exact (r.ws y.wire)) (hi 7)
      (fun _ _ hy => (ends_apply hy _).bind fun _ hc => ends_exact _ _ (both hc.2.2.1 (hi _))) 7).bind fun y hy =>
        (ends_write _).bind fun _ h => (ends_cover ⟨_, _, _, _⟩ h).mono fun _ ⟨_, _, _, same, t⟩ =>
          same ▸ t.2 (funext₂ (zero π)) hy
theorem ends_inputs (zero : ∀ π g b, seedFactor π g b r.E = 0) : Ends r inputs fun φ => ∀ i, Exact (r.ws (φ i).wire) :=
  (Ends.any _).bind fun k _ => Ends.each (p := fun _ (x : Ct) => Exact (r.ws x.wire)) fun i =>
    (ends_seedSum zero k i).bind fun _ hy => (ends_apply hy _).bind fun _ hi =>
      (ends_exact _ _ (both hy hi.2.2.1)).bind fun _ hs => ends_rescale hs _
end Graupel.Proof.Passes
