import Graupel.Proof.NoiseShapeSound
import Graupel.Statement.Circuit.LookUps
open Graupel.Proof.Noise.Slots
noncomputable section
namespace Graupel.Proof.Noise.Shapes
open Function Graupel.Proof.Rows Graupel.Proof.Noise.Slots

structure Stage where (G : Ground) (E : Env) (ws : ℕ → Wire)
variable (r : Stage) {β γ : Type}
def Held (n : ℕ) (P : List Line) : Prop := ∀ i : Fin P.length, Loose r.G r.ws (r.ws (n + i)) (P[i].step r.E)
def Pays (m : Build β) (post : β → Prop) : Prop := ∀ n, Held r n (m n).2 → (∀ l ∈ (m n).2, Owed r.ws (l.step r.E)) ∧ post (m n).1
def Stage.part (j : ℕ) : Seeds → Emb → ℂ := (r.ws j).claim.seeds
variable {r}
theorem Held.append {n P Q} (h : Held r n (P ++ Q)) : Held r n P ∧ Held r (n + P.length) Q := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa using h ⟨i, by simp; omega⟩
  · simpa [add_assoc] using h ⟨P.length + i, by simp⟩
theorem Pays.bind {m : Build β} {f : β → Build γ} {p q} (h : Pays r m p) (k : ∀ a, p a → Pays r (f a) q) :
    Pays r (m >>= f) q := fun n a =>
  have x := h n a.append.1; have y := k _ x.2 _ a.append.2
  ⟨List.forall_mem_append.2 ⟨x.1, y.1⟩, y.2⟩
theorem Pays.pure {a : β} {q : β → Prop} (h : q a) : Pays r (Pure.pure a) q := fun _ _ => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
theorem Pays.mono {m : Build β} {p q : β → Prop} (h : Pays r m p) (k : ∀ a, p a → q a) : Pays r m q :=
  fun n a => ⟨(h n a).1, k _ (h n a).2⟩
theorem Pays.each : ∀ {n : ℕ} {f : Fin n → Build β} {p : Fin n → β → Prop}, (∀ i, Pays r (f i) (p i)) →
    Pays r (Slots.each f) fun x => ∀ i, p i (x i)
  | 0, _, _, _ => .pure fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ a => (Pays.each fun i => h i.succ).bind fun _ b => .pure (Fin.cases a b)
theorem Pays.loop {f : ℕ → β → Build β} {b : β} (p : ℕ → β → Prop) (h : p 0 b) (k : ∀ i x, p i x → Pays r (f i x) (p (i + 1))) :
    ∀ n, Pays r (Slots.loop f b n) (p n)
  | 0 => .pure h
  | n + 1 => (Pays.loop p h k n).bind (k n)
theorem pays_write (l : Line) (k : Owed r.ws (l.step r.E)) : Pays r (write l) fun w => Loose r.G r.ws (r.ws w) (l.step r.E) :=
  fun _ a => ⟨List.forall_mem_singleton.2 k, a ⟨0, by simp [write]⟩⟩

theorem pays_cover (a : Ct) : Pays r (cover a) fun c => r.part c.wire = r.part a.wire :=
  (pays_write _ (by exact trivial)).bind fun _ h => .pure h.2.1.2.1
theorem pays_down (a : Ct) (d) : Pays r (down a d) fun c => d = 0 → r.part c.wire = r.part a.wire :=
  (pays_write _ (by exact trivial)).bind fun w ⟨_, _, _, _, _, _, _, h⟩ => (pays_cover _).mono fun c k z => k.trans (by
    simp [Stage.part, h, z, Claim.down, Claim.scale, dropped, funext_iff])
theorem pays_rescale (a : Ct) (d) : Pays r (rescale a d) fun _ => True :=
  Pays.bind ((pays_write _ (by exact trivial)).bind fun _ _ => .pure trivial) fun _ (_ : True) => (pays_down _ d).mono fun _ _ => trivial
theorem pays_apply (a : Ct) (n : Name) : Pays r (apply a n) fun c => n.sub = false →
    r.part c.wire = fun w σ => r.part a.wire w (after σ n.map) :=
  (pays_write _ (by exact trivial)).bind fun w h => (pays_down _ 0).mono fun c k z => (k rfl).trans (by
    simp [Stage.part, h.2.2.2.2.2.2.1, z, Claim.image])
theorem pays_ptdot (a : Ct) (t k0) : Pays r (ptdot a t k0) fun c =>
    r.part c.wire = fun w σ => (t.map fun x => σ (x.2 r.E) * r.part x.1.wire w σ).sum :=
  (pays_write _ (by exact trivial)).bind fun w h => (pays_cover _).mono fun c k => k.trans (by
    rw [Stage.part, h.2.2.2.2.1]
    clear h
    induction t with
    | nil => rfl
    | cons x t ih => funext w σ; simpa [Claim.add, Claim.scale, Stage.part] using congrFun₂ ih w σ)

theorem nested (μ : Auto) (a : Fin 8 → RingSk) :
    μ (μ (μ (μ (μ (μ (μ (a 7) + a 6) + a 5) + a 4) + a 3) + a 2) + a 1) + a 0 = ∑ g, (μ ^ g.val) (a g) := by
  simp [Fin.sum_univ_eight]
  ac_rfl
theorem pays_add {a b : Ct} {f g : Seeds → RingSk} (ha : r.part a.wire = fun w σ => σ (f w)) (hb : r.part b.wire = fun w σ => σ (g w)) :
    Pays r (add a b) fun c => r.part c.wire = fun w σ => σ (f w + g w) :=
  (pays_ptdot _ _ _).mono fun _ h => h.trans (funext₂ fun w σ => by simp [ha, hb])
theorem pays_seeds : Pays r (each fun b => emit (.seed b)) fun k => ∀ b, r.part (k b) = fun w σ => σ (w b) :=
  .each (p := fun b j => r.part j = fun w σ => σ (w b)) fun b => (pays_write _ (by exact trivial)).mono fun w h => by
    rw [Stage.part, show r.ws w = _ from h]; rfl
def Stage.inner (r : Stage) (π : Fin 8) (g : Fin 8) (w : Seeds) : RingSk := ∑ b, seedFactor π g b r.E * w b
theorem pays_inner {k : Fin 48 → ℕ} (hk : ∀ b, r.part (k b) = fun w σ => σ (w b)) (π) :
    Pays r (each fun g : Fin 8 => ptdot ⟨0, 29, 1, 1⟩ (List.ofFn fun b => (⟨k b, 29, 1, 1⟩, seedFactor π g b)))
      fun x => ∀ g, r.part (x g).wire = fun w σ => σ (r.inner π g w) :=
  .each (p := fun g c => r.part c.wire = fun w σ => σ (r.inner π g w)) fun g => (pays_ptdot _ _ _).mono fun c h => h.trans (funext₂ fun w σ => by
    simp only [List.map_ofFn, List.sum_ofFn, comp_def, hk, Stage.inner, map_sum, map_mul])
theorem pays_seedSum {k : Fin 48 → ℕ} (hk : ∀ b, r.part (k b) = fun w σ => σ (w b)) (π) : Pays r (seedSum k π) fun _ => True :=
  let H (w : Seeds) (i : ℕ) : RingSk := i.rec (r.inner π 7 w) fun i y => auto (449, 0, 0, 0) y + r.inner π (.ofNat 8 (6 - i)) w
  (pays_inner hk π).bind fun inner hi => (Pays.loop (fun i y => r.part y.wire = fun w σ => σ (H w i)) (hi 7)
    (fun i y hy => (pays_apply _ _).bind fun c hc => pays_add ((hc rfl).trans (by rw [hy]; rfl)) (hi _)) 7).bind fun y hy =>
      (pays_write _ (by exact hy.trans (funext₂ fun w σ => congrArg σ (nested _ (r.inner π · w))))).bind fun _ _ =>
        (pays_cover _).mono fun _ _ => trivial
theorem pays_inputs : Pays r inputs fun _ => True :=
  pays_seeds.bind fun _ hk => (Pays.each (p := fun _ _ => True) fun π =>
    (pays_seedSum hk π).bind fun _ _ => (pays_apply _ _).bind fun _ _ => (pays_ptdot _ _ _).bind fun _ _ =>
      pays_rescale _ _).mono fun _ _ => trivial
end Graupel.Proof.Noise.Shapes
