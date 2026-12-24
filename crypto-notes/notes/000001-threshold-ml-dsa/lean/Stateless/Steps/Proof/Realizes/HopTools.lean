import Common.Tools.OracleTable
import Nunatak.Engine.Proof.Tools.Replay
/-! # Exact couplings, replay and leaves

General rules for couplings with factor 1 and no error, for the value that a table fixes for a program, and for the results that a
program can return. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine.Tools (replay Extends)

variable {α β γ α' β' σ τ : Type}

/-! ## Exact couplings -/
/-- An exact coupling along `Rel`. -/
abbrev Cp (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q

namespace Cp
variable {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β}
/-- A coupling holds on the two supports. -/
theorem supp (c : Cp Rel p q) : Cp (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ q.support) p q := by
  intro F F' h1 h
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ q.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
      split_ifs with ha hb
      exacts [h a b ⟨r, ha, hb⟩, le_top, zero_le, zero_le]
  rwa [mean_congr p (g' := F) fun a ha => if_pos ha, mean_congr q (g' := F') fun b hb => if_pos hb] at this
/-- The relation may be weakened on the supports. -/
theorem weaken (c : Cp Rel p q) (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Rel' a b) : Cp Rel' p q :=
  c.supp.mono (fun a b r => h a r.2.1 b r.2.2 r.1) le_rfl le_rfl
theorem imp (c : Cp Rel p q) (h : ∀ a b, Rel a b → Rel' a b) : Cp Rel' p q := c.mono h le_rfl le_rfl
theorem bind {f : α → PMF α'} {g : β → PMF β'} {Rel₂ : α' → β' → Prop} (c : Cp Rel p q)
    (c₂ : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Cp Rel₂ (f a) (g b)) : Cp Rel₂ (p.bind f) (q.bind g) := by
  simpa using Coupled.bind c.supp fun a b r => c₂ a r.2.1 b r.2.2 r.1
theorem trans {r : PMF γ} {Rel₂ : β → γ → Prop} (c : Cp Rel p q) (c₂ : Cp Rel₂ q r) :
    Cp (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) p r := by simpa using Coupled.trans c c₂
/-- Each value of `q` is related to all values. -/
theorem right (p : PMF α) (h : ∀ b ∈ q.support, ∀ a, Rel a b) : Cp Rel p q := Coupled.of_forall p h
/-- Two images of one draw. -/
theorem maps (μ : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ x, Rel (f x) (g x)) : Cp Rel (μ.map f) (μ.map g) :=
  Coupled.map ((Coupled.refl μ).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
/-- Two runs from one draw. -/
theorem binds (μ : PMF γ) {f : γ → PMF α} {g : γ → PMF β} (h : ∀ x, Cp Rel (f x) (g x)) : Cp Rel (μ.bind f) (μ.bind g) :=
  bind (Coupled.refl μ) fun a _ _ _ e => e ▸ h a
theorem map_left {f : γ → α} {p : PMF γ} (c : Cp (fun a b => Rel (f a) b) p q) : Cp Rel (p.map f) q := by
  simpa [PMF.map_id] using Coupled.map (f := f) (g := id) (Rel := Rel) c
theorem map_right {g : γ → β} {q : PMF γ} (c : Cp (fun a b => Rel a (g b)) p q) : Cp Rel p (q.map g) := by
  simpa [PMF.map_id] using Coupled.map (f := id) (g := g) (Rel := Rel) c
theorem of_map_left {f : γ → α} {p : PMF γ} (c : Cp Rel (p.map f) q) : Cp (fun a b => Rel (f a) b) p q :=
  Coupled.of_map (f := f) (g := id) (by rwa [PMF.map_id])
theorem of_map_right {g : γ → β} {q : PMF γ} (c : Cp Rel p (q.map g)) : Cp (fun a b => Rel a (g b)) p q :=
  Coupled.of_map (f := id) (g := g) (by rwa [PMF.map_id])
/-- A draw against its image. -/
theorem image (p : PMF α) (f : α → β) : Cp (fun a b => f a = b) p (p.map f) :=
  map_right (imp (Coupled.refl p) fun _ _ e => e ▸ rfl)
/-- Two uniform draws, tied by a bijection. -/
theorem unifs [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : β ≃ α) : Cp (fun a b => a = e b) (unif α) (unif β) := by
  rw [← unif_map_equiv e]
  exact map_left (imp (Coupled.refl _) fun _ _ h => h ▸ rfl)
/-- **Equal until the second run is dead.** -/
theorem untilDead {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Inv : σ → τ → Prop} {Dead : τ → Prop} (stay : ∀ x t, Dead t → ∀ r ∈ (h' x t).support, Dead r.2)
    (step : ∀ x s t, Inv s t → Cp (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Cp (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact binds l fun b => ih b hs
  | ask x k ih =>
    refine (step x s t hs).bind fun r _ r' _ e => ?_
    rcases e with e | ⟨e, e'⟩
    · exact right _ fun b hb _ => .inl (lawWith_inv stay _ e b hb)
    · rw [e]; exact ih _ e'
end Cp

/-! ## Tables -/
section Tables
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
/-- The table with the value `v` at `z`. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (h : y ≠ z) (v : V z) : put T z v y = T y := update_of_ne h ..
theorem put_same {T : Tab V} {z : Z} {v : V z} (h : T z = some v) : put T z v = T := by rw [put, ← h, update_eq_self]
theorem extends_put {T : Tab V} {z : Z} (h : T z = none) (v : V z) : Extends T (put T z v) := fun y w e => by
  rwa [put_ne _ (by rintro rfl; simp [h] at e)]
theorem ro_new (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} (h : T z = none) :
    ro ν z T = (ν z).map fun v => (v, put T z v) := ro_none ν h
theorem ro_put (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    r.2 = put T z r.1 := (mem_ro ν hr).1
theorem ne_none_of_extends {T T' : Tab V} (h : Extends T T') {z : Z} (e : T z ≠ none) : T' z ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
  simp [h z v hv]
theorem ro_at (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    r.2 z = some r.1 := by rw [(mem_ro ν hr).1, update_self]
theorem ro_off (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) {y : Z}
    (h : y ≠ z) : r.2 y = T y := by rw [(mem_ro ν hr).1, update_of_ne h]

@[simp] theorem replay_pure (T : Tab V) (a : α) : replay T (pure a) = some a := rfl
theorem replay_bind (T : Tab V) (p : Prog Z V α) (f : α → Prog Z V β) :
    replay T (p >>= f) = (replay T p).bind fun a => replay T (f a) := by
  induction p with
  | ret a => rfl
  | draw l k _ => rfl
  | ask z k ih =>
    show replay T (.ask z fun r => k r >>= f) = _
    cases e : T z <;> simp only [replay, e, Option.bind_none, ih]
theorem replay_map (T : Tab V) (p : Prog Z V α) (f : α → β) : replay T (f <$> p) = (replay T p).map f := by
  rw [← bind_pure_comp, replay_bind]; cases replay T p <;> rfl
@[simp] theorem replay_call (T : Tab V) (z : Z) : replay T (call z) = T z := by
  cases e : T z <;> simp [call, replay, e]
theorem replay_bind_some {T : Tab V} {p : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    replay T (p >>= f) = some b ↔ ∃ a, replay T p = some a ∧ replay T (f a) = some b := by
  rw [replay_bind, Option.bind_eq_some_iff]
/-- A step whose value the table fixes. -/
theorem lawWith_replay (ν : (z : Z) → PMF (V z)) {T : Tab V} {p : Prog Z V α} {a : α} (h : replay T p = some a)
    (f : α → Prog Z V β) : lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (f a) T := by
  rw [lawWith_seq, Nunatak.Engine.Tools.replayHolds ν p T a h, PMF.pure_bind]

theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k _ => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_map {p : Prog Z V α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
theorem noDraw_via {p : Prog Z V α} {k : (z : Z) → Prog Z' V' (V z)} (hp : NoDraw p) (hk : ∀ z, NoDraw (k z)) :
    NoDraw (p.via k) := by
  induction p with
  | ret a => trivial
  | draw l f _ => exact hp.elim
  | ask z f ih => exact noDraw_bind (hk z) fun v => ih v (hp v)

theorem leaves_all {A : α → Prop} (p : Prog Z V α) (h : ∀ a, A a) : Leaves A p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_bind {A : α → Prop} {B : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Leaves A p)
    (hf : ∀ a, A a → Leaves B (f a)) : Leaves B (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun v => ih v (hp v)
theorem leaves_mono {A B : α → Prop} {p : Prog Z V α} (hp : Leaves A p) (h : ∀ a, A a → B a) : Leaves B p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun v => ih v (hp v)
end Tables
end Stateless.Steps.Ops.Hop
