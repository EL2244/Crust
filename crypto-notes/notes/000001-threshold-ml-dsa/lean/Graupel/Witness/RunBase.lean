import Common.Tools.Prog
import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel: facts that hold on each path of a program, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common
variable {Z Z' α β σ : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {P P' : α → Prop}

/-- Each result of the program meets P, when g answers its calls. -/
def Sure (g : (z : Z) → V z) : Prog Z V α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Sure g (k b) P
  | .ask z k, P => Sure g (k (g z)) P
theorem Sure.mono {p : Prog Z V α} (h : Sure g p P) (l : ∀ a, P a → P' a) : Sure g p P' := by
  induction p with
  | ret a => exact l a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem Sure.and {p : Prog Z V α} (h : Sure g p P) (h' : Sure g p P') : Sure g p fun a => P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask z k ih => exact ih _ h h'
theorem sure_all (p : Prog Z V α) (h : ∀ a, P a) : Sure g p P := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ih _
theorem sure_bind {p : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} :
    Sure g (p >>= f) P ↔ Sure g p fun a => Sure g (f a) P := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact ih _
theorem Sure.bind {p : Prog Z V α} {f : α → Prog Z V β} {P' : β → Prop} (h : Sure g p P) (h' : ∀ a, P a → Sure g (f a) P') :
    Sure g (p >>= f) P' := sure_bind.2 (h.mono h')
theorem Sure.next {p : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} {v : α} (h : Sure g p (· = v)) (h' : Sure g (f v) P) :
    Sure g (p >>= f) P := h.bind fun _ e => e ▸ h'
theorem Sure.image {p : Prog Z V α} {f : α → β} {v : α} (h : Sure g p (· = v)) : Sure g (f <$> p) (· = f v) := h.next rfl
theorem sure_ask (z : Z) : Sure g (call z : Prog Z V _) (· = g z) := rfl
theorem sure_skip {p : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} (h : ∀ a, Sure g (f a) P) : Sure g (p >>= f) P :=
  sure_bind.2 (sure_all _ h)
theorem sure_map {p : Prog Z V α} {f : α → β} {P : β → Prop} : Sure g (f <$> p) P ↔ Sure g p fun a => P (f a) := sure_bind
theorem sure_pure {a : α} : Sure g (pure a : Prog Z V α) P ↔ P a := .rfl
theorem sure_call {z : Z} {P : V z → Prop} : Sure g (call z : Prog Z V _) P ↔ P (g z) := .rfl
theorem sure_each {n : ℕ} {f : Fin n → Prog Z V α} {P : Fin n → α → Prop} (h : ∀ i, Sure g (f i) (P i)) :
    Sure g (each n f) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih fun i => h i.succ).bind fun v w i => Fin.cases u w i
theorem sure_each_eq {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, Sure g (f i) (· = v i)) :
    Sure g (each n f) (· = v) := (sure_each h).mono fun _ => funext
theorem sure_mapM {ι : Type} {f : ι → Prog Z V α} {v : ι → α} (h : ∀ i, Sure g (f i) (· = v i)) (l : List ι) :
    Sure g (l.mapM f) (· = l.map v) := by
  induction l with
  | nil => exact rfl
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ e => ih.bind fun _ e' => congrArg₂ List.cons e e'
theorem Sure.via {p : Prog Z V α} {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, Sure g' (r z) (· = g z)) (h : Sure g p P) :
    Sure g' (p.via r) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact Sure.bind (p := r z) (hr z) fun _ e => e ▸ ih _ h
/-- A host that answers by g and keeps its state. -/
theorem Sure.serve {p : Prog Z V α} {r : (z : Z) → σ → Prog Z' V' (V z × σ)} {s : σ} (hr : ∀ z, Sure g' (r z s) (· = (g z, s)))
    (h : Sure g p P) : Sure g' (p.serve r s) fun y => P y.1 ∧ y.2 = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact Sure.bind (p := r z s) (hr z) fun _ e => e ▸ ih _ h
theorem sure_serve_bind {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {r : (x : Q) → σ → Prog Z V (R x × σ)} {s : σ}
    {P : β × σ → Prop} : Sure g ((p >>= f).serve r s) P ↔ Sure g (p.serve r s) fun y => Sure g ((f y.1).serve r y.2) P := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact sure_bind.trans (Iff.trans ⟨fun h => h.mono fun _ => (ih _).1, fun h => h.mono fun _ => (ih _).2⟩ sure_bind.symm)

/-! ## From fixed answers to random oracles -/
theorem sure_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (t : (z : Z) → Option (V z))
    (h : ∀ g, (∀ z, ∀ v ∈ t z, g z = v) → Sure g p P) : ∀ r ∈ (lawWith (Env.random ν).answer p t).support, P r.1 := by
  induction p generalizing t with
  | ret a =>
    rintro _ m
    rw [(PMF.mem_support_pure_iff _ _).1 m]
    exact h (fun z => (t z).getD (ν z).support_nonempty.some) fun z v e => by rw [Option.mem_def.1 e]; rfl
  | draw q k ih =>
    intro r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ih b t (fun g c => h g c b hb) r m
  | ask z k ih =>
    intro r m
    obtain ⟨⟨v, t'⟩, hv, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    refine ih v t' (fun g c => ?_) r m
    have both : g z = v ∧ ∀ z, ∀ v ∈ t z, g z = v := by
      simp only [Env.random] at hv
      split at hv
      · rename_i u e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hv)
        exact ⟨c z _ e, c⟩
      · rename_i e
        obtain ⟨u, -, m⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
        refine ⟨c z _ (by simp), fun y w i => c y w ?_⟩
        rcases eq_or_ne y z with rfl | ne
        · rw [e] at i; cases i
        · rwa [update_of_ne ne]
    exact both.1 ▸ h g both.2
theorem law_sure (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (h : ∀ g, Sure g p P) : ∀ a ∈ ((Env.random ν).law p).support, P a := by
  intro a m
  obtain ⟨t, -, m'⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨r, u, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m'
  exact e ▸ sure_random ν p t (fun g _ => h g) r u
theorem chance_one (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, Sure g p id) : (Env.random ν).Pr p = 1 := by
  have u := law_sure ν h
  rw [Env.Pr, (PMF.apply_eq_one_iff _ _).2 ((Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1
    fun a m => eq_true (u a m)), ENNReal.toReal_one]
theorem chance_zero (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, Sure g p Not) : (Env.random ν).Pr p = 0 := by
  rw [Env.Pr, (PMF.apply_eq_zero_iff _ _).2 fun m => law_sure ν h _ m trivial, ENNReal.toReal_zero]

/-! ## One path -/
/-- Some result of the program meets P, when g answers its calls. -/
def May (g : (z : Z) → V z) : Prog Z V α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∃ b ∈ p.support, May g (k b) P
  | .ask z k, P => May g (k (g z)) P
theorem Sure.may {p : Prog Z V α} (h : Sure g p P) : May g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact q.support_nonempty.imp fun b m => ⟨m, ih b (h b m)⟩
  | ask z k ih => exact ih _ h
theorem May.exists {p : Prog Z V α} (h : May g p P) : ∃ a, P a ∧ May g p (· = a) := by
  induction p with
  | ret a => exact ⟨a, h, rfl⟩
  | draw q k ih => obtain ⟨b, m, h⟩ := h; exact (ih b h).imp fun _ u => ⟨u.1, b, m, u.2⟩
  | ask z k ih => exact ih _ h
theorem May.next {p : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} {v : α} (h : May g p (· = v)) (h' : May g (f v) P) :
    May g (p >>= f) P := by
  induction p with
  | ret a => exact (h : a = v) ▸ h'
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
theorem may_random (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V α} (h : May g p P)
    (t : (z : Z) → Option (V z)) (c : ∀ z, ∀ v ∈ t z, g z = v) : ∃ r ∈ (lawWith (Env.random ν).answer p t).support, P r.1 := by
  induction p generalizing t with
  | ret a => exact ⟨(a, t), (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw q k ih =>
    obtain ⟨b, m, h⟩ := h
    exact (ih b h t c).imp fun r u => ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨b, m, u.1⟩, u.2⟩
  | ask z k ih =>
    have step : ∃ t', (g z, t') ∈ ((Env.random ν).answer z t).support ∧ ∀ z, ∀ v ∈ t' z, g z = v := by
      simp only [Env.random]
      split
      · rename_i u e
        exact ⟨t, (PMF.mem_support_pure_iff _ _).2 (by rw [c z u e]), c⟩
      · refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨g z, full z, rfl⟩, fun y w i => ?_⟩
        rcases eq_or_ne y z with rfl | ne
        · simpa using i
        · exact c y w (by rwa [update_of_ne ne] at i)
    obtain ⟨t', m, c'⟩ := step
    exact (ih _ h t' c').imp fun r u => ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨_, m, u.1⟩, u.2⟩
theorem chance_pos (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V Prop} (h : May g p id) :
    0 < (Env.random ν).Pr p := by
  obtain ⟨r, m, u⟩ := may_random ν full h (fun _ => none) nofun
  exact ENNReal.toReal_pos ((PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl,
    (PMF.mem_support_map_iff _ _ _).2 ⟨r, m, eq_true u⟩⟩) (PMF.apply_ne_top _ _)
end Graupel.Control
